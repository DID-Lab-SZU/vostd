// SPDX-License-Identifier: MPL-2.0
//! The console I/O.
use vstd::prelude::*;

use core::fmt;

use fdt::node::FdtNode;
use spin::Once;

use super::boot::DEVICE_TREE;
use crate::{
    boot::EarlyCmdline,
    mm::paddr_to_vaddr,
    sync::{LocalIrqDisabled, SpinLock},
};

/// The primary serial port, which serves as an early console.
pub static SERIAL_PORT: Once<SpinLock<Pl011Uart, LocalIrqDisabled>> = Once::new();

/// A PL011 serial port.
pub struct Pl011Uart {
    base: *mut u32,
    node: FdtNode<'static, 'static>,
}

unsafe impl Send for Pl011Uart {}
unsafe impl Sync for Pl011Uart {}

verus! {

/// Bit 5 of the flag register: the transmit FIFO is full.
///
/// Reference: <https://developer.arm.com/documentation/ddi0183/g/programmers-model/register-descriptions/flag-register--uartfr>
pub const TXFF_BIT: u32 = 1 << 5;

/// Bit 4 of the flag register: the receive FIFO is empty.
pub const RXFE_BIT: u32 = 1 << 4;

/// The byte offset of the data register (`UARTDR`).
pub closed spec fn uartdr_offset() -> nat {
    0x000
}

/// The byte offset of the flag register (`UARTFR`).
pub closed spec fn uartfr_offset() -> nat {
    0x018
}

/// The byte offset of the interrupt mask set/clear register (`UARTIMSC`).
pub closed spec fn uartimsc_offset() -> nat {
    0x038
}

/// The address of a register in the MMIO window of the serial port.
pub closed spec fn uart_register_addr(base: nat, offset: nat) -> nat {
    base + offset
}

/// The registers accessed by the driver are pairwise distinct, so an access to
/// one register can never alias an access to another one.
proof fn uart_registers_are_distinct()
    ensures
        uartdr_offset() != uartfr_offset(),
        uartfr_offset() != uartimsc_offset(),
        uartdr_offset() != uartimsc_offset(),
{
}

/// The registers are 32-bit registers, so their offsets are word aligned.
proof fn uart_register_offsets_are_word_aligned()
    ensures
        uartdr_offset() % 4 == 0,
        uartfr_offset() % 4 == 0,
        uartimsc_offset() % 4 == 0,
{
}

/// All the registers live in the first 4 KiB page of the device, so mapping the
/// page containing the base address covers every register the driver uses.
proof fn uart_registers_share_first_page()
    ensures
        uartdr_offset() / 4096 == 0,
        uartfr_offset() / 4096 == 0,
        uartimsc_offset() / 4096 == 0,
{
}

/// Distinct register offsets yield distinct register addresses regardless of
/// the base address, so the driver never touches an unintended register.
proof fn uart_register_addrs_are_distinct(base: nat)
    ensures
        uart_register_addr(base, uartdr_offset()) != uart_register_addr(base, uartfr_offset()),
        uart_register_addr(base, uartfr_offset()) != uart_register_addr(base, uartimsc_offset()),
        uart_register_addr(base, uartdr_offset()) != uart_register_addr(base, uartimsc_offset()),
{
}

} // verus!

// Reference: <https://developer.arm.com/documentation/ddi0183/g/programmers-model/summary-of-registers>

/// Returns the byte offset of the data register (`UARTDR`).
#[verus_spec(ret => ensures ret as nat == uartdr_offset())]
fn data_register_offset() -> usize {
    0x000 // Data Register.
}

/// Returns the byte offset of the flag register (`UARTFR`).
#[verus_spec(ret => ensures ret as nat == uartfr_offset())]
fn flag_register_offset() -> usize {
    0x018 // Flag Register.
}

/// Returns the byte offset of the interrupt mask set/clear register (`UARTIMSC`).
#[verus_spec(ret => ensures ret as nat == uartimsc_offset())]
fn interrupt_mask_register_offset() -> usize {
    0x038 // Interrupt Mask Set/Clear Register.
}

/// Returns whether a raw flag register value reports a full transmit FIFO.
#[verus_spec(ret => ensures ret <==> (raw & TXFF_BIT) != 0)]
fn tx_fifo_full(raw: u32) -> bool {
    raw & TXFF_BIT != 0
}

/// Returns whether a raw flag register value reports an empty receive FIFO.
#[verus_spec(ret => ensures ret <==> (raw & RXFE_BIT) != 0)]
fn rx_fifo_empty(raw: u32) -> bool {
    raw & RXFE_BIT != 0
}

impl Pl011Uart {
    // Reference: <https://developer.arm.com/documentation/ddi0183/g/programmers-model/summary-of-registers>

    /// # Safety
    ///
    /// The caller must ensure that the base address is a valid serial base address and that it has
    /// exclusive ownership of the serial registers.
    pub(self) unsafe fn new(base: *mut u32, node: FdtNode<'static, 'static>) -> Self {
        Self { base, node }
    }

    /// Returns the FDT node of the serial port.
    pub fn fdt_node(&self) -> FdtNode<'static, 'static> {
        self.node
    }

    /// Enables receive interrupts.
    pub fn enable_recv_interrupt(&mut self) {
        // Reference: <https://developer.arm.com/documentation/ddi0183/g/programmers-model/register-descriptions/interrupt-mask-set-clear-register--uartimsc>
        const RXIM: u32 = 1 << 4; // Receive interrupt mask.
        const RTIM: u32 = 1 << 6; // Receive timeout interrupt mask.

        // SAFETY: `base + interrupt_mask_register_offset()` is a valid register of the serial
        // port.
        unsafe {
            let uartimsc = self.base.byte_add(interrupt_mask_register_offset());
            let val = uartimsc.read_volatile();
            uartimsc.write_volatile(val | RXIM | RTIM);
        }
    }

    /// Sends a byte to the serial port.
    pub fn send(&mut self, byte: u8) {
        while tx_fifo_full(self.read_flag_register()) {
            core::hint::spin_loop();
        }
        self.write_data(byte);
    }

    /// Receives a byte from the serial port.
    pub fn recv(&mut self) -> Option<u8> {
        if rx_fifo_empty(self.read_flag_register()) {
            None
        } else {
            Some(self.read_data())
        }
    }

    fn write_data(&mut self, data: u8) {
        // SAFETY: `base + data_register_offset()` is a valid register of the serial port.
        unsafe {
            self.base
                .byte_add(data_register_offset())
                .write_volatile(data as u32);
        }
    }

    fn read_data(&mut self) -> u8 {
        // SAFETY: `base + data_register_offset()` is a valid register of the serial port.
        unsafe { self.base.byte_add(data_register_offset()).read_volatile() as u8 }
    }

    fn read_flag_register(&self) -> u32 {
        // SAFETY: `base + flag_register_offset()` is a valid register of the serial port.
        unsafe { self.base.byte_add(flag_register_offset()).read_volatile() }
    }
}

impl fmt::Write for Pl011Uart {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        for c in s.as_bytes() {
            self.send(*c);
        }
        Ok(())
    }
}

/// Initializes the serial port.
pub(crate) fn init(early_cmdline: &EarlyCmdline) {
    if !early_cmdline.has_early_console {
        return;
    }

    let Some((base_address, fdt_node)) = lookup_pl011_base_address() else {
        return;
    };

    // SAFETY:
    // 1. The base address is valid and correct because it is acquired from the device tree.
    // 2. FIXME: We should ensure the address region is mapped in the boot page table and it
    //    has a correct memory attribute (i.e., device memory).
    // 3. FIXME: We should reserve the address region in `io_mem_allocator` to ensure the
    //    exclusive ownership.
    let pl011 = unsafe { Pl011Uart::new(paddr_to_vaddr(base_address) as *mut u32, fdt_node) };
    SERIAL_PORT.call_once(|| verus_exec_expr! { SpinLock::new(pl011, Ghost(()), Tracked(())) });
}

fn lookup_pl011_base_address() -> Option<(usize, FdtNode<'static, 'static>)> {
    let device_tree = DEVICE_TREE.get().unwrap();
    let stdout_path = device_tree
        .find_node("/chosen")?
        .property("stdout-path")?
        .as_str()?;
    let stdout = device_tree.find_node(stdout_path)?;
    if stdout.compatible()?.all().any(|c| c == "arm,pl011") {
        Some((stdout.reg()?.next()?.starting_address as usize, stdout))
    } else {
        None
    }
}
