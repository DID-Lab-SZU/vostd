// SPDX-License-Identifier: MPL-2.0
//! NS16550A UART.
//!
//! This is used as an early console in x86 and LoongArch. It also exists on some (but not all)
//! RISC-V and ARM platforms.
//!
//! Reference: <https://bitsavers.trailing-edge.com/components/national/_appNotes/AN-0491.pdf>
use vstd::prelude::*;

use core::fmt;

/// Registers of a NS16550A UART.
#[repr(u8)]
#[derive(Clone, Copy, Debug)]
#[verus_verify]
pub enum Ns16550aRegister {
    /// Receive/Transmit Data Register or Divisor Latch Low.
    DataOrDivisorLo,
    /// Interrupt Enable Register or Divisor Latch High.
    IntEnOrDivisorHi,
    /// FIFO Control Register.
    FifoCtrl,
    /// Line Control Register.
    LineCtrl,
    /// Modem Control Register.
    ModemCtrl,
    /// Line Status Register.
    LineStat,
    /// Modem Status Register.
    ModemStat,
}

impl Ns16550aRegister {
    /// A variant with the largest value.
    pub const MAX: Self = Self::ModemStat;
}

verus! {

/// A trait that provides methods to access NS16550A registers.
///
/// The register file of the device is modeled by [`Self::reg`]. Reading and writing a
/// register is the trusted boundary between the kernel and the device: the device may return
/// any value on a read, and a write is the only operation that changes the modeled state.
/// Everything above this boundary (e.g., the driver logic in [`Ns16550aUart`]) is verified
/// against the model.
pub trait Ns16550aAccess {
    /// The abstract contents of the register `reg`.
    spec fn reg(&self, reg: Ns16550aRegister) -> u8;

    /// Reads from an NS16550A register.
    #[verifier::external_body]
    fn read(&self, reg: Ns16550aRegister) -> u8
        returns
            self.reg(reg),
    ;

    /// Writes to an NS16550A register.
    #[verifier::external_body]
    fn write(&mut self, reg: Ns16550aRegister, val: u8)
        ensures
            final(self).reg(reg) == val,
            forall|other: Ns16550aRegister|
                other != reg ==> #[trigger] final(self).reg(other) == old(self).reg(other),
    ;
}

} // verus!

/// An NS16550A UART.
#[derive(Debug)]
#[verus_verify]
pub struct Ns16550aUart<A: Ns16550aAccess> {
    access: A,
}

verus! {

/// The data-ready (DR) bit of the line status register.
pub const LINE_STAT_DR: u8 = 0x01;

/// The transmitter-holding-register-empty (THRE) bit of the line status register.
const LINE_STAT_THRE: u8 = 0x20;

impl<A: Ns16550aAccess> Ns16550aUart<A> {
    /// The modeled contents of the register `reg`.
    pub closed spec fn reg(&self, reg: Ns16550aRegister) -> u8 {
        self.access.reg(reg)
    }
}

} // verus!

impl<A: Ns16550aAccess> Ns16550aUart<A> {
    /// Creates a new instance.
    pub const fn new(access: A) -> Self {
        Self { access }
    }

    /// Initializes the device.
    ///
    /// This will set the baud rate to 115200 bps and configure IRQs to trigger when new data is
    /// received.
    #[verus_verify]
    #[verus_spec(ensures
        final(self).reg(Ns16550aRegister::LineCtrl) == 0x03,
        final(self).reg(Ns16550aRegister::DataOrDivisorLo) == 0x01,
        final(self).reg(Ns16550aRegister::IntEnOrDivisorHi) == 0x01,
        final(self).reg(Ns16550aRegister::FifoCtrl) == 0x00,
        final(self).reg(Ns16550aRegister::ModemCtrl) == 0x0B,
    )]
    pub fn init(&mut self) {
        // Divisor Latch Access Bit.
        const DLAB: u8 = 0x80;

        // Baud Rate: 115200 bps / divisor
        self.access.write(Ns16550aRegister::LineCtrl, DLAB);
        self.access.write(Ns16550aRegister::DataOrDivisorLo, 0x01);
        self.access.write(Ns16550aRegister::IntEnOrDivisorHi, 0x00);

        // Line Control: 8-bit, no parity, one stop bit.
        self.access.write(Ns16550aRegister::LineCtrl, 0x03);
        // FIFO Control: Disabled.
        self.access.write(Ns16550aRegister::FifoCtrl, 0x00);
        // Modem Control: IRQs enabled, RTS/DSR set.
        self.access.write(Ns16550aRegister::ModemCtrl, 0x0B);
        // Interrupt Enable: IRQs on received data.
        self.access.write(Ns16550aRegister::IntEnOrDivisorHi, 0x01);
    }

    /// Sends a byte.
    ///
    /// If no room is available, it will spin until there is room.
    #[verus_verify]
    #[verifier::exec_allows_no_decreases_clause]
    #[verus_spec(ensures
        final(self).reg(Ns16550aRegister::DataOrDivisorLo) == data,
    )]
    pub fn send(&mut self, data: u8) {
        // The device decides when the transmitter has room, so this loop has no verified
        // termination (hence `exec_allows_no_decreases_clause` on the function).
        while (self.line_stat() & LINE_STAT_THRE) == 0 {
            core::hint::spin_loop();
        }

        self.access.write(Ns16550aRegister::DataOrDivisorLo, data);
    }

    /// Receives a byte.
    ///
    /// If no byte is available, it will return `None`.
    #[verus_verify]
    #[verus_spec(ret => ensures
        (old(self).reg(Ns16550aRegister::LineStat) & LINE_STAT_DR) != 0 ==> ret is Some,
        ret matches Some(b) ==> b == old(self).reg(Ns16550aRegister::DataOrDivisorLo),
    )]
    pub fn recv(&mut self) -> Option<u8> {
        let stat = self.line_stat();
        if (stat & LINE_STAT_DR) == 0 {
            return None;
        }

        Some(self.access.read(Ns16550aRegister::DataOrDivisorLo))
    }

    #[verus_verify]
    #[verus_spec(returns self.reg(Ns16550aRegister::LineStat))]
    fn line_stat(&self) -> u8 {
        self.access.read(Ns16550aRegister::LineStat)
    }
}

impl<A: Ns16550aAccess> fmt::Write for Ns16550aUart<A> {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        for c in s.as_bytes() {
            if *c == b'\n' {
                self.send(b'\r');
            }
            self.send(*c);
        }
        Ok(())
    }
}
