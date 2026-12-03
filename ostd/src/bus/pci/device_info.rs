// SPDX-License-Identifier: MPL-2.0
//! PCI device Information
use vstd::prelude::*;

use core::iter;

#[cfg(target_arch = "x86_64")]
use super::cfg_space::PciDeviceCommonCfgOffset;

/// PCI device ID
#[verus_verify]
#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub struct PciDeviceId {
    /// Vendor ID
    pub vendor_id: u16,
    /// Device ID
    pub device_id: u16,
    /// Revision ID
    pub revision_id: u8,
    /// Programming Interface Byte
    pub prog_if: u8,
    /// Specifies the specific function the device performs.
    pub subclass: u8,
    /// Specifies the type of function the device performs.
    pub class: u8,
    /// Subsystem Vendor ID
    pub subsystem_vendor_id: u16,
    /// Subsystem ID
    pub subsystem_id: u16,
}

#[cfg(target_arch = "x86_64")]
#[verus_verify]
impl PciDeviceId {
    /// Each sample is a separate configuration read, not a coherent device snapshot.
    #[verus_spec(r =>
        with -> samples: Ghost<Seq<u32>>,
        ensures
            samples@.len() == 8,
            r.vendor_id as u32 == (samples@[0] & 0xffff),
            r.device_id as u32 == ((samples@[1] >> 16) & 0xffff),
            r.revision_id as u32 == (samples@[2] & 0xff),
            r.prog_if as u32 == ((samples@[3] >> 8) & 0xff),
            r.subclass as u32 == ((samples@[4] >> 16) & 0xff),
            r.class as u32 == ((samples@[5] >> 24) & 0xff),
            r.subsystem_vendor_id as u32 == (samples@[6] & 0xffff),
            r.subsystem_id as u32 == ((samples@[7] >> 16) & 0xffff),
    )]
    pub(super) fn new(location: PciDeviceLocation) -> Self {
        proof_with!(=> Ghost(sample_0));
        let vendor_id = location.read16(PciDeviceCommonCfgOffset::VendorId as u16);
        proof_with!(=> Ghost(sample_1));
        let device_id = location.read16(PciDeviceCommonCfgOffset::DeviceId as u16);
        proof_with!(=> Ghost(sample_2));
        let revision_id = location.read8(PciDeviceCommonCfgOffset::RevisionId as u16);
        proof_with!(=> Ghost(sample_3));
        let prog_if = location.read8(PciDeviceCommonCfgOffset::ClassCode as u16);
        proof_with!(=> Ghost(sample_4));
        let subclass = location.read8(PciDeviceCommonCfgOffset::ClassCode as u16 + 1);
        proof_with!(=> Ghost(sample_5));
        let class = location.read8(PciDeviceCommonCfgOffset::ClassCode as u16 + 2);
        proof_with!(=> Ghost(sample_6));
        let subsystem_vendor_id =
            location.read16(PciDeviceCommonCfgOffset::SubsystemVendorId as u16);
        proof_with!(=> Ghost(sample_7));
        let subsystem_id = location.read16(PciDeviceCommonCfgOffset::SubsystemId as u16);
        proof! {
            assert(((((0x00u16) as usize) & 0b10) << 3) == 0) by (compute_only);
            assert(((((0x02u16) as usize) & 0b10) << 3) == 16) by (compute_only);
            assert(((((0x08u16) as usize) & 0b11) << 3) == 0) by (compute_only);
            assert(((((0x09u16) as usize) & 0b11) << 3) == 8) by (compute_only);
            assert(((((0x09u16 + 1) as usize) & 0b11) << 3) == 16) by (compute_only);
            assert(((((0x09u16 + 2) as usize) & 0b11) << 3) == 24) by (compute_only);
            assert(((((0x2Cu16) as usize) & 0b10) << 3) == 0) by (compute_only);
            assert(((((0x2Eu16) as usize) & 0b10) << 3) == 16) by (compute_only);
            assert(sample_0 >> 0 == sample_0) by (bit_vector);
            assert(sample_2 >> 0 == sample_2) by (bit_vector);
            assert(sample_6 >> 0 == sample_6) by (bit_vector);
        }
        proof_decl! {
            let ghost samples = seq![sample_0, sample_1, sample_2, sample_3, sample_4, sample_5, sample_6, sample_7];
        }
        proof_with!(|= Ghost(samples));
        Self {
            vendor_id,
            device_id,
            revision_id,
            prog_if,
            subclass,
            class,
            subsystem_vendor_id,
            subsystem_id,
        }
    }
}

/// PCI device Location
#[verus_verify]
#[derive(Debug, Copy, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PciDeviceLocation {
    /// Bus number
    pub bus: u8,
    /// Device number with max 31
    pub device: u8,
    /// Device number with max 7
    pub function: u8,
}

impl PciDeviceLocation {
    const MIN_BUS: u8 = 0;
    const MAX_BUS: u8 = 255;
    const MIN_DEVICE: u8 = 0;
    const MAX_DEVICE: u8 = 31;
    const MIN_FUNCTION: u8 = 0;
    const MAX_FUNCTION: u8 = 7;

    /// Returns an iterator that enumerates all possible PCI device locations.
    pub fn all() -> impl Iterator<Item = PciDeviceLocation> {
        iter::from_coroutine(
            #[coroutine]
            || {
                for bus in Self::MIN_BUS..=Self::MAX_BUS {
                    for device in Self::MIN_DEVICE..=Self::MAX_DEVICE {
                        for function in Self::MIN_FUNCTION..=Self::MAX_FUNCTION {
                            let loc = PciDeviceLocation {
                                bus,
                                device,
                                function,
                            };
                            yield loc;
                        }
                    }
                }
            },
        )
    }
}

#[verus_verify]
impl PciDeviceLocation {
    /// The page table of all devices is the same. So we can use any device ID.
    /// FIXME: distinguish different device id.
    #[verus_verify(dual_spec)]
    #[verus_spec(returns Self::zero())]
    pub fn zero() -> Self {
        Self {
            bus: 0,
            device: 0,
            function: 0,
        }
    }
}

#[cfg(target_arch = "x86_64")]
#[verus_verify]
impl PciDeviceLocation {
    pub(super) const BIT32_ALIGN_MASK: u16 = 0xFFFC;

    #[verus_spec(r =>
        with -> sample: Ghost<u32>,
        ensures r as u32 == ((sample@ >> ((offset as usize & 0b11) << 3)) & 0xFF),
    )]
    pub(super) fn read8(&self, offset: u16) -> u8 {
        proof! {
            assert((offset & 0xFFFCu16) & 0b11 == 0) by (bit_vector);
            assert(((offset as usize & 0b11) << 3) < 32) by (bit_vector);
        }
        let val = self.read32(offset & Self::BIT32_ALIGN_MASK);
        proof! {
            assert((((val >> ((offset as usize & 0b11) << 3)) & 0xFF) as u8) as u32 == ((val >> ((offset as usize & 0b11) << 3)) & 0xFF)) by (bit_vector);
        }
        proof_with!(|= Ghost(val));
        ((val >> ((offset as usize & 0b11) << 3)) & 0xFF) as u8
    }

    #[verus_spec(r =>
        with -> sample: Ghost<u32>,
        ensures r as u32 == ((sample@ >> ((offset as usize & 0b10) << 3)) & 0xFFFF),
    )]
    pub(super) fn read16(&self, offset: u16) -> u16 {
        proof! {
            assert((offset & 0xFFFCu16) & 0b11 == 0) by (bit_vector);
            assert(((offset as usize & 0b10) << 3) < 32) by (bit_vector);
        }
        let val = self.read32(offset & Self::BIT32_ALIGN_MASK);
        proof! {
            assert((((val >> ((offset as usize & 0b10) << 3)) & 0xFFFF) as u16) as u32 == ((val >> ((offset as usize & 0b10) << 3)) & 0xFFFF)) by (bit_vector);
        }
        proof_with!(|= Ghost(val));
        ((val >> ((offset as usize & 0b10) << 3)) & 0xFFFF) as u16
    }

    #[verus_spec(requires offset & 0b11 == 0)]
    pub(super) fn read32(&self, offset: u16) -> u32 {
        debug_assert!(
            (offset & 0b11) == 0,
            "misaligned PCI configuration dword u32 read"
        );
        crate::arch::pci::read32(self, offset as u32).unwrap()
    }
}

/*
impl PciDeviceLocation {
    pub(super) fn write8(&self, offset: u16, val: u8) {
        let old = self.read32(offset & Self::BIT32_ALIGN_MASK);
        let dest = (offset as usize & 0b11) << 3;
        let mask = (0xFF << dest) as u32;
        self.write32(
            offset & Self::BIT32_ALIGN_MASK,
            (((val as u32) << dest) | (old & !mask)).to_le(),
        );
    }

    pub(super) fn write16(&self, offset: u16, val: u16) {
        let old = self.read32(offset & Self::BIT32_ALIGN_MASK);
        let dest = (offset as usize & 0b10) << 3;
        let mask = (0xFFFF << dest) as u32;
        self.write32(
            offset & Self::BIT32_ALIGN_MASK,
            (((val as u32) << dest) | (old & !mask)).to_le(),
        );
    }

    pub(super) fn write32(&self, offset: u16, val: u32) {
        debug_assert!(
            (offset & 0b11) == 0,
            "misaligned PCI configuration dword u32 write"
        );
        crate::arch::pci::write32(self, offset as u32, val).unwrap()
    }
}
*/
