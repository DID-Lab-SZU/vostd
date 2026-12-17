// SPDX-License-Identifier: MPL-2.0
//! Four-level Intel extended page tables with tracked 4-KiB backing frames.
use vstd::{arithmetic::power2::*, prelude::*};
use vstd_extra::prelude::*;

use crate::mm::MAX_NR_LEVELS;

use crate::{
    Pod,
    mm::{
        Paddr, PageProperty, PagingConstsTrait, PagingLevel, PodOnce,
        page_prop::{
            CachePolicy, PageFlags, /* PageTableFlags, */ PrivilegedPageFlags as PrivFlags,
        },
        /* page_table::{PteScalar, PteTrait}, */
    },
};

verus! {

#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Clone, Debug, Default)]
pub(crate) struct PagingConsts {}

impl PagingConstsTrait for PagingConsts {
    open const BASE_PAGE_SIZE: usize = 4096;

    open const NR_LEVELS: PagingLevel = 4;

    open const ADDRESS_WIDTH: usize = 48;

    open const VA_SIGN_EXT: bool = false;

    open const HIGHEST_TRANSLATION_LEVEL: PagingLevel = 1;

    /* Verus rejects the `size_of` call in a trait associated constant initializer.
     * Origin Rust: const PTE_SIZE: usize = size_of::<PageTableEntry>();
     */
    open const PTE_SIZE: usize = 8;

    proof fn lemma_paging_consts_requirements() {
        assert(Self::BASE_PAGE_SIZE == 4096) by (compute_only);
        assert(Self::PTE_SIZE == 8) by (compute_only);
        assert(Self::NR_LEVELS <= MAX_NR_LEVELS) by (compute_only);
        lemma_pow2_is_pow2_to64();
        lemma2_to64();
        lemma2_to64_rest();

        vstd::layout::unsigned_int_max_values();
        lemma_usize_pow2_ilog2(12);
        lemma_usize_pow2_ilog2(9);
        lemma_pow2_adds(9, 39);
    }
}

} // verus!
/* VOSTD's `crate::mm::page_prop` does not yet define `PageTableFlags`; define the
 * two software-available bits locally to match Asterinas and `arch::arm::mm`.
 * Origin Rust: <none; new executable code>
 */
bitflags::bitflags! {
    #[derive(Clone, Copy, Debug, Eq, PartialEq)]
    struct PageTableFlags: u8 {
        const AVAIL1 = 0b01000000;
        const AVAIL2 = 0b10000000;
    }
}

bitflags::bitflags! {
    #[derive(Clone, Copy, Debug)]
    struct PteFlags: usize {
        const READABLE   = 1 << 0;
        const WRITABLE   = 1 << 1;
        const EXECUTABLE = 1 << 2;

        // Ignore the guest PAT and use the EPT memory type if CR0.CD is clear.
        const IGNORE_PAT = 1 << 6;

        const ACCESSED   = 1 << 8;
        const DIRTY      = 1 << 9;

        // Bits 11 and 56:52 are ignored by EPT hardware (Intel SDM, Vol. 3C,
        // Section 29.3.2). Preserve OSTD metadata without granting access.
        const PRESENT    = 1 << 11;
        const AVAIL2     = 1 << 52;
        const USER       = 1 << 53;
        const GLOBAL     = 1 << 54;
        const AVAIL1     = 1 << 55;
        #[cfg(feature = "cvm_guest")]
        const SHARED     = 1 << 56;
    }
}

/// Parses a bit-flag bits `val` in the representation of `from` to `to` in bits.
macro_rules! parse_flags {
    ($val:expr, $from:expr, $to:expr) => {
        (($val as usize & $from.bits() as usize) >> $from.bits().ilog2() << $to.bits().ilog2())
    };
}

#[verus_verify]
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, Pod)]
pub(crate) struct PageTableEntry(usize);

verus! {

global layout PageTableEntry is size == 8, align == 8;

} // verus!
#[verus_verify]
impl PageTableEntry {
    const PHYS_MASK: usize = 0xf_ffff_ffff_f000;

    #[verus_verify(dual_spec)]
    #[verus_spec(returns self.is_present())]
    fn is_present(&self) -> bool {
        self.0 & PteFlags::PRESENT.bits() != 0
    }

    #[verus_verify(dual_spec)]
    #[verus_spec(returns self.is_last(level))]
    fn is_last(&self, level: PagingLevel) -> bool {
        level == 1
    }

    #[verifier::when_used_as_spec(prop_spec)]
    #[verus_spec(ret =>
        requires
            self.has_valid_memory_type(),
        ensures
            ret.inv(),
        returns
            self.prop(),
    )]
    fn prop(&self) -> PageProperty {
        proof! {
            lemma_ept_flag_bits();
        }
        /* VOSTD carries `AVAIL1` in `PageFlags` rather than `PrivilegedPageFlags`.
         * Origin Rust:
         * let flags = parse_flags!(self.0, PteFlags::READABLE, PageFlags::R)
         *     | parse_flags!(self.0, PteFlags::WRITABLE, PageFlags::W)
         *     | parse_flags!(self.0, PteFlags::EXECUTABLE, PageFlags::X)
         *     | parse_flags!(self.0, PteFlags::ACCESSED, PageFlags::ACCESSED)
         *     | parse_flags!(self.0, PteFlags::DIRTY, PageFlags::DIRTY)
         *     | parse_flags!(self.0, PteFlags::AVAIL2, PageFlags::AVAIL2);
         * let priv_flags = parse_flags!(self.0, PteFlags::USER, PrivFlags::USER)
         *     | parse_flags!(self.0, PteFlags::GLOBAL, PrivFlags::GLOBAL)
         *     | parse_flags!(self.0, PteFlags::AVAIL1, PrivFlags::AVAIL1);
         */
        let flags = parse_flags!(self.0, PteFlags::READABLE, PageFlags::R)
            | parse_flags!(self.0, PteFlags::WRITABLE, PageFlags::W)
            | parse_flags!(self.0, PteFlags::EXECUTABLE, PageFlags::X)
            | parse_flags!(self.0, PteFlags::ACCESSED, PageFlags::ACCESSED)
            | parse_flags!(self.0, PteFlags::DIRTY, PageFlags::DIRTY)
            | parse_flags!(self.0, PteFlags::AVAIL1, PageFlags::AVAIL1)
            | parse_flags!(self.0, PteFlags::AVAIL2, PageFlags::AVAIL2);
        let priv_flags = parse_flags!(self.0, PteFlags::USER, PrivFlags::USER)
            | parse_flags!(self.0, PteFlags::GLOBAL, PrivFlags::GLOBAL);
        #[cfg(feature = "cvm_guest")]
        let priv_flags = priv_flags | parse_flags!(self.0, PteFlags::SHARED, PrivFlags::SHARED);

        let cache = match (self.0 >> 3) & 0b111 {
            0 => CachePolicy::Uncacheable,
            1 => CachePolicy::WriteCombining,
            4 => CachePolicy::Writethrough,
            5 => CachePolicy::WriteProtected,
            6 => CachePolicy::Writeback,
            _ => unreachable!("invalid EPT memory type"),
        };

        proof! {
            let raw = self.0;
            assert((flags as u8) & 0xdfu8 == (flags as u8)) by (bit_vector)
                requires
                    flags == (((raw & 0x1usize) >> 0u32 << 0u32)
                        | ((raw & 0x2usize) >> 1u32 << 1u32)
                        | ((raw & 0x4usize) >> 2u32 << 2u32)
                        | ((raw & 0x100usize) >> 8u32 << 3u32)
                        | ((raw & 0x200usize) >> 9u32 << 4u32)
                        | ((raw & 0x0080_0000_0000_0000usize) >> 55u32 << 6u32)
                        | ((raw & 0x0010_0000_0000_0000usize) >> 52u32 << 7u32)),
            ;
            assert((priv_flags as u8) & 0x3u8 == (priv_flags as u8)) by (bit_vector)
                requires
                    priv_flags == (((raw & 0x0020_0000_0000_0000usize) >> 53u32 << 0u32)
                        | ((raw & 0x0040_0000_0000_0000usize) >> 54u32 << 1u32)),
            ;
        }

        PageProperty {
            flags: PageFlags::from_bits(flags as u8).unwrap(),
            cache,
            priv_flags: PrivFlags::from_bits(priv_flags as u8).unwrap(),
        }
    }

    #[verifier::when_used_as_spec(pt_flags_spec)]
    #[verus_spec(ret =>
        ensures
            ret.bits() & PageTableFlags::all().bits() == ret.bits(),
        returns
            self.pt_flags(),
    )]
    fn pt_flags(&self) -> PageTableFlags {
        proof! {
            lemma_ept_flag_bits();
        }
        let flags = parse_flags!(self.0, PteFlags::AVAIL1, PageTableFlags::AVAIL1)
            | parse_flags!(self.0, PteFlags::AVAIL2, PageTableFlags::AVAIL2);
        proof! {
            let raw = self.0;
            assert((flags as u8) & 0xc0u8 == (flags as u8)) by (bit_vector)
                requires
                    flags == (((raw & 0x0080_0000_0000_0000usize) >> 55u32 << 6u32)
                        | ((raw & 0x0010_0000_0000_0000usize) >> 52u32 << 7u32)),
            ;
        }
        PageTableFlags::from_bits(flags as u8).unwrap()
    }

    #[verifier::when_used_as_spec(new_page_spec)]
    #[verus_spec(ret =>
        requires
            prop.inv(),
        ensures
            ret.is_present(),
            ret.has_valid_memory_type(),
            ret.0 & Self::PHYS_MASK == paddr & Self::PHYS_MASK,
            ret.0 & (PteFlags::PRESENT.bits() | PteFlags::IGNORE_PAT.bits()
                | PteFlags::READABLE.bits()) == (PteFlags::PRESENT.bits()
                | PteFlags::IGNORE_PAT.bits() | PteFlags::READABLE.bits()),
            ret.prop().cache == prop.cache,
            ret.prop().priv_flags == prop.priv_flags,
            ret.prop().flags == prop.flags.union(PageFlags::R),
            prop.flags.contains(PageFlags::R) ==> ret.prop() == prop,
        returns
            Self::new_page(paddr, _level, prop),
    )]
    fn new_page(paddr: Paddr, _level: PagingLevel, prop: PageProperty) -> Self {
        proof! {
            lemma_ept_flag_bits();
        }
        /* VOSTD carries `AVAIL1` in `PageFlags` rather than `PrivilegedPageFlags`.
         * Origin Rust:
         * let flags = (PteFlags::PRESENT | PteFlags::IGNORE_PAT | PteFlags::READABLE).bits()
         *     | parse_flags!(prop.flags.bits(), PageFlags::W, PteFlags::WRITABLE)
         *     | parse_flags!(prop.flags.bits(), PageFlags::X, PteFlags::EXECUTABLE)
         *     | parse_flags!(prop.flags.bits(), PageFlags::ACCESSED, PteFlags::ACCESSED)
         *     | parse_flags!(prop.flags.bits(), PageFlags::DIRTY, PteFlags::DIRTY)
         *     | parse_flags!(prop.flags.bits(), PageFlags::AVAIL2, PteFlags::AVAIL2)
         *     | parse_flags!(prop.priv_flags.bits(), PrivFlags::USER, PteFlags::USER)
         *     | parse_flags!(prop.priv_flags.bits(), PrivFlags::GLOBAL, PteFlags::GLOBAL)
         *     | parse_flags!(prop.priv_flags.bits(), PrivFlags::AVAIL1, PteFlags::AVAIL1);
         */
        let flags = (PteFlags::PRESENT | PteFlags::IGNORE_PAT | PteFlags::READABLE).bits()
            | parse_flags!(prop.flags.bits(), PageFlags::W, PteFlags::WRITABLE)
            | parse_flags!(prop.flags.bits(), PageFlags::X, PteFlags::EXECUTABLE)
            | parse_flags!(prop.flags.bits(), PageFlags::ACCESSED, PteFlags::ACCESSED)
            | parse_flags!(prop.flags.bits(), PageFlags::DIRTY, PteFlags::DIRTY)
            | parse_flags!(prop.flags.bits(), PageFlags::AVAIL1, PteFlags::AVAIL1)
            | parse_flags!(prop.flags.bits(), PageFlags::AVAIL2, PteFlags::AVAIL2)
            | parse_flags!(prop.priv_flags.bits(), PrivFlags::USER, PteFlags::USER)
            | parse_flags!(prop.priv_flags.bits(), PrivFlags::GLOBAL, PteFlags::GLOBAL);
        #[cfg(feature = "cvm_guest")]
        let flags =
            flags | parse_flags!(prop.priv_flags.bits(), PrivFlags::SHARED, PteFlags::SHARED);

        let memory_type = match prop.cache {
            CachePolicy::Uncacheable => 0,
            CachePolicy::WriteCombining => 1,
            CachePolicy::Writethrough => 4,
            CachePolicy::WriteProtected => 5,
            CachePolicy::Writeback => 6,
        };
        let flags = flags | (memory_type << 3);

        proof! {
            let fb = prop.flags.bits();
            let pb = prop.priv_flags.bits();
            let raw = paddr & Self::PHYS_MASK | flags;
            let dec_flags = Self::decode_flags_spec(raw);
            let dec_priv = Self::decode_priv_flags_spec(raw);
            assert(
                (raw & 0x800usize) != 0
                && ((raw >> 3) & 0b111usize) == memory_type
                && (raw & 0xf_ffff_ffff_f000usize) == (paddr & 0xf_ffff_ffff_f000usize)
                && (raw & (0x800usize | 0x40usize | 0x1usize)) == (0x800usize | 0x40usize | 0x1usize)
                && dec_flags == (fb | 0x1u8)
                && (dec_flags & 0xdfu8) == dec_flags
                && dec_priv == pb
                && (dec_priv & 0x3u8) == dec_priv
                && ((fb & 0x1u8) == 0x1u8 ==> dec_flags == fb)
            ) by (bit_vector)
                requires
                    (fb & 0xdfu8) == fb,
                    (pb & 0x3u8) == pb,
                    memory_type == 0usize || memory_type == 1usize || memory_type == 4usize
                        || memory_type == 5usize || memory_type == 6usize,
                    flags == (((0x800usize | 0x40usize | 0x1usize)
                        | (((fb as usize) & 0x2usize) >> 1u32 << 1u32)
                        | (((fb as usize) & 0x4usize) >> 2u32 << 2u32)
                        | (((fb as usize) & 0x8usize) >> 3u32 << 8u32)
                        | (((fb as usize) & 0x10usize) >> 4u32 << 9u32)
                        | (((fb as usize) & 0x40usize) >> 6u32 << 55u32)
                        | (((fb as usize) & 0x80usize) >> 7u32 << 52u32)
                        | (((pb as usize) & 0x1usize) >> 0u32 << 53u32)
                        | (((pb as usize) & 0x2usize) >> 1u32 << 54u32))
                        | (memory_type << 3)),
                    raw == (paddr & 0xf_ffff_ffff_f000usize | flags),
                    dec_flags == ((((raw & 0x1usize) >> 0u32 << 0u32)
                        | ((raw & 0x2usize) >> 1u32 << 1u32)
                        | ((raw & 0x4usize) >> 2u32 << 2u32)
                        | ((raw & 0x100usize) >> 8u32 << 3u32)
                        | ((raw & 0x200usize) >> 9u32 << 4u32)
                        | ((raw & 0x0080_0000_0000_0000usize) >> 55u32 << 6u32)
                        | ((raw & 0x0010_0000_0000_0000usize) >> 52u32 << 7u32)) as u8),
                    dec_priv == ((((raw & 0x0020_0000_0000_0000usize) >> 53u32 << 0u32)
                        | ((raw & 0x0040_0000_0000_0000usize) >> 54u32 << 1u32)) as u8),
            ;
            let res = Self(raw);
            PageFlags::lemma_eq_from_bits(res.prop().flags, prop.flags.union(PageFlags::R));
            PrivFlags::lemma_eq_from_bits(res.prop().priv_flags, prop.priv_flags);
            if prop.flags.contains(PageFlags::R) {
                PageFlags::lemma_eq_from_bits(res.prop().flags, prop.flags);
            }
        }

        Self(paddr & Self::PHYS_MASK | flags)
    }

    #[verifier::when_used_as_spec(new_pt_spec)]
    #[verus_spec(ret =>
        ensures
            ret.is_present(),
            ret.0 & Self::PHYS_MASK == paddr & Self::PHYS_MASK,
            ret.0 & (PteFlags::PRESENT.bits() | PteFlags::READABLE.bits()
                | PteFlags::WRITABLE.bits() | PteFlags::EXECUTABLE.bits())
                == (PteFlags::PRESENT.bits() | PteFlags::READABLE.bits()
                    | PteFlags::WRITABLE.bits() | PteFlags::EXECUTABLE.bits()),
            ret.pt_flags() == PageTableFlags::from_bits_truncate(pt_flags.bits()),
            (pt_flags.bits() & PageTableFlags::all().bits() == pt_flags.bits())
                ==> ret.pt_flags() == pt_flags,
        returns
            Self::new_pt(paddr, pt_flags),
    )]
    fn new_pt(paddr: Paddr, pt_flags: PageTableFlags) -> Self {
        proof! {
            lemma_ept_flag_bits();
        }
        let flags =
            (PteFlags::PRESENT | PteFlags::READABLE | PteFlags::WRITABLE | PteFlags::EXECUTABLE)
                .bits()
                | parse_flags!(pt_flags.bits(), PageTableFlags::AVAIL1, PteFlags::AVAIL1)
                | parse_flags!(pt_flags.bits(), PageTableFlags::AVAIL2, PteFlags::AVAIL2);
        proof! {
            let ptb = pt_flags.bits();
            let raw = paddr & Self::PHYS_MASK | flags;
            let dec_pt = Self::decode_pt_flags_spec(raw);
            assert(
                (raw & 0x800usize) != 0
                && (raw & 0xf_ffff_ffff_f000usize) == (paddr & 0xf_ffff_ffff_f000usize)
                && (raw & (0x800usize | 0x1usize | 0x2usize | 0x4usize))
                    == (0x800usize | 0x1usize | 0x2usize | 0x4usize)
                && dec_pt == (ptb & 0xc0u8)
                && (dec_pt & 0xc0u8) == dec_pt
            ) by (bit_vector)
                requires
                    flags == ((0x800usize | 0x1usize | 0x2usize | 0x4usize)
                        | (((ptb as usize) & 0x40usize) >> 6u32 << 55u32)
                        | (((ptb as usize) & 0x80usize) >> 7u32 << 52u32)),
                    raw == (paddr & 0xf_ffff_ffff_f000usize | flags),
                    dec_pt == ((((raw & 0x0080_0000_0000_0000usize) >> 55u32 << 6u32)
                        | ((raw & 0x0010_0000_0000_0000usize) >> 52u32 << 7u32)) as u8),
            ;
            let res = Self(raw);
            PageTableFlags::lemma_eq_from_bits(
                res.pt_flags(),
                PageTableFlags::from_bits_truncate(ptb),
            );
            if ptb & PageTableFlags::all().bits() == ptb {
                PageTableFlags::lemma_eq_from_bits(res.pt_flags(), pt_flags);
            }
        }
        Self(paddr & Self::PHYS_MASK | flags)
    }

    verus! {

spec fn has_valid_memory_type(&self) -> bool {
    let mt = (self.0 >> 3) & 0b111;
    mt == 0 || mt == 1 || mt == 4 || mt == 5 || mt == 6
}

closed spec fn decode_flags_spec(raw: usize) -> u8 {
    (parse_flags!(raw, PteFlags::READABLE, PageFlags::R)
        | parse_flags!(raw, PteFlags::WRITABLE, PageFlags::W)
        | parse_flags!(raw, PteFlags::EXECUTABLE, PageFlags::X)
        | parse_flags!(raw, PteFlags::ACCESSED, PageFlags::ACCESSED)
        | parse_flags!(raw, PteFlags::DIRTY, PageFlags::DIRTY)
        | parse_flags!(raw, PteFlags::AVAIL1, PageFlags::AVAIL1)
        | parse_flags!(raw, PteFlags::AVAIL2, PageFlags::AVAIL2)) as u8
}

closed spec fn decode_priv_flags_spec(raw: usize) -> u8 {
    (parse_flags!(raw, PteFlags::USER, PrivFlags::USER)
        | parse_flags!(raw, PteFlags::GLOBAL, PrivFlags::GLOBAL)) as u8
}

closed spec fn decode_cache_spec(raw: usize) -> CachePolicy {
    match (raw >> 3) & 0b111 {
        0 => CachePolicy::Uncacheable,
        1 => CachePolicy::WriteCombining,
        4 => CachePolicy::Writethrough,
        5 => CachePolicy::WriteProtected,
        _ => CachePolicy::Writeback,
    }
}

closed spec fn prop_spec(&self) -> PageProperty {
    PageProperty {
        flags: PageFlags::from_bits(Self::decode_flags_spec(self.0))->0,
        cache: Self::decode_cache_spec(self.0),
        priv_flags: PrivFlags::from_bits(Self::decode_priv_flags_spec(self.0))->0,
    }
}

closed spec fn decode_pt_flags_spec(raw: usize) -> u8 {
    (parse_flags!(raw, PteFlags::AVAIL1, PageTableFlags::AVAIL1)
        | parse_flags!(raw, PteFlags::AVAIL2, PageTableFlags::AVAIL2)) as u8
}

closed spec fn pt_flags_spec(&self) -> PageTableFlags {
    PageTableFlags::from_bits(Self::decode_pt_flags_spec(self.0))->0
}

closed spec fn encode_memory_type_spec(cache: CachePolicy) -> usize {
    match cache {
        CachePolicy::Uncacheable => 0,
        CachePolicy::WriteCombining => 1,
        CachePolicy::Writethrough => 4,
        CachePolicy::WriteProtected => 5,
        CachePolicy::Writeback => 6,
    }
}

closed spec fn encode_page_spec(paddr: Paddr, prop: PageProperty) -> usize {
    let flags = (PteFlags::PRESENT.bits() | PteFlags::IGNORE_PAT.bits() | PteFlags::READABLE.bits())
        | parse_flags!(prop.flags.bits(), PageFlags::W, PteFlags::WRITABLE)
        | parse_flags!(prop.flags.bits(), PageFlags::X, PteFlags::EXECUTABLE)
        | parse_flags!(prop.flags.bits(), PageFlags::ACCESSED, PteFlags::ACCESSED)
        | parse_flags!(prop.flags.bits(), PageFlags::DIRTY, PteFlags::DIRTY)
        | parse_flags!(prop.flags.bits(), PageFlags::AVAIL1, PteFlags::AVAIL1)
        | parse_flags!(prop.flags.bits(), PageFlags::AVAIL2, PteFlags::AVAIL2)
        | parse_flags!(prop.priv_flags.bits(), PrivFlags::USER, PteFlags::USER)
        | parse_flags!(prop.priv_flags.bits(), PrivFlags::GLOBAL, PteFlags::GLOBAL);
    let flags = flags | (Self::encode_memory_type_spec(prop.cache) << 3);
    paddr & Self::PHYS_MASK | flags
}

closed spec fn new_page_spec(paddr: Paddr, _level: PagingLevel, prop: PageProperty) -> Self {
    Self(Self::encode_page_spec(paddr, prop))
}

closed spec fn encode_pt_spec(paddr: Paddr, pt_flags: PageTableFlags) -> usize {
    let flags = (PteFlags::PRESENT.bits() | PteFlags::READABLE.bits() | PteFlags::WRITABLE.bits()
        | PteFlags::EXECUTABLE.bits())
        | parse_flags!(pt_flags.bits(), PageTableFlags::AVAIL1, PteFlags::AVAIL1)
        | parse_flags!(pt_flags.bits(), PageTableFlags::AVAIL2, PteFlags::AVAIL2);
    paddr & Self::PHYS_MASK | flags
}

closed spec fn new_pt_spec(paddr: Paddr, pt_flags: PageTableFlags) -> Self {
    Self(Self::encode_pt_spec(paddr, pt_flags))
}

} // verus!
}

#[verus_verify]
impl PodOnce for PageTableEntry {}

/*// SAFETY: The implementation is safe because:
//  - `from_usize` and `into_usize` are not overridden;
//  - `from_repr` and `repr` are correctly implemented;
//  - a zeroed PTE represents an absent entry.
unsafe impl PteTrait for PageTableEntry {
    fn from_repr(repr: &PteScalar, level: PagingLevel) -> Self {
        match repr {
            PteScalar::Absent => PageTableEntry(0),
            PteScalar::PageTable(paddr, flags) => Self::new_pt(*paddr, *flags),
            PteScalar::Mapped(paddr, prop) => Self::new_page(*paddr, level, *prop),
        }
    }

    fn to_repr(&self, level: PagingLevel) -> PteScalar {
        if !self.is_present() {
            return PteScalar::Absent;
        }

        let paddr = self.0 & Self::PHYS_MASK;
        if self.is_last(level) {
            PteScalar::Mapped(paddr, self.prop())
        } else {
            PteScalar::PageTable(paddr, self.pt_flags())
        }
    }
}

#[cfg(ktest)]
mod test {
    use super::*;
    use crate::prelude::*;

    #[ktest]
    fn leaf_encoding() {
        let paddr = 0x1234_5000;
        for (flags, cache, hardware_bits) in [
            (PageFlags::RW, CachePolicy::Writeback, 0b011 | (6 << 3)),
            (PageFlags::RX, CachePolicy::Uncacheable, 0b101),
        ] {
            let prop = PageProperty::new_guest(flags, cache);
            let entry = PageTableEntry::from_repr(&PteScalar::Mapped(paddr, prop), 1);
            assert_eq!(entry.as_usize() & 0x3f, hardware_bits);
            assert_eq!(entry.as_usize() & PageTableEntry::PHYS_MASK, paddr);
            assert_eq!(entry.to_repr(1), PteScalar::Mapped(paddr, prop));
        }
    }
}*/

// Auxiliary proof functions.
verus! {

proof fn lemma_ept_flag_bits()
    ensures
        PteFlags::READABLE.bits() == 0x1,
        PteFlags::READABLE.bits().ilog2() == 0,
        PteFlags::WRITABLE.bits() == 0x2,
        PteFlags::WRITABLE.bits().ilog2() == 1,
        PteFlags::EXECUTABLE.bits() == 0x4,
        PteFlags::EXECUTABLE.bits().ilog2() == 2,
        PteFlags::IGNORE_PAT.bits() == 0x40,
        PteFlags::ACCESSED.bits() == 0x100,
        PteFlags::ACCESSED.bits().ilog2() == 8,
        PteFlags::DIRTY.bits() == 0x200,
        PteFlags::DIRTY.bits().ilog2() == 9,
        PteFlags::PRESENT.bits() == 0x800,
        PteFlags::AVAIL2.bits() == 0x0010_0000_0000_0000,
        PteFlags::AVAIL2.bits().ilog2() == 52,
        PteFlags::USER.bits() == 0x0020_0000_0000_0000,
        PteFlags::USER.bits().ilog2() == 53,
        PteFlags::GLOBAL.bits() == 0x0040_0000_0000_0000,
        PteFlags::GLOBAL.bits().ilog2() == 54,
        PteFlags::AVAIL1.bits() == 0x0080_0000_0000_0000,
        PteFlags::AVAIL1.bits().ilog2() == 55,
        PageFlags::R.bits() == 0x1,
        PageFlags::R.bits().ilog2() == 0,
        PageFlags::W.bits() == 0x2,
        PageFlags::W.bits().ilog2() == 1,
        PageFlags::X.bits() == 0x4,
        PageFlags::X.bits().ilog2() == 2,
        PageFlags::ACCESSED.bits() == 0x8,
        PageFlags::ACCESSED.bits().ilog2() == 3,
        PageFlags::DIRTY.bits() == 0x10,
        PageFlags::DIRTY.bits().ilog2() == 4,
        PageFlags::AVAIL1.bits() == 0x40,
        PageFlags::AVAIL1.bits().ilog2() == 6,
        PageFlags::AVAIL2.bits() == 0x80,
        PageFlags::AVAIL2.bits().ilog2() == 7,
        PageFlags::all().bits() == 0xdf,
        PrivFlags::USER.bits() == 0x1,
        PrivFlags::USER.bits().ilog2() == 0,
        PrivFlags::GLOBAL.bits() == 0x2,
        PrivFlags::GLOBAL.bits().ilog2() == 1,
        PrivFlags::all().bits() == 0x3,
        PageTableFlags::AVAIL1.bits() == 0x40,
        PageTableFlags::AVAIL1.bits().ilog2() == 6,
        PageTableFlags::AVAIL2.bits() == 0x80,
        PageTableFlags::AVAIL2.bits().ilog2() == 7,
        PageTableFlags::all().bits() == 0xc0,
{
    broadcast use
        PageFlags::lemma_consts,
        PrivFlags::lemma_consts,
        PteFlags::lemma_consts,
        PageTableFlags::lemma_consts,
    ;

    assert(PteFlags::READABLE.bits() == 0x1) by (compute_only);
    assert(PteFlags::WRITABLE.bits() == 0x2) by (compute_only);
    assert(PteFlags::EXECUTABLE.bits() == 0x4) by (compute_only);
    assert(PteFlags::IGNORE_PAT.bits() == 0x40) by (compute_only);
    assert(PteFlags::ACCESSED.bits() == 0x100) by (compute_only);
    assert(PteFlags::DIRTY.bits() == 0x200) by (compute_only);
    assert(PteFlags::PRESENT.bits() == 0x800) by (compute_only);
    assert(PteFlags::AVAIL2.bits() == 0x0010_0000_0000_0000) by (compute_only);
    assert(PteFlags::USER.bits() == 0x0020_0000_0000_0000) by (compute_only);
    assert(PteFlags::GLOBAL.bits() == 0x0040_0000_0000_0000) by (compute_only);
    assert(PteFlags::AVAIL1.bits() == 0x0080_0000_0000_0000) by (compute_only);
    lemma2_to64();
    lemma2_to64_rest();
    lemma_u8_ilog2_to8();
    lemma_usize_pow2_ilog2(0);
    lemma_usize_pow2_ilog2(1);
    lemma_usize_pow2_ilog2(2);
    lemma_usize_pow2_ilog2(8);
    lemma_usize_pow2_ilog2(9);
    lemma_usize_pow2_ilog2(52);
    lemma_usize_pow2_ilog2(53);
    lemma_usize_pow2_ilog2(54);
    lemma_usize_pow2_ilog2(55);
    assert((0u8 | 0x1u8 | 0x2u8 | 0x4u8 | 0x3u8 | 0x5u8 | 0x7u8 | 0x8u8 | 0x10u8 | 0x40u8 | 0x80u8)
        == 0xdfu8) by (bit_vector);
    assert((0u8 | 0x1u8 | 0x2u8 | 0u8) == 0x3u8) by (bit_vector);
    assert((0u8 | 0x40u8 | 0x80u8) == 0xc0u8) by (bit_vector);
}

} // verus!
