// SPDX-License-Identifier: MPL-2.0
use vstd::prelude::*;

#[verus_verify]
pub(crate) struct IrqRemapping {
    _private: (),
}

#[verus_verify]
impl IrqRemapping {
    #[verus_verify(dual_spec)]
    #[verus_spec(returns Self::new())]
    pub(crate) const fn new() -> Self {
        Self { _private: () }
    }

    /// Initializes the remapping entry for the specific IRQ number.
    ///
    /// This will do nothing if the entry is already initialized or interrupt
    /// remapping is disabled or not supported by the architecture.
    #[verus_spec(opens_invariants none no_unwind)]
    pub(crate) fn init(&self, _irq_num: u8) {}

    /// Gets the remapping index of the IRQ line.
    ///
    /// This method will return `None` if interrupt remapping is disabled or
    /// not supported by the architecture.
    #[verus_spec(returns None::<u16>)]
    pub(crate) fn remapping_index(&self) -> Option<u16> {
        None
    }
}
