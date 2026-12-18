// SPDX-License-Identifier: MPL-2.0
use fdt::node::FdtNode;
use vstd::prelude::*;

verus! {

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExFdtNode<'b, 'a: 'b>(FdtNode<'b, 'a>);

} // verus!
