//! Exact finite permutation groups. Points are zero based; products act on the right.
//!
//! ```
//! use caylex::{Permutation, PermutationGroup, Result};
//! # fn main() -> Result<()> {
//! let g = PermutationGroup::new(4, vec![
//!     Permutation::from_cycles(4, &[&[0, 1, 2, 3]])?,
//!     Permutation::from_cycles(4, &[&[0, 1]])?,
//! ])?;
//! assert_eq!(g.order().to_string(), "24");
//! assert!(g.contains(&Permutation::from_cycles(4, &[&[0, 2]])?)?);
//! assert_eq!(g.point_stabilizer(0)?.order().to_string(), "6");
//! g.verify()?;
//! # Ok(()) }
//! ```
pub use caylex_bsgs::{
    BuildOptions, BuildStats, CERTIFIED_AUDIT_SAMPLES, InputGeneratorSlp, MembershipWorkspace,
    OrderCertificate, PermutationGroup, PrefixSifter, RightCoset, SlpInstruction,
    VerificationMethod, VerificationReport, jerrum_filter,
};
pub use caylex_core::{
    ENGINE_VERSION, Error, GroupOrder, ResourceContext, ResourceLimits, ResourceScope, Result,
};
pub use caylex_graph::{
    CANONICAL_CODE_VERSION, ColoredDigraph, ColoredDigraphTransporter, Graph, GraphResult,
    GraphTransporter, STRUCTURAL_CANONICAL_CODE_VERSION, SearchConfig, SearchStats,
    StructuralGraphResult, StructureStats, analyze_parallel,
};
pub use caylex_permutation::Permutation;
pub use caylex_realization as realization;
pub use caylex_search::{
    BranchContext, CanonicalAction, CanonicalInGroupResult, CentralizerRefiner, ColoredCsrView,
    ExtraVertexRefiner, GroupRefiner, NormalizerRefiner, Partition, RBase,
    RELATIVE_CANONICAL_CODE_VERSION, RefinementContext, Refiner, RefinerSession, SearchProblem,
    SetRefiner, Side, Structure, SubgroupResult, TransporterResult, TupleRefiner,
    canonical_in_group, center, centralizer, extra_vertex_digraph_stabilizer, intersection,
    normalizer, set_stabilizer, set_transporter, structure_stabilizer, structure_transporter,
    tuple_stabilizer, tuple_transporter,
};
