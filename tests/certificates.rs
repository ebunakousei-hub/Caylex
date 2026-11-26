//! A user-defined refiner that breaks equivariance makes the search
//! undercount; the count is then a false order bound for the BSGS. Such a
//! result must be an error in every build, never a silently wrong group.
use caylex::{
    Error, Partition, Permutation, PermutationGroup, RefinementContext, Refiner, SearchConfig,
    SearchProblem, Side,
};

/// Solution group `Sym(3)` (every leaf is accepted), but refinement kills
/// the right-hand node whose discrete partition is `0 | 2 | 1`, the image of
/// the reference leaf under the permitted map `(1 2)`.
struct KillsOneLeaf;
impl Refiner for KillsOneLeaf {
    fn degree(&self) -> usize {
        3
    }
    fn refine(&self, p: &mut Partition, side: Side, _: &mut RefinementContext<'_>) -> bool {
        !(side == Side::Right && p.is_discrete() && p.vertices() == [0, 2, 1])
    }
    fn is_satisfied(&self, _: &Permutation) -> bool {
        true
    }
}

#[test]
fn an_undercounting_refiner_is_an_error_not_a_wrong_group() {
    let result = SearchProblem::new(3)
        .with_refiner(&KillsOneLeaf)
        .unwrap()
        .subgroup(SearchConfig::default());
    match result {
        Err(Error::Verification(_)) => {}
        Err(e) => panic!("unexpected error {e}"),
        Ok(found) => {
            // Acceptable only if it really is the group its generators make.
            let generated = PermutationGroup::new(3, found.group.generators().cloned().collect())
                .unwrap()
                .order();
            panic!(
                "certified order {} for a group of order {generated}",
                found.group.order()
            );
        }
    }
}
