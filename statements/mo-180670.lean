import Mathlib

/-!
# Totally disconnected subspaces

Source: https://mathoverflow.net/questions/180670 (spooky, CC BY-SA 3.0).
Credit: @jeremyfo

The source: suppose that `K` is a compact, Hausdorff, non-metrizable space. Does it contain a
closed, non-metrizable, totally disconnected subspace?

`main` states the positive answer. A counterexample is a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* A subspace is a subset with the subspace topology; non-metrizable means that its topology
  is not induced by any metric (Mathlib's `TopologicalSpace.MetrizableSpace`).

Status, from the answers under the source (not part of the statement): one answer builds a
counterexample from the combinatorial axiom "club for clubs", which is consistent with ZFC, so
a positive answer cannot be proved in ZFC alone. Another answer relates the consistency of a
positive answer to Question 374 of Open Problems in Topology II (attributed to Todorcevic),
open at the time.
-/

namespace OMA.S_mo_180670

universe u

theorem main :
    ∀ (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K],
      ¬ TopologicalSpace.MetrizableSpace K →
      ∃ C : Set K, IsClosed C ∧ IsTotallyDisconnected C ∧
        ¬ TopologicalSpace.MetrizableSpace C := by
  sorry

end OMA.S_mo_180670
