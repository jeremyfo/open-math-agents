import Mathlib

/-!
# Can a finitely presented group $G$ be isomorphic to its own square?

Source: https://mathoverflow.net/questions/402884 (Bma, CC BY-SA 4.0).
Credit: @jeremyfo

The source: "Does there exist a nontrivial finitely presented group `G` such that `G ≅ G²`?
I noticed a similar question here, but it seems that the finitely generated groups discussed
there are not finitely presented. Failing an example, is there a proof that no such `G`
exists?"

`main` states the positive answer: there is a nontrivial finitely presented group `G` that is
isomorphic to `G × G`.

Reading choices, where the source leaves something implicit:
* `G²` is the direct product `G × G`.
* "Finitely presented" is Mathlib's `Group.IsFinitelyPresented`: `G` is the quotient of a free
  group on finitely many generators by the normal closure of a finite set.
* A finitely presented group is countable, so quantifying over groups whose carrier is a type
  in the lowest universe loses nothing.

Status (not part of the statement): no answer was posted. One comment says that, to the
commenter's knowledge, this well-known problem is still open; another points to D. Osin,
"A topological zero-one law and elementary equivalence of finitely generated groups", where it
is proved that a finitely presented group with `G ≅ G × G` is necessarily "extremely
non-Hopfian".
-/

namespace OMA.S_mo_402884

theorem main :
    ∃ (G : Type) (_ : Group G),
      Nontrivial G ∧ Group.IsFinitelyPresented G ∧ Nonempty (G ≃* G × G) := by
  sorry

end OMA.S_mo_402884
