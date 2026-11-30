import Mathlib

/-!
# If uₙ ⇀ u in L²(0,T;L²) then there is a subsequence such that uₙ(t) ⇀ u(t) almost everywhere?

Source: https://mathoverflow.net/questions/413695 (demlevi33, CC BY-SA 4.0).
Credit: @jeremyfo

The source: if `uₙ ⇀ u` in `L²(0,T;L²(Ω))`, can we find a subsequence such that
`u_{n_k}(t) ⇀ u(t)` almost everywhere on `[0,T]`? Here `Ω` is a bounded open subset of `ℝⁿ`
and `⇀` means weak convergence.

`main` states the positive answer. A counterexample is a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* Functions are real valued, `T > 0`, and `L²(0,T;L²(Ω))` is the Bochner space of square
  integrable functions on `(0,T)` with values in the Hilbert space `L²(Ω)`.
* Weak convergence in a Hilbert space is convergence of the inner products against every
  fixed element.
* `u(t)` is the value at `t` of a representative of the class `u`; the conclusion, holding
  for almost every `t`, does not depend on the representatives.

Status, from the source and its comments (not part of the statement): the answer is no. Bill
Johnson's comment gives the sequence `t ↦ sin(nt)`, which converges weakly but has no
subsequence with the stated property; the author records this in an edit.

Not stated here: the follow-up asked in the edit (a sufficient condition for a positive
answer).
-/

namespace OMA.S_mo_413695

open MeasureTheory Filter Topology

theorem main :
    ∀ (T : ℝ) (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))),
      0 < T → IsOpen Ω → Bornology.IsBounded Ω →
      ∀ (u : ℕ → Lp (Lp ℝ 2 (volume.restrict Ω)) 2 (volume.restrict (Set.Ioo (0 : ℝ) T)))
        (v : Lp (Lp ℝ 2 (volume.restrict Ω)) 2 (volume.restrict (Set.Ioo (0 : ℝ) T))),
        (∀ w : Lp (Lp ℝ 2 (volume.restrict Ω)) 2 (volume.restrict (Set.Ioo (0 : ℝ) T)),
          Tendsto (fun k => inner ℝ (u k) w) atTop (𝓝 (inner ℝ v w))) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) T)),
            ∀ g : Lp ℝ 2 (volume.restrict Ω),
              Tendsto (fun j => inner ℝ (u (φ j) t) g) atTop (𝓝 (inner ℝ (v t) g)) := by
  sorry

end OMA.S_mo_413695
