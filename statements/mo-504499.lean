import Mathlib

/-!
# On a conjecture of A. Shalev

Source: https://mathoverflow.net/questions/504499 (stupid boy, CC BY-SA 4.0).
Credit: @jeremyfo

The source: "Let `p` be a prime number, `G` a pro-`p` group, and `m` a positive integer. We say
that `H(G, m)` holds if there is a function of `m` that is an upper bound for the derived
length of every finite quotient of `G` that admits a fixed-point-free automorphism of order
`m`. It is conjectured that `H(G, m)` holds for all pro-`p` groups `G` and all `m` [Shalev,
Finite p-groups, 1995]. [...] My question is the following: If `n ≥ 2`, `p ≥ 3` and
`G = ker(SL_n(𝔽_p[[T]]) → SL_n(𝔽_p))`, then is it known that `H(G, m)` holds for any `m`, where
`𝔽_p[[T]]` denotes the ring of formal power series over the finite field `𝔽_p`?"

`main` states that `H(G, m)` holds for this group `G`, for all `n ≥ 2`, all primes `p ≥ 3` and
all `m ≥ 1`.

Reading choices, where the source leaves something implicit:
* The map `SL_n(𝔽_p[[T]]) → SL_n(𝔽_p)` is reduction modulo `T` (the constant coefficient).
* The finite quotients of the profinite group `G` are its quotients by open normal subgroups.
  The subgroups `G_k = G ∩ ker(SL_n(𝔽_p[[T]]) → SL_n(𝔽_p[[T]]/(T^k)))` have finite index and form
  a base of neighbourhoods of the identity, so the open normal subgroups of `G` are the normal
  subgroups that contain some `G_k`. This avoids putting a topology on `G`.
* For a fixed `G`, "a function of `m` that is an upper bound" means: for each `m` there is a
  bound `d` on the derived length. The derived length of `Q` is at most `d` when the `d`-th
  term of the derived series of `Q` is trivial.
* An automorphism `φ` of `Q` is fixed-point-free when `φ x = x` only for `x = 1`, as confirmed
  by the author in a comment.

Status (not part of the statement): no answer was posted. The source says that `H(G, m)` is
known for every `G` when `m` is prime or `m = 4`, and for every `m` when the rank of the
finite quotients of `G` is bounded (Shalev, "On almost fixed point free automorphisms",
J. Algebra 157 (1993)), for example for `ker(GL_n(ℤ_p) → GL_n(𝔽_p))`.
-/

namespace OMA.S_mo_504499

open Matrix

/-- `G = ker(SL_n(𝔽_p[[T]]) → SL_n(𝔽_p))`, the kernel of reduction modulo `T`. -/
noncomputable def G (n p : ℕ) : Subgroup (SpecialLinearGroup (Fin n) (PowerSeries (ZMod p))) :=
  (SpecialLinearGroup.map (PowerSeries.constantCoeff (R := ZMod p))).ker

/-- The principal congruence subgroup `ker(SL_n(𝔽_p[[T]]) → SL_n(𝔽_p[[T]]/(T^k)))`. -/
noncomputable def congruenceSubgroup (n p k : ℕ) :
    Subgroup (SpecialLinearGroup (Fin n) (PowerSeries (ZMod p))) :=
  (SpecialLinearGroup.map
    (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries (ZMod p)) ^ k}))).ker

theorem main :
    ∀ n p m : ℕ, 2 ≤ n → p.Prime → 3 ≤ p → 0 < m →
      ∃ d : ℕ, ∀ (k : ℕ) (N : Subgroup ↥(G n p)) [N.Normal],
        (congruenceSubgroup n p k).subgroupOf (G n p) ≤ N →
        (∃ φ : MulAut (↥(G n p) ⧸ N), orderOf φ = m ∧ ∀ x, φ x = x → x = 1) →
        derivedSeries (↥(G n p) ⧸ N) d = ⊥ := by
  sorry

end OMA.S_mo_504499
