import Mathlib

/-!
# Antisymmetric functions of the roots of unity: an elementary conjecture

Source: https://mathoverflow.net/questions/55007 (Sylvain Ribault, CC BY-SA 4.0).
Credit: @jeremyfo

The source: "Let `z_1, z_2, …, z_N` be `N` variables obeying the condition `z_i^M = 1` for some
positive integer `M > N`. Let `F_N` be the space of antisymmetric polynomials of these
variables. Given a set `E = (e_1, e_2, …, e_N) ⊂ (0, 1, …, M-1)` of size `N`, we define
`f_E = det z_i^{e_j} ∈ F_N`. Using this basis `{f_E}` of `F_N` we define a map
`φ : F_N → F_{M-N}`, `φ(f_E) = s_E f_{E^c}`, where `E^c` is the complement of `E` in
`(0, 1, …, M-1)`, and `s_E` is some nonzero `z_i`-independent factor.

Is the following conjecture true, and does it have a simple proof?

Conjecture: There exist factors `s_E` such that `φ` is a morphism of three-algebras, namely
`∀ f, g, h ∈ F_N, φ(fgh) = φ(f) φ(g) φ(h)`."

`main` states the conjecture, for all integers `0 < N < M`.

Reading choices, where the source leaves something implicit:
* Polynomials in variables subject to `z_i^M = 1` are the complex-valued functions on `N`-tuples
  of `M`-th roots of unity. The tuple `(z_1, …, z_N)` with `z_i = exp(2πi x_i / M)` is
  represented by `x : Fin N → ZMod M`, so that `z_i^e = exp(2πi x_i e / M)`, and the product of
  functions is the pointwise product. A function is antisymmetric when permuting its arguments
  by `σ` multiplies it by the sign of `σ`.
* In `f_E` the elements of `E` are listed in increasing order; another order only changes the
  sign of `f_E`, which is absorbed in the factor `s_E`.
* The factors `s_E` are nonzero complex numbers.
* `φ` is given as a linear map on all functions of `N` variables; only its values on the
  antisymmetric functions, which are spanned by the `f_E`, enter the statement.

Status (not part of the statement): no answer was posted. The author tested the conjecture
for `(M, N) = (4,2), (5,2), (6,2), (6,3), (7,2), (7,3), (8,3), (8,4), (9,4)`.
-/

namespace OMA.S_mo_55007

open Complex

/-- The function is antisymmetric: permuting the variables by `σ` multiplies it by the sign
of `σ`. -/
def IsAntisymm {M k : ℕ} (f : (Fin k → ZMod M) → ℂ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin k)) (x : Fin k → ZMod M),
    f (x ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * f x

/-- `f_E = det (z_i ^ e_j)`, where `e_1 < … < e_k` are the elements of `E` and
`z_i = exp(2πi x_i / M)`. -/
noncomputable def f (M k : ℕ) (E : Finset (Fin M)) (h : E.card = k) : (Fin k → ZMod M) → ℂ :=
  fun x => Matrix.det (Matrix.of fun i j : Fin k =>
    exp (2 * Real.pi * I * (((x i).val : ℂ) * ((E.orderEmbOfFin h j : Fin M) : ℕ)) / M))

theorem main :
    ∀ M N : ℕ, 0 < N → N < M →
      ∃ (s : Finset (Fin M) → ℂ)
        (φ : ((Fin N → ZMod M) → ℂ) →ₗ[ℂ] ((Fin (M - N) → ZMod M) → ℂ)),
        (∀ E : Finset (Fin M), E.card = N → s E ≠ 0) ∧
        (∀ (E : Finset (Fin M)) (h : E.card = N),
          φ (f M N E h) =
            s E • f M (M - N) Eᶜ (by rw [Finset.card_compl, Fintype.card_fin, h])) ∧
        ∀ f₁ f₂ f₃ : (Fin N → ZMod M) → ℂ, IsAntisymm f₁ → IsAntisymm f₂ → IsAntisymm f₃ →
          φ (f₁ * f₂ * f₃) = φ f₁ * φ f₂ * φ f₃ := by
  sorry

end OMA.S_mo_55007
