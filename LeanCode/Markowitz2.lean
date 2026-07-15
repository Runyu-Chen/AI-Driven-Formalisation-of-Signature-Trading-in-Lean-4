import Mathlib

/-!
# Markowitz optimality (positive-definite, unique maximiser)

Toolchain demo (the paper's `N = 0` degenerate case), following the "纯数学" prompt:

* `Σ` is **positive definite** (`Matrix.PosDef`), not merely semidefinite;
* the maximiser is given by the **explicit closed form** `w* = (1/λ) Σ⁻¹ μ`
  (using the actual matrix inverse), not as an abstract first-order-condition
  hypothesis;
* we prove **strict / unique** optimality: `J w < J w*` for every `w ≠ w*`.

Route: completing the square (not gradients/Hessians), as recommended.
-/

namespace LeanCode

open Matrix

variable {n : ℕ}

/-- Covariance quadratic form `covForm S x y = xᵀ S y`. -/
def covForm (S : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) : ℝ := x ⬝ᵥ S.mulVec y

/-- `covForm` is symmetric when `S` is symmetric. -/
lemma covForm_symm {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) (x y : Fin n → ℝ) :
    covForm S x y = covForm S y x := by
  unfold covForm
  rw [dotProduct_mulVec, ← mulVec_transpose, hS.eq, dotProduct_comm]

/-- `covForm` is subtractive in its left argument. -/
lemma covForm_sub_left (S : Matrix (Fin n) (Fin n) ℝ) (x y z : Fin n → ℝ) :
    covForm S (x - y) z = covForm S x z - covForm S y z := by
  simp only [covForm, sub_dotProduct]

/-- `covForm` is subtractive in its right argument. -/
lemma covForm_sub_right (S : Matrix (Fin n) (Fin n) ℝ) (x y z : Fin n → ℝ) :
    covForm S x (y - z) = covForm S x y - covForm S x z := by
  simp only [covForm, mulVec_sub, dotProduct_sub]

/-- Mean–variance objective `J w = ⟨μ, w⟩ - (λ/2)·wᵀ S w`. -/
noncomputable def J (S : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ) (lam : ℝ)
    (w : Fin n → ℝ) : ℝ :=
  μ ⬝ᵥ w - (lam / 2) * covForm S w w

/-- **Markowitz unique optimality.**
For `Σ` positive definite and `λ > 0`, the mean–variance objective `J` has the
unique global maximiser `w* = (1/λ) Σ⁻¹ μ`: every other `w` scores strictly less. -/
theorem markowitz_unique_maximizer
    (S : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ) (lam : ℝ)
    (hpd : S.PosDef) (hlam : 0 < lam) :
    ∀ w, w ≠ (1 / lam) • S⁻¹.mulVec μ →
      J S μ lam w < J S μ lam ((1 / lam) • S⁻¹.mulVec μ) := by
  set wstar := (1 / lam) • S⁻¹.mulVec μ with hwstar
  -- S is symmetric (real Hermitian, and over ℝ the star is trivial).
  have hsymm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hpd.isHermitian
  -- S is invertible (positive definite ⇒ det > 0).
  have hunit : IsUnit S.det := isUnit_iff_ne_zero.mpr (ne_of_gt hpd.det_pos)
  -- First-order condition holds at the closed form: μ = λ · S w*.
  have hFOC : μ = lam • S.mulVec wstar := by
    have hinv : S.mulVec wstar = (1 / lam) • μ := by
      rw [hwstar, mulVec_smul, mulVec_mulVec, mul_nonsing_inv S hunit, one_mulVec]
    rw [hinv, smul_smul, mul_one_div, div_self (ne_of_gt hlam), one_smul]
  -- Strict positivity of the quadratic form on nonzero vectors.
  have hquad : ∀ z : Fin n → ℝ, z ≠ 0 → 0 < covForm S z z := by
    intro z hz
    simpa [covForm] using hpd.dotProduct_mulVec_pos hz
  -- Linear term rewritten via the first-order condition.
  have hlin : ∀ y, μ ⬝ᵥ y = lam * covForm S y wstar := by
    intro y
    rw [hFOC]
    simp only [covForm, smul_dotProduct, smul_eq_mul]
    rw [dotProduct_comm]
  intro w hw
  -- Completing the square.
  have hexp : covForm S (w - wstar) (w - wstar)
      = covForm S w w - 2 * covForm S w wstar + covForm S wstar wstar := by
    rw [covForm_sub_left, covForm_sub_right, covForm_sub_right,
        covForm_symm hsymm wstar w]
    ring
  have key : J S μ lam wstar - J S μ lam w
      = (lam / 2) * covForm S (w - wstar) (w - wstar) := by
    simp only [J, hlin]
    rw [hexp]; ring
  have hpos : 0 < (lam / 2) * covForm S (w - wstar) (w - wstar) :=
    mul_pos (by linarith) (hquad _ (sub_ne_zero.mpr hw))
  linarith [key, hpos]

end LeanCode
