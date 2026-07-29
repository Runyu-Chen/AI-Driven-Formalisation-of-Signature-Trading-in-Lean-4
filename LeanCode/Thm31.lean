import LeanCode.SigMoments

namespace LeanCode

open Matrix MeasureTheory ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Quadratic/bilinear form `qf S x y = xᵀ S y` (generic index; the `Fin n`-only
`covForm` of Markowitz2.lean is superseded here). -/
noncomputable def qf (S : Matrix ι ι ℝ) (x y : ι → ℝ) : ℝ := x ⬝ᵥ S.mulVec y

theorem qf_symm (S : Matrix ι ι ℝ) (hS : S.IsSymm) (x y : ι → ℝ) :
    qf S x y = qf S y x := by
  unfold qf
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS.eq, dotProduct_comm]

theorem qf_add_right (S : Matrix ι ι ℝ) (x y z : ι → ℝ) :
    qf S x (y + z) = qf S x y + qf S x z := by
  simp [qf, Matrix.mulVec_add]

theorem qf_add_left (S : Matrix ι ι ℝ) (x y z : ι → ℝ) :
    qf S (x + y) z = qf S x z + qf S y z := by
  simp [qf]

theorem qf_smul_right (S : Matrix ι ι ℝ) (a : ℝ) (x y : ι → ℝ) :
    qf S x (a • y) = a * qf S x y := by
  simp [qf, Matrix.mulVec_smul]

theorem qf_smul_left (S : Matrix ι ι ℝ) (a : ℝ) (x y : ι → ℝ) :
    qf S (a • x) y = a * qf S x y := by
  simp [qf]

theorem qf_nonneg (S : Matrix ι ι ℝ) (hS : S.PosSemidef) (x : ι → ℝ) :
    0 ≤ qf S x x := by
  simpa [qf, star_trivial] using hS.dotProduct_mulVec_nonneg x

private theorem qf_sub_smul_expansion (S : Matrix ι ι ℝ) (hS : S.IsSymm)
    (u x : ι → ℝ) (t : ℝ) :
    qf S (x - t • u) (x - t • u) =
      qf S x x - 2 * t * qf S u x + t ^ 2 * qf S u u := by
  rw [show x - t • u = x + (-t) • u by
    simp [sub_eq_add_neg]]
  simp only [qf_add_left, qf_add_right, qf_smul_left, qf_smul_right]
  rw [qf_symm S hS x u]
  ring

/-- Cauchy–Schwarz for a PSD form (discriminant route). -/
theorem qf_cauchy_schwarz (S : Matrix ι ι ℝ) (hS : S.PosSemidef) (hsym : S.IsSymm)
    (u x : ι → ℝ) : (qf S u x) ^ 2 ≤ qf S u u * qf S x x := by
  let A := qf S u u
  let B := qf S u x
  let C := qf S x x
  have hA : 0 ≤ A := by
    exact qf_nonneg S hS u
  have hquad (t : ℝ) : 0 ≤ C - 2 * t * B + t ^ 2 * A := by
    rw [← qf_sub_smul_expansion S hsym u x t]
    exact qf_nonneg S hS (x - t • u)
  rcases hA.eq_or_lt with hAzero | hApos
  · have hBzero : B = 0 := by
      by_contra hB
      have hden : 2 * B ≠ 0 := mul_ne_zero (by norm_num) hB
      let t := (C + 1) / (2 * B)
      have ht : 2 * t * B = C + 1 := by
        dsimp [t]
        field_simp
      have := hquad t
      rw [hAzero] at this
      nlinarith
    change B ^ 2 ≤ A * C
    rw [← hAzero, hBzero]
    norm_num
  · let t := B / A
    have htA : t * A = B := by
      dsimp [t]
      field_simp
    have htA2 : t ^ 2 * A = t * B := by
      calc
        t ^ 2 * A = t * (t * A) := by ring
        _ = t * B := by rw [htA]
    have htBA : (t * B) * A = B ^ 2 := by
      calc
        (t * B) * A = B * (t * A) := by ring
        _ = B * B := by rw [htA]
        _ = B ^ 2 := by ring
    have ht := hquad t
    have hct : 0 ≤ C - t * B := by
      nlinarith [htA2]
    have hscaled := mul_nonneg hA hct
    change B ^ 2 ≤ A * C
    nlinarith

theorem qf_eq_zero_mulVec (S : Matrix ι ι ℝ) (hS : S.PosSemidef) (hsym : S.IsSymm)
    {x : ι → ℝ} (hx : qf S x x = 0) : S.mulVec x = 0 := by
  have hcs := qf_cauchy_schwarz S hS hsym (S.mulVec x) x
  rw [hx, mul_zero] at hcs
  have hcross : qf S (S.mulVec x) x = 0 := by
    nlinarith [sq_nonneg (qf S (S.mulVec x) x)]
  exact dotProduct_self_eq_zero.mp (by simpa [qf] using hcross)

/-- PSD + nonzero determinant ⇒ positive definite (not in Mathlib; small standard proof). -/
theorem posDef_of_posSemidef_det_ne_zero (S : Matrix ι ι ℝ) (hS : S.PosSemidef)
    (hsym : S.IsSymm) (hdet : S.det ≠ 0) : S.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · exact Matrix.isHermitian_iff_isSymm.mpr hsym
  · intro x hx
    have hnonneg : 0 ≤ qf S x x := qf_nonneg S hS x
    rcases hnonneg.eq_or_lt with hzero | hpos
    · have hmul : S.mulVec x = 0 := qf_eq_zero_mulVec S hS hsym hzero.symm
      have hmul' := congrArg (S⁻¹.mulVec ·) hmul
      have hxzero : x = 0 := by
        simpa [Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hdet),
          Matrix.one_mulVec, Matrix.mulVec_zero] using hmul'
      exact (hx hxzero).elim
    · simpa [qf, star_trivial] using hpos

/-- **Constrained mean–variance optimum, abstract form** (the mathematical core of
Thm 3.1).  Proof via Cauchy–Schwarz in the Σ-inner product — fully rigorous route to the
same closed form as the paper's Lagrangian/KKT derivation. -/
theorem constrained_mean_variance (S : Matrix ι ι ℝ) (μ : ι → ℝ) (Δ : ℝ)
    (hS : S.PosSemidef) (hsym : S.IsSymm) (hdet : S.det ≠ 0) (hμ : μ ≠ 0) (hΔ : 0 < Δ) :
    qf S ((Real.sqrt Δ / Real.sqrt (μ ⬝ᵥ S⁻¹.mulVec μ)) • S⁻¹.mulVec μ)
        ((Real.sqrt Δ / Real.sqrt (μ ⬝ᵥ S⁻¹.mulVec μ)) • S⁻¹.mulVec μ) = Δ ∧
    (∀ x, qf S x x ≤ Δ →
      μ ⬝ᵥ x ≤ μ ⬝ᵥ ((Real.sqrt Δ / Real.sqrt (μ ⬝ᵥ S⁻¹.mulVec μ)) •
        S⁻¹.mulVec μ)) ∧
    (∀ x, qf S x x ≤ Δ →
      μ ⬝ᵥ x = μ ⬝ᵥ ((Real.sqrt Δ / Real.sqrt (μ ⬝ᵥ S⁻¹.mulVec μ)) •
        S⁻¹.mulVec μ) →
      x = (Real.sqrt Δ / Real.sqrt (μ ⬝ᵥ S⁻¹.mulVec μ)) • S⁻¹.mulVec μ) := by
  let u := S⁻¹.mulVec μ
  let Q := μ ⬝ᵥ u
  let c := Real.sqrt Δ / Real.sqrt Q
  change qf S (c • u) (c • u) = Δ ∧
    (∀ x, qf S x x ≤ Δ → μ ⬝ᵥ x ≤ μ ⬝ᵥ (c • u)) ∧
    (∀ x, qf S x x ≤ Δ → μ ⬝ᵥ x = μ ⬝ᵥ (c • u) → x = c • u)
  have hSu : S.mulVec u = μ := by
    dsimp [u]
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  have hu : u ≠ 0 := by
    intro hu
    apply hμ
    rw [← hSu, hu, Matrix.mulVec_zero]
  have hposDef : S.PosDef := posDef_of_posSemidef_det_ne_zero S hS hsym hdet
  have hupos : 0 < qf S u u := by
    simpa [qf, star_trivial] using hposDef.dotProduct_mulVec_pos hu
  have hQ : Q = qf S u u := by
    dsimp [Q]
    rw [qf, hSu, dotProduct_comm]
  have hQpos : 0 < Q := hQ.symm ▸ hupos
  have hsqrtQ : Real.sqrt Q ≠ 0 := (Real.sqrt_pos.2 hQpos).ne'
  have hcpos : 0 < c := by
    exact div_pos (Real.sqrt_pos.2 hΔ) (Real.sqrt_pos.2 hQpos)
  have hcquad : c ^ 2 * Q = Δ := by
    dsimp [c]
    rw [div_pow, Real.sq_sqrt hΔ.le, Real.sq_sqrt hQpos.le]
    field_simp
  have hstar : qf S (c • u) (c • u) = Δ := by
    rw [qf_smul_left, qf_smul_right, ← hQ]
    calc
      c * (c * Q) = c ^ 2 * Q := by ring
      _ = Δ := hcquad
  have hobjstar : μ ⬝ᵥ (c • u) = c * Q := by
    simp [Q]
  have hobjective (x : ι → ℝ) : μ ⬝ᵥ x = qf S u x := by
    rw [qf_symm S hsym u x, qf, hSu, dotProduct_comm]
  have hstarpos : 0 < c * Q := mul_pos hcpos hQpos
  refine ⟨hstar, ?_, ?_⟩
  · intro x hx
    have hcs := qf_cauchy_schwarz S hS hsym u x
    have hsq : (qf S u x) ^ 2 ≤ Q * Δ := by
      rw [← hQ] at hcs
      nlinarith [qf_nonneg S hS x]
    have hstarsq : (c * Q) ^ 2 = Q * Δ := by
      calc
        (c * Q) ^ 2 = Q * (c ^ 2 * Q) := by ring
        _ = Q * Δ := by rw [hcquad]
    rw [hobjective, hobjstar]
    by_cases hux : qf S u x ≤ 0
    · linarith
    · have huxpos : 0 < qf S u x := lt_of_not_ge hux
      nlinarith
  · intro x hx heq
    have hcross : qf S u x = c * Q := by
      rw [← hobjective, ← hobjstar]
      exact heq
    have hdiffnonneg : 0 ≤ qf S (x - c • u) (x - c • u) :=
      qf_nonneg S hS (x - c • u)
    have hdiffzero : qf S (x - c • u) (x - c • u) = 0 := by
      apply le_antisymm
      · rw [qf_sub_smul_expansion S hsym u x c, hcross, ← hQ]
        nlinarith
      · exact hdiffnonneg
    have hmul : S.mulVec (x - c • u) = 0 :=
      qf_eq_zero_mulVec S hS hsym hdiffzero
    have hmul' := congrArg (S⁻¹.mulVec ·) hmul
    have hdiff : x - c • u = 0 := by
      simpa [Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mulVec, Matrix.mulVec_zero] using hmul'
    exact sub_eq_zero.mp hdiff

/-- The paper's λ (double-sum form) equals `√(μᵀΣ⁻¹μ)/(2√Δ)`, and
`x* = Σ⁻¹μ/(2λ)`. -/
theorem lambda_forms (S : Matrix ι ι ℝ) (μ : ι → ℝ) (Δ : ℝ)
    (hdet : S.det ≠ 0) (hq : 0 < μ ⬝ᵥ S⁻¹.mulVec μ)
    (hΔ : 0 < Δ) :
    (1 / (2 * Real.sqrt Δ)) *
        Real.sqrt (qf S (S⁻¹.mulVec μ) (S⁻¹.mulVec μ))
        = Real.sqrt (μ ⬝ᵥ S⁻¹.mulVec μ) / (2 * Real.sqrt Δ) ∧
    (Real.sqrt Δ / Real.sqrt (μ ⬝ᵥ S⁻¹.mulVec μ)) • S⁻¹.mulVec μ
        = (2 * ((1 / (2 * Real.sqrt Δ)) *
            Real.sqrt (qf S (S⁻¹.mulVec μ) (S⁻¹.mulVec μ))))⁻¹ •
              S⁻¹.mulVec μ := by
  let u := S⁻¹.mulVec μ
  let Q := μ ⬝ᵥ u
  have hSu : S.mulVec u = μ := by
    dsimp [u]
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  have hqform : qf S u u = Q := by
    dsimp [Q]
    rw [qf, hSu, dotProduct_comm]
  have hsqrtQ : Real.sqrt Q ≠ 0 := Real.sqrt_ne_zero'.mpr hq
  have hsqrtΔ : Real.sqrt Δ ≠ 0 := Real.sqrt_ne_zero'.mpr hΔ
  change
    (1 / (2 * Real.sqrt Δ)) * Real.sqrt (qf S u u) =
        Real.sqrt Q / (2 * Real.sqrt Δ) ∧
      (Real.sqrt Δ / Real.sqrt Q) • u =
        (2 * ((1 / (2 * Real.sqrt Δ)) * Real.sqrt (qf S u u)))⁻¹ • u
  rw [hqform]
  constructor
  · ring
  · apply congrArg (fun a : ℝ => a • u)
    field_simp

/-- **Thm 3.1 (Optimal Signature Trading Strategy, discrete route)**: under the paper's
invertibility assumption on `Σ^sig` (positive semidefiniteness is the THEOREM
`sigCov_posSemidef`), the closed-form coefficient vector
`x* = (√Δ/√(μᵀΣ⁻¹μ)) • Σ⁻¹μ` (= `Σ⁻¹μ/(2λ)`, `lambda_forms`) assembles into the
signature trading strategy that attains the variance budget exactly and maximises the
expected PnL over all budget-feasible truncated strategies; the coefficient readout is
the paper's (3.5): `⟨ℓ*_m, e_w⟩ = (Σ⁻¹μ)_{(m,w)}/(2λ)`.
Paper's proof: Lagrangian first-order conditions + KKT; here: Cauchy–Schwarz in the
Σ-inner product (`constrained_mean_variance`), same optimum, fully rigorous.
Beyond-paper hypotheses (dual review 2026-07-30): `hΔ : 0 < Δ`, `hμ : μ^sig ≠ 0`, and the
moment condition `hint` are NON-DEGENERACY PATCHES the paper leaves implicit — for `μ = 0`
the paper's closed form is 0/0 (its KKT step assumes λ ≠ 0), and a Dirac law gives
`Σ^sig = 0`, excluded by `hdet`.  Uniqueness of the optimum (fourth conjunct) is a bonus
beyond the paper's claim.  The general coordinate map `A` is a beyond-paper generalisation;
the paper's exact instance is `optimal_sig_strategy_marketFactor` below. -/
theorem optimal_sig_strategy {d q M N : ℕ} (P : Measure (DiscretePath q (N + 1)))
    [IsProbabilityMeasure P]
    (hint : ∀ w, Integrable (fun Z => sigFull (hoffLeadLag Z) w) P)
    (A : Fin d → Fin q) (Δ : ℝ) (hΔ : 0 < Δ)
    (hdet : (sigCov P A (M := M)).det ≠ 0) (hμ : sigMean P A (M := M) ≠ 0) :
    let Ssig := sigCov P A (M := M)
    let mus := sigMean P A (M := M)
    let xstar :=
      (Real.sqrt Δ / Real.sqrt (mus ⬝ᵥ Ssig⁻¹.mulVec mus)) • Ssig⁻¹.mulVec mus
    variance (fun Z => sigPnL (assemble xstar) A Z) P = Δ ∧
    (∀ x : Fin d × TWord q M → ℝ,
      variance (fun Z => sigPnL (assemble x) A Z) P ≤ Δ →
      ∫ Z, sigPnL (assemble x) A Z ∂P ≤ ∫ Z, sigPnL (assemble xstar) A Z ∂P) ∧
    (∀ m w, assemble xstar m (w : TWord q M).val
      = (Ssig⁻¹.mulVec mus) (m, w)
        / (2 * (Real.sqrt (mus ⬝ᵥ Ssig⁻¹.mulVec mus) / (2 * Real.sqrt Δ)))) ∧
    (∀ x : Fin d × TWord q M → ℝ,
      variance (fun Z => sigPnL (assemble x) A Z) P ≤ Δ →
      ∫ Z, sigPnL (assemble x) A Z ∂P = ∫ Z, sigPnL (assemble xstar) A Z ∂P →
      x = xstar) := by
  let Ssig := sigCov P A (M := M)
  let mus := sigMean P A (M := M)
  let xstar :=
    (Real.sqrt Δ / Real.sqrt (mus ⬝ᵥ Ssig⁻¹.mulVec mus)) • Ssig⁻¹.mulVec mus
  change variance (fun Z => sigPnL (assemble xstar) A Z) P = Δ ∧
    (∀ x : Fin d × TWord q M → ℝ,
      variance (fun Z => sigPnL (assemble x) A Z) P ≤ Δ →
      ∫ Z, sigPnL (assemble x) A Z ∂P ≤ ∫ Z, sigPnL (assemble xstar) A Z ∂P) ∧
    (∀ m w, assemble xstar m w.val =
      (Ssig⁻¹.mulVec mus) (m, w) /
        (2 * (Real.sqrt (mus ⬝ᵥ Ssig⁻¹.mulVec mus) / (2 * Real.sqrt Δ)))) ∧
    (∀ x : Fin d × TWord q M → ℝ,
      variance (fun Z => sigPnL (assemble x) A Z) P ≤ Δ →
      ∫ Z, sigPnL (assemble x) A Z ∂P = ∫ Z, sigPnL (assemble xstar) A Z ∂P →
      x = xstar)
  have hpsd : Ssig.PosSemidef := by
    dsimp [Ssig]
    exact sigCov_posSemidef P hint A
  have hsym : Ssig.IsSymm := by
    dsimp [Ssig]
    exact sigCov_isSymm P hint A
  have hdet' : Ssig.det ≠ 0 := by
    simpa [Ssig] using hdet
  have hμ' : mus ≠ 0 := by
    simpa [mus] using hμ
  have hvar (x : Fin d × TWord q M → ℝ) :
      variance (fun Z => sigPnL (assemble x) A Z) P = qf Ssig x x := by
    dsimp [Ssig]
    simpa [qf] using variance_sigPnL_assemble P hint A x
  have hexp (x : Fin d × TWord q M → ℝ) :
      ∫ Z, sigPnL (assemble x) A Z ∂P = mus ⬝ᵥ x := by
    dsimp [mus]
    exact expected_sigPnL_assemble P hint A x
  have hcore :=
    constrained_mean_variance Ssig mus Δ hpsd hsym hdet' hμ' hΔ
  change qf Ssig xstar xstar = Δ ∧
    (∀ x, qf Ssig x x ≤ Δ → mus ⬝ᵥ x ≤ mus ⬝ᵥ xstar) ∧
    (∀ x, qf Ssig x x ≤ Δ → mus ⬝ᵥ x = mus ⬝ᵥ xstar → x = xstar) at hcore
  have hSu : Ssig.mulVec (Ssig⁻¹.mulVec mus) = mus := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv Ssig (isUnit_iff_ne_zero.mpr hdet'),
      Matrix.one_mulVec]
  have hu : Ssig⁻¹.mulVec mus ≠ 0 := by
    intro hu
    apply hμ'
    rw [← hSu, hu, Matrix.mulVec_zero]
  have hposDef : Ssig.PosDef :=
    posDef_of_posSemidef_det_ne_zero Ssig hpsd hsym hdet'
  have hq : 0 < mus ⬝ᵥ Ssig⁻¹.mulVec mus := by
    have hqu : 0 < qf Ssig (Ssig⁻¹.mulVec mus) (Ssig⁻¹.mulVec mus) := by
      simpa [qf, star_trivial] using hposDef.dotProduct_mulVec_pos hu
    rw [qf, hSu, dotProduct_comm] at hqu
    exact hqu
  have hsqrtq : Real.sqrt (mus ⬝ᵥ Ssig⁻¹.mulVec mus) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr hq
  have hsqrtΔ : Real.sqrt Δ ≠ 0 := Real.sqrt_ne_zero'.mpr hΔ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hvar]
    exact hcore.1
  · intro x hx
    rw [hvar] at hx
    rw [hexp, hexp]
    exact hcore.2.1 x hx
  · intro m w
    rw [assemble_apply]
    dsimp [xstar]
    field_simp [hsqrtq, hsqrtΔ]
  · intro x hx heq
    rw [hvar] at hx
    rw [hexp, hexp] at heq
    exact hcore.2.2 x hx heq

/-- Dimension check for `d = 2`, `q = 2`, `M = 1`: there are
`2 · (1 + 2) = 6` truncated signature coefficients. -/
example : Fintype.card (Fin 2 × TWord 2 1) = 6 := by
  let e : TWord 2 1 ≃ Option (Fin 2) :=
    { toFun := fun w => (FreeMonoid.toList w.val).head?
      invFun := fun o =>
        ⟨FreeMonoid.ofList o.toList, by
          cases o <;> simp⟩
      left_inv := by
        intro w
        apply Subtype.ext
        have hword :
            ((FreeMonoid.toList w.val).head?).toList = FreeMonoid.toList w.val := by
          cases hlist : FreeMonoid.toList w.val with
          | nil => simp [hlist]
          | cons a l =>
              have hlen := w.property
              rw [hlist] at hlen
              have hl : l = [] := by
                cases l with
                | nil => rfl
                | cons b l => simp at hlen
              subst l
              simp [hlist]
        calc
          FreeMonoid.ofList ((FreeMonoid.toList w.val).head?).toList =
              FreeMonoid.ofList (FreeMonoid.toList w.val) :=
            congrArg (fun l => FreeMonoid.ofList l) hword
          _ = w.val := FreeMonoid.ofList_toList w.val
      right_inv := by
        intro o
        cases o <;> simp }
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_congr e]
  norm_num

/-- **Thm 3.1 in the paper's exact Def 2.6 packaging**: market path
`Ẑ = marketFactorAt τ X F`-distributed (pushforward law), assets at `assetCoord e`. -/
theorem optimal_sig_strategy_marketFactor {d e M N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : Ω → Fin (N + 1 + 1) → ℝ)
    (X : Ω → DiscretePath d (N + 1)) (F : Ω → DiscretePath e (N + 1))
    (hmarket : AEMeasurable (fun ω => marketFactorAt (τ ω) (X ω) (F ω)) P)
    (hint : ∀ w, Integrable
      (fun Z : DiscretePath (d + e + 1) (N + 1) => sigFull (hoffLeadLag Z) w)
      (P.map fun ω => marketFactorAt (τ ω) (X ω) (F ω)))
    (Δ : ℝ) (hΔ : 0 < Δ)
    (hdet : (sigCov (P.map fun ω => marketFactorAt (τ ω) (X ω) (F ω))
        (assetCoord e) (M := M)).det ≠ 0)
    (hμ : sigMean (P.map fun ω => marketFactorAt (τ ω) (X ω) (F ω))
        (assetCoord e) (M := M) ≠ 0) :
    let Ssig := sigCov
      (P.map fun ω => marketFactorAt (τ ω) (X ω) (F ω))
      (assetCoord e) (M := M)
    let mus := sigMean
      (P.map fun ω => marketFactorAt (τ ω) (X ω) (F ω))
      (assetCoord e) (M := M)
    let xstar :=
      (Real.sqrt Δ / Real.sqrt (mus ⬝ᵥ Ssig⁻¹.mulVec mus)) • Ssig⁻¹.mulVec mus
    variance (fun Z => sigPnL (assemble xstar) (assetCoord e) Z)
      (P.map fun ω => marketFactorAt (τ ω) (X ω) (F ω)) = Δ ∧
    (∀ x : Fin d × TWord (d + e + 1) M → ℝ,
      variance (fun Z => sigPnL (assemble x) (assetCoord e) Z)
        (P.map fun ω => marketFactorAt (τ ω) (X ω) (F ω)) ≤ Δ →
      ∫ Z, sigPnL (assemble x) (assetCoord e) Z
          ∂(P.map fun ω => marketFactorAt (τ ω) (X ω) (F ω)) ≤
        ∫ Z, sigPnL (assemble xstar) (assetCoord e) Z
          ∂(P.map fun ω => marketFactorAt (τ ω) (X ω) (F ω))) ∧
    (∀ m w, assemble xstar m (w : TWord (d + e + 1) M).val
      = (Ssig⁻¹.mulVec mus) (m, w)
        / (2 * (Real.sqrt (mus ⬝ᵥ Ssig⁻¹.mulVec mus) / (2 * Real.sqrt Δ)))) ∧
    (∀ x : Fin d × TWord (d + e + 1) M → ℝ,
      variance (fun Z => sigPnL (assemble x) (assetCoord e) Z)
        (P.map fun ω => marketFactorAt (τ ω) (X ω) (F ω)) ≤ Δ →
      ∫ Z, sigPnL (assemble x) (assetCoord e) Z
          ∂(P.map fun ω => marketFactorAt (τ ω) (X ω) (F ω)) =
        ∫ Z, sigPnL (assemble xstar) (assetCoord e) Z
          ∂(P.map fun ω => marketFactorAt (τ ω) (X ω) (F ω)) →
      x = xstar) := by
  letI : IsProbabilityMeasure
      (P.map fun ω => marketFactorAt (τ ω) (X ω) (F ω)) :=
    Measure.isProbabilityMeasure_map hmarket
  exact optimal_sig_strategy _ hint (assetCoord e) Δ hΔ hdet hμ

end LeanCode
