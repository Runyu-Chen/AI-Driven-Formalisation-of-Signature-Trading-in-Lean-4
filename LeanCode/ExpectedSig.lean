import LeanCode.Signature
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Path-space measures and expected signatures

This is the finite-dimensional reading of the paper's discrete route.  The path space is the
space of discrete paths, hence a finite-dimensional node-value space; every signature
coefficient is a polynomial in those node values and is therefore measurable.  Expectation is
taken coefficientwise in the word model, exactly matching the paper's orderwise
`𝔼[Xⁿ]`.  Filtrations and adaptedness belong to the stochastic layer, which Phase D
(2026-07-29) ruled an **external citation boundary** ([FHL16] Thm 5.1; no Lean axiom is
introduced) — see `PHASE_D.md` §4 in the thesis docs repo (repo root, one level above this
Lean project).  The earlier `expectedSig` is consequently the special case given by a uniform
empirical measure.
-/

namespace LeanCode

open MeasureTheory
open scoped BigOperators ENNReal

variable {d N : ℕ}

attribute [local instance] Classical.propDecidable

/-- **Def A.10 (discrete route).** Measurable structure on the discrete path space:
pulled back from the (finite-dimensional, Borel) node-value space along `pts`.
A probability measure `P : Measure (DiscretePath d N)` is the discrete counterpart of the
paper's path-space measure; the filtration/adaptedness structure of Def A.10 belongs to
the stochastic layer (deferred to Phase D's recovery axiom by design). -/
instance : MeasurableSpace (DiscretePath d N) :=
  MeasurableSpace.comap DiscretePath.pts inferInstance

/-- **Def A.11 (discrete route, measure-theoretic).** The expected signature of a random
discrete path, coefficientwise: `𝔼_P⟨w, X^{<∞}⟩ = ∫ sigFull X w dP`.  In the word model
this is exactly the paper's orderwise expectation `(1, 𝔼[X¹], 𝔼[X²], …)`. -/
noncomputable def expectedSigM (P : Measure (DiscretePath d N))
    (w : FreeMonoid (Fin d)) : ℝ :=
  ∫ X, sigFull X w ∂P

/-- The node coordinates are measurable projections for the pulled-back measurable structure. -/
theorem measurable_pts_apply (k : Fin (N + 1)) (i : Fin d) :
    Measurable fun X : DiscretePath d N => X.pts k i := by
  have hpts :
      Measurable
        (DiscretePath.pts :
          DiscretePath d N → (Fin (N + 1) → Fin d → ℝ)) :=
    comap_measurable _
  exact (measurable_pi_apply i).comp ((measurable_pi_apply k).comp hpts)

private theorem measurable_incr_apply (k : Fin N) (i : Fin d) :
    Measurable fun X : DiscretePath d N => X.incr k i := by
  exact (measurable_pts_apply k.succ i).sub (measurable_pts_apply k.castSucc i)

private theorem coeff_finsetSum {ι : Type*} (s : Finset ι) (A : ι → TensorAlg d)
    (w : FreeMonoid (Fin d)) :
    (∑ i ∈ s, A i) w = ∑ i ∈ s, A i w :=
  Finsupp.finsetSum_apply s A w

private theorem coeff_smul (c : ℝ) (A : TensorAlg d) (w : FreeMonoid (Fin d)) :
    (c • A) w = c * A w :=
  Finsupp.smul_apply c A w

private theorem letterSum_apply (v : Fin d → ℝ) (w : FreeMonoid (Fin d)) :
    letterSum v w = ∑ i, if FreeMonoid.of i = w then v i else 0 := by
  classical
  rw [letterSum, coeff_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [MonoidAlgebra.single_apply]

private theorem segExp_apply (v : Fin d → ℝ) (M : ℕ) (w : FreeMonoid (Fin d)) :
    segExp v M w =
      ∑ n ∈ Finset.range (M + 1), (n.factorial : ℝ)⁻¹ * (letterSum v ^ n) w := by
  rw [segExp, coeff_finsetSum]
  apply Finset.sum_congr rfl
  intro n _
  rw [coeff_smul]

/-- Deconcatenation formula for a coefficient of a product in the word algebra. -/
private theorem coeff_mul_split (A B : TensorAlg d) (w : FreeMonoid (Fin d)) :
    (A * B) w = ∑ k ∈ Finset.range ((FreeMonoid.toList w).length + 1),
      A (FreeMonoid.ofList ((FreeMonoid.toList w).take k))
        * B (FreeMonoid.ofList ((FreeMonoid.toList w).drop k)) := by
  classical
  let L := FreeMonoid.toList w
  let f : ℕ → FreeMonoid (Fin d) × FreeMonoid (Fin d) := fun k =>
    (FreeMonoid.ofList (L.take k), FreeMonoid.ofList (L.drop k))
  let S := (Finset.range (L.length + 1)).image f
  have hf : ∀ k₁ ∈ Finset.range (L.length + 1), ∀ k₂ ∈ Finset.range (L.length + 1),
      f k₁ = f k₂ → k₁ = k₂ := by
    intro k₁ hk₁ k₂ hk₂ h
    have ht := congrArg (fun p => (FreeMonoid.toList p.1).length) h
    simp only [f, FreeMonoid.toList_ofList, List.length_take] at ht
    simp only [Finset.mem_range] at hk₁ hk₂
    omega
  have hs : ∀ p, p ∈ S ↔ p.1 * p.2 = w := by
    intro p
    constructor
    · intro hp
      rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
      apply FreeMonoid.toList.injective
      simp [f, L, List.take_append_drop]
    · intro hp
      have hlist : FreeMonoid.toList p.1 ++ FreeMonoid.toList p.2 = L := by
        simpa [L, FreeMonoid.toList_mul] using congrArg FreeMonoid.toList hp
      let k := (FreeMonoid.toList p.1).length
      have hk : k ∈ Finset.range (L.length + 1) := by
        simp only [Finset.mem_range, k]
        rw [← hlist, List.length_append]
        omega
      apply Finset.mem_image.mpr
      refine ⟨k, hk, ?_⟩
      apply Prod.ext
      · apply FreeMonoid.toList.injective
        simp only [f, FreeMonoid.toList_ofList, k]
        rw [← hlist, List.take_left]
      · apply FreeMonoid.toList.injective
        simp only [f, FreeMonoid.toList_ofList, k]
        rw [← hlist, List.drop_left]
  rw [MonoidAlgebra.mul_apply_antidiagonal A B w S (fun {_} => hs _)]
  rw [Finset.sum_image hf]

private theorem measurable_coeff_mul
    (A B : DiscretePath d N → TensorAlg d)
    (hA : ∀ u, Measurable fun X => A X u)
    (hB : ∀ u, Measurable fun X => B X u)
    (w : FreeMonoid (Fin d)) :
    Measurable fun X => (A X * B X) w := by
  simp_rw [coeff_mul_split]
  exact Finset.measurable_sum _ fun k _ =>
    (hA (FreeMonoid.ofList ((FreeMonoid.toList w).take k))).mul
      (hB (FreeMonoid.ofList ((FreeMonoid.toList w).drop k)))

private theorem measurable_letterSum_coeff (k : Fin N) (w : FreeMonoid (Fin d)) :
    Measurable fun X : DiscretePath d N => letterSum (X.incr k) w := by
  classical
  simp_rw [letterSum_apply]
  exact Finset.measurable_sum _ fun i _ => by
    by_cases hiw : FreeMonoid.of i = w
    · simpa only [if_pos hiw] using measurable_incr_apply k i
    · simp only [if_neg hiw]
      exact measurable_const

private theorem measurable_letterSum_pow_coeff (k : Fin N) :
    ∀ (n : ℕ) (w : FreeMonoid (Fin d)),
      Measurable fun X : DiscretePath d N => (letterSum (X.incr k) ^ n) w
  | 0, w => by
      simp only [pow_zero]
      exact measurable_const
  | n + 1, w => by
      simp only [pow_succ]
      exact measurable_coeff_mul
        (fun X => letterSum (X.incr k) ^ n)
        (fun X => letterSum (X.incr k))
        (measurable_letterSum_pow_coeff k n)
        (measurable_letterSum_coeff k) w

private theorem measurable_segExp_coeff (k : Fin N) (M : ℕ)
    (w : FreeMonoid (Fin d)) :
    Measurable fun X : DiscretePath d N => segExp (X.incr k) M w := by
  simp_rw [segExp_apply]
  exact Finset.measurable_sum _ fun n _ =>
    measurable_const.mul (measurable_letterSum_pow_coeff k n w)

private theorem measurable_segExp_list_prod_coeff (L : List (Fin N)) (M : ℕ) :
    ∀ w : FreeMonoid (Fin d),
      Measurable fun X : DiscretePath d N =>
        (L.map fun k => segExp (X.incr k) M).prod w := by
  induction L with
  | nil =>
      intro w
      simp only [List.map_nil, List.prod_nil]
      exact measurable_const
  | cons k L ih =>
      intro w
      simp only [List.map_cons, List.prod_cons]
      exact measurable_coeff_mul
        (fun X => segExp (X.incr k) M)
        (fun X => (L.map fun j => segExp (X.incr j) M).prod)
        (measurable_segExp_coeff k M) ih w

/-- Every full-signature coefficient is measurable: it is a finite polynomial in path
increments, hence in the measurable node coordinates. -/
theorem measurable_sigFull_coeff (w : FreeMonoid (Fin d)) :
    Measurable fun X : DiscretePath d N => sigFull X w := by
  simpa only [sigFull, sigTrunc] using
    measurable_segExp_list_prod_coeff (d := d) (List.finRange N)
      (FreeMonoid.length w) w

/-- **Uniform empirical measures recover the earlier empirical average `expectedSig`.**
Thus the pre-existing `expectedSig` is precisely the finite, uniformly weighted special case of
the measure-theoretic expected signature. -/
theorem expectedSigM_empirical {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (X : ι → DiscretePath d N) (w : FreeMonoid (Fin d)) :
    expectedSigM ((s.card : ℝ≥0∞)⁻¹ • (∑ j ∈ s, Measure.dirac (X j))) w
      = expectedSig s X (FreeMonoid.toList w).length w := by
  have hs_card : s.card ≠ 0 := Finset.card_ne_zero.mpr hs
  let f : DiscretePath d N → ℝ := fun Y => sigFull Y w
  have hf : StronglyMeasurable f :=
    (measurable_sigFull_coeff w).stronglyMeasurable
  have hfi : ∀ j ∈ s, Integrable f (Measure.dirac (X j)) := by
    intro j _
    exact integrable_dirac' hf (by simp)
  calc
    expectedSigM ((s.card : ℝ≥0∞)⁻¹ • (∑ j ∈ s, Measure.dirac (X j))) w
        = ((s.card : ℝ≥0∞)⁻¹).toReal •
            ∫ Y, f Y ∂(∑ j ∈ s, Measure.dirac (X j)) := by
              simp only [expectedSigM, integral_smul_measure, f]
    _ = ((s.card : ℝ≥0∞)⁻¹).toReal •
          ∑ j ∈ s, ∫ Y, f Y ∂Measure.dirac (X j) := by
            rw [integral_finsetSum_measure hfi]
    _ = ((s.card : ℝ≥0∞)⁻¹).toReal • ∑ j ∈ s, f (X j) := by
          apply congrArg
          exact Finset.sum_congr rfl fun j _ => integral_dirac' f (X j) hf
    _ = expectedSig s X (FreeMonoid.toList w).length w := by
          simp only [expectedSig, sigCoeff, sigFull, FreeMonoid.length, f, smul_eq_mul,
            ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- The degree-zero coefficient of an expected signature is one under a probability measure. -/
@[simp] theorem expectedSigM_one (P : Measure (DiscretePath d N)) [IsProbabilityMeasure P] :
    expectedSigM P 1 = 1 := by
  simp only [expectedSigM, sig_unital_full, integral_const]
  simp

end LeanCode
