import LeanCode.BVPath
import LeanCode.RoughPath

/-!
# Iterated Stieltjes-integral signatures of continuous BV paths

The recursive integral below is taken over `Set.Ioc`.  Since the positive and negative
Jordan-part Stieltjes measures have no atoms, the `Ioc`/`Ico`/`Icc`/`Ioo` endpoint
conventions are equivalent here.
-/

namespace LeanCode

open Set Filter MeasureTheory
open scoped ENNReal NNReal

theorem jordanPos_continuous {T : ℝ} {f : ℝ → ℝ} (hT : 0 ≤ T)
    (hc : ContinuousOn f (Icc 0 T)) (hbv : BoundedVariationOn f (Icc 0 T)) :
    Continuous (jordanPos T f) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hg := clampExt_continuous hT hc
  have hL : ContinuousWithinAt (jordanPos T f) (Iic x) x := by
    have h1 := (clampExt_bv hT hbv).continuousWithinAt_variationOnFromTo_Iic'
      (a := 0) (x := x) (hg.continuousAt.continuousWithinAt)
    exact (h1.add hg.continuousAt.continuousWithinAt).div_const 2
  have hR : ContinuousWithinAt (jordanPos T f) (Ici x) x := by
    have h1 := (clampExt_bv hT hbv).continuousWithinAt_variationOnFromTo_Ici
      (a := 0) (x := x) (hg.continuousAt.continuousWithinAt)
    exact (h1.add hg.continuousAt.continuousWithinAt).div_const 2
  rw [← continuousWithinAt_univ, ← Iic_union_Ici]
  exact hL.union hR

theorem jordanNeg_continuous {T : ℝ} {f : ℝ → ℝ} (hT : 0 ≤ T)
    (hc : ContinuousOn f (Icc 0 T)) (hbv : BoundedVariationOn f (Icc 0 T)) :
    Continuous (jordanNeg T f) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hg := clampExt_continuous hT hc
  have hL : ContinuousWithinAt (jordanNeg T f) (Iic x) x := by
    have h1 := (clampExt_bv hT hbv).continuousWithinAt_variationOnFromTo_Iic'
      (a := 0) (x := x) (hg.continuousAt.continuousWithinAt)
    exact (h1.sub hg.continuousAt.continuousWithinAt).div_const 2
  have hR : ContinuousWithinAt (jordanNeg T f) (Ici x) x := by
    have h1 := (clampExt_bv hT hbv).continuousWithinAt_variationOnFromTo_Ici
      (a := 0) (x := x) (hg.continuousAt.continuousWithinAt)
    exact (h1.sub hg.continuousAt.continuousWithinAt).div_const 2
  rw [← continuousWithinAt_univ, ← Iic_union_Ici]
  exact hL.union hR

/-- **F10-B2.** A continuous bounded-variation path on `[0, T]` with values in `ℝ^d`:
the data of the horizon, the path, and per-coordinate continuity + bounded variation on
`[0, T]`.  This is the continuous BV ambient path class of Remark A.3
(`C^{1-var}([0,T]; ℝ^d)`); as a *path class* per-coordinate BV is equivalent to
vector-valued BV, though the numeric variation differs (sum of coordinate variations vs a
vector norm) — no statement in this file depends on the numeric value.  NOTE (dual review
2026-07-28): Def A.6's literal generator is the *smooth-path* signatures, a subclass of
this ambient class; the generator-set replacement (a later batch) must either use that
subclass or supply the classical closure-equivalence bridge for BV generators. -/
structure BVPathOn (d : ℕ) where
  T : ℝ
  hT : 0 ≤ T
  toFun : ℝ → Fin d → ℝ
  cont : ∀ i : Fin d, ContinuousOn (fun t => toFun t i) (Set.Icc 0 T)
  bv : ∀ i : Fin d, BoundedVariationOn (fun t => toFun t i) (Set.Icc 0 T)

namespace BVPathOn

variable {d : ℕ}

noncomputable def stPos (X : BVPathOn d) (i : Fin d) : StieltjesFunction ℝ :=
  stieltjesPos X.hT (X.cont i) (X.bv i)

noncomputable def stNeg (X : BVPathOn d) (i : Fin d) : StieltjesFunction ℝ :=
  stieltjesNeg X.hT (X.cont i) (X.bv i)

/-- Positive part of the coordinate-`i` Lebesgue–Stieltjes increment measure. -/
noncomputable def muPos (X : BVPathOn d) (i : Fin d) : Measure ℝ := (X.stPos i).measure

noncomputable def muNeg (X : BVPathOn d) (i : Fin d) : Measure ℝ := (X.stNeg i).measure

instance (X : BVPathOn d) (i : Fin d) : NoAtoms (X.muPos i) :=
  ⟨fun a => stieltjesPos_measure_singleton _ _ _ a⟩

instance (X : BVPathOn d) (i : Fin d) : NoAtoms (X.muNeg i) :=
  ⟨fun a => stieltjesNeg_measure_singleton _ _ _ a⟩

instance (X : BVPathOn d) (i : Fin d) : IsLocallyFiniteMeasure (X.muPos i) := by
  unfold muPos stPos
  infer_instance

instance (X : BVPathOn d) (i : Fin d) : IsLocallyFiniteMeasure (X.muNeg i) := by
  unfold muNeg stNeg
  infer_instance

/-- Iterated-integral recursion on the REVERSED word (head = outermost letter), mirroring
`DiscretePath.sigIntRev`: integrate the previous level against `dX^i = dμ⁺ᵢ − dμ⁻ᵢ`.
The integration domain is `Ioc`; atomlessness makes all four standard endpoint
conventions equivalent. -/
noncomputable def sigBVRev (X : BVPathOn d) (s : ℝ) : List (Fin d) → ℝ → ℝ
  | [], _ => 1
  | i :: w, t =>
      (∫ u in Set.Ioc s t, X.sigBVRev s w u ∂(X.muPos i))
        - ∫ u in Set.Ioc s t, X.sigBVRev s w u ∂(X.muNeg i)

/-- **Def 2.4 for a continuous BV path**: two-parameter signature coefficient.

Domain contract (dual review 2026-07-28): the paper semantics hold ONLY on the ordered
simplex `0 ≤ s ≤ t ≤ T`.  For `t < s` every nonempty-word coefficient is `0` (`Ioc s t = ∅`)
— this is NOT the reverse/backward signature and satisfies no backward Chen relation.  For
`s` or `t` outside `[0, T]` the clamped extension makes this the signature of the stopped
path.  Both are conservative Lean totalizations, not paper content; downstream users must
not quantify paper-level claims over `s, t` beyond the simplex. -/
noncomputable def sigBV (X : BVPathOn d) (s t : ℝ) (w : FreeMonoid (Fin d)) : ℝ :=
  X.sigBVRev s (FreeMonoid.toList w).reverse t

@[simp] theorem sigBV_one (X : BVPathOn d) (s t : ℝ) : X.sigBV s t 1 = 1 := by
  simp [sigBV, sigBVRev]

/-- Paper word-recursion form, corresponding to `DiscretePath.sigInt_snoc`. -/
theorem sigBV_snoc (X : BVPathOn d) (s t : ℝ) (w : FreeMonoid (Fin d)) (i : Fin d) :
    X.sigBV s t (w * FreeMonoid.of i)
      = (∫ u in Set.Ioc s t, X.sigBV s u w ∂(X.muPos i))
        - ∫ u in Set.Ioc s t, X.sigBV s u w ∂(X.muNeg i) := by
  simp [sigBV, sigBVRev, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.reverse_append]

/-- The nonempty-word coefficient on the diagonal vanishes because `Ioc a a = ∅`. -/
theorem sigBV_same (X : BVPathOn d) (a : ℝ) (w : FreeMonoid (Fin d)) (hw : w ≠ 1) :
    X.sigBV a a w = 0 := by
  have hwlist : FreeMonoid.toList w ≠ [] := by
    intro h
    apply hw
    apply FreeMonoid.toList.injective
    simpa using h
  have hrev : (FreeMonoid.toList w).reverse ≠ [] := by
    simpa using hwlist
  obtain ⟨i, v, hv⟩ := List.exists_cons_of_ne_nil hrev
  rw [sigBV, hv]
  simp [sigBVRev]

/-- For an atomless locally finite measure, the indefinite `Ioc`-set integral of a
continuous integrand is continuous. -/
theorem continuous_setIntegral_Ioc_of_noAtoms
    (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] [NoAtoms μ]
    {g : ℝ → ℝ} (hg : Continuous g) (s : ℝ) :
    Continuous fun t => ∫ u in Set.Ioc s t, g u ∂μ := by
  rw [continuous_iff_continuousAt]
  intro t₀
  let F : ℝ → ℝ → ℝ := fun t u => (Ioc s t).indicator g u
  have hF : ContinuousAt (fun t => ∫ u, F t u ∂μ) t₀ := by
    apply continuousAt_of_dominated
      (bound := (Ioc s (t₀ + 1)).indicator fun u => ‖g u‖)
    · filter_upwards with t
      exact hg.aestronglyMeasurable.indicator measurableSet_Ioc
    · filter_upwards [Iio_mem_nhds (show t₀ < t₀ + 1 by linarith)] with t ht
      exact ae_of_all μ fun u => by
        simpa only [F, norm_indicator_eq_indicator_norm] using
          norm_indicator_le_of_subset
            (Ioc_subset_Ioc le_rfl (le_of_lt ht)) g u
    · rw [integrable_indicator_iff measurableSet_Ioc]
      exact hg.norm.integrableOn_Ioc
    · have hne : ∀ᵐ u ∂μ, u ≠ t₀ := by
        simp [ae_iff, measure_singleton]
      filter_upwards [hne] with u hu
      rcases lt_or_gt_of_ne hu with hut | hut
      · refine
          (continuousAt_const :
            ContinuousAt (fun _ : ℝ => F t₀ u) t₀).congr_of_eventuallyEq ?_
        filter_upwards [eventually_gt_nhds hut] with t ht
        simp only [F, Set.indicator_apply]
        by_cases hsu : s < u
        · rw [if_pos ⟨hsu, ht.le⟩, if_pos ⟨hsu, hut.le⟩]
        · rw [if_neg (fun h => hsu h.1), if_neg (fun h => hsu h.1)]
      · refine
          (continuousAt_const :
            ContinuousAt (fun _ : ℝ => F t₀ u) t₀).congr_of_eventuallyEq ?_
        filter_upwards [eventually_lt_nhds hut] with t ht
        simp only [F, Set.indicator_apply]
        rw [if_neg (fun h => (not_le_of_gt ht) h.2),
          if_neg (fun h => (not_le_of_gt hut) h.2)]
  simpa only [F, integral_indicator measurableSet_Ioc] using hF

theorem sigBVRev_continuous (X : BVPathOn d) (s : ℝ) (w : List (Fin d)) :
    Continuous (X.sigBVRev s w) := by
  induction w with
  | nil => exact continuous_const
  | cons i w ih =>
      exact (continuous_setIntegral_Ioc_of_noAtoms (X.muPos i) ih s).sub
        (continuous_setIntegral_Ioc_of_noAtoms (X.muNeg i) ih s)

theorem sigBV_measurable (X : BVPathOn d) (s : ℝ) (w : FreeMonoid (Fin d)) :
    Measurable fun t => X.sigBV s t w :=
  (X.sigBVRev_continuous s (FreeMonoid.toList w).reverse).measurable

theorem sigBVRev_integrableOn_Ioc (X : BVPathOn d) (s : ℝ) (w : List (Fin d))
    (a b : ℝ) : IntegrableOn (X.sigBVRev s w) (Ioc a b) :=
  (X.sigBVRev_continuous s w).integrableOn_Ioc

/-- Integrability against ANY locally finite measure — in particular against the measures
`muPos`/`muNeg` actually used in the recursion (review request 2026-07-28: the unprimed
version defaults to `volume`; this closes the `integral_undef = 0` escape hatch for the
recursion's own measures explicitly). -/
theorem sigBVRev_integrableOn_Ioc' (X : BVPathOn d) (s : ℝ) (w : List (Fin d))
    (a b : ℝ) (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] :
    IntegrableOn (X.sigBVRev s w) (Ioc a b) μ :=
  (X.sigBVRev_continuous s w).integrableOn_Ioc

theorem sigBVRev_integrableOn_muPos (X : BVPathOn d) (s : ℝ) (w : List (Fin d))
    (a b : ℝ) (i : Fin d) : IntegrableOn (X.sigBVRev s w) (Ioc a b) (X.muPos i) :=
  X.sigBVRev_integrableOn_Ioc' s w a b (X.muPos i)

theorem sigBVRev_integrableOn_muNeg (X : BVPathOn d) (s : ℝ) (w : List (Fin d))
    (a b : ℝ) (i : Fin d) : IntegrableOn (X.sigBVRev s w) (Ioc a b) (X.muNeg i) :=
  X.sigBVRev_integrableOn_Ioc' s w a b (X.muNeg i)

/-- Level 1 recovers the increment: for `s ≤ t` inside `[0, T]`,
`⟨i, 𝕏_{s,t}⟩ = X_t^i − X_s^i`. -/
theorem sigBV_single (X : BVPathOn d) {s t : ℝ} (hs : s ∈ Set.Icc 0 X.T)
    (ht : t ∈ Set.Icc 0 X.T) (hst : s ≤ t) (i : Fin d) :
    X.sigBV s t (FreeMonoid.of i) = X.toFun t i - X.toFun s i := by
  have hpos :
      (X.muPos i).real (Ioc s t) =
        jordanPos X.T (fun u => X.toFun u i) t
          - jordanPos X.T (fun u => X.toFun u i) s := by
    change
      ((stieltjesPos X.hT (X.cont i) (X.bv i)).measure (Ioc s t)).toReal = _
    rw [StieltjesFunction.measure_Ioc]
    calc
      _ = (stieltjesPos X.hT (X.cont i) (X.bv i)) t
          - (stieltjesPos X.hT (X.cont i) (X.bv i)) s :=
        ENNReal.toReal_ofReal (by
          change 0 ≤ jordanPos X.T (fun u => X.toFun u i) t
            - jordanPos X.T (fun u => X.toFun u i) s
          exact sub_nonneg.mpr (jordanPos_monotone X.hT (X.bv i) hst))
      _ = _ := rfl
  have hneg :
      (X.muNeg i).real (Ioc s t) =
        jordanNeg X.T (fun u => X.toFun u i) t
          - jordanNeg X.T (fun u => X.toFun u i) s := by
    change
      ((stieltjesNeg X.hT (X.cont i) (X.bv i)).measure (Ioc s t)).toReal = _
    rw [StieltjesFunction.measure_Ioc]
    calc
      _ = (stieltjesNeg X.hT (X.cont i) (X.bv i)) t
          - (stieltjesNeg X.hT (X.cont i) (X.bv i)) s :=
        ENNReal.toReal_ofReal (by
          change 0 ≤ jordanNeg X.T (fun u => X.toFun u i) t
            - jordanNeg X.T (fun u => X.toFun u i) s
          exact sub_nonneg.mpr (jordanNeg_monotone X.hT (X.bv i) hst))
      _ = _ := rfl
  rw [show FreeMonoid.of i = 1 * FreeMonoid.of i by simp, sigBV_snoc]
  simp only [sigBV_one, setIntegral_const, smul_eq_mul, mul_one, hpos, hneg]
  have htJordan :=
    jordanPos_sub_jordanNeg X.T (fun u => X.toFun u i) t
  have hsJordan :=
    jordanPos_sub_jordanNeg X.T (fun u => X.toFun u i) s
  rw [clampExt_of_mem _ ht] at htJordan
  rw [clampExt_of_mem _ hs] at hsJordan
  linarith

end BVPathOn

end LeanCode
