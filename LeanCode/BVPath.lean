import LeanCode.Signature
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.MeasureTheory.Measure.Stieltjes

/-!
# BV-path layer, Part F10-B1

Foundations for the paper-literal generator set of Def A.6: continuous bounded-variation
paths and their coordinate Lebesgue–Stieltjes increment measures.

Pipeline (one coordinate `f : ℝ → ℝ`, continuous and of bounded variation on `[0, T]`):

1. `clampExt` extends `f` to all of `ℝ` by clamping time to `[0, T]` (constant outside);
   continuity and bounded variation transfer (`eVariationOn.comp_eq_of_monotoneOn`).
2. Explicit Jordan decomposition: `jordanPos = (V₀ + f)/2`, `jordanNeg = (V₀ − f)/2` where
   `V₀ = variationOnFromTo (clampExt T f) univ 0`.  Both are monotone
   (`variationOnFromTo.add_self_monotoneOn` / `.sub_self_monotoneOn`) and
   `jordanPos − jordanNeg = clampExt T f` by `ring` — no choice, fully explicit data.
3. Right continuity of both parts (Mathlib's
   `BoundedVariationOn.continuousWithinAt_variationOnFromTo_Ici`) turns them into bundled
   `StieltjesFunction`s: `stieltjesPos` / `stieltjesNeg`, hence Borel measures `μ⁺`, `μ⁻`
   that are finite on compacts.
4. **Left** continuity of the variation function
   (`BoundedVariationOn.continuousWithinAt_variationOnFromTo_Iic'`, proved here — Mathlib
   only ships the `Ici` direction) shows both measures have **no atoms**
   (`measure_singleton = 0`): the analytic key that makes the iterated-integral recursion
   of F10-B2 produce *continuous* levels.

The signed coordinate increment measure is the pair `(μ⁺, μ⁻)`; by
`StieltjesFunction.measure_Ioc` its increments recover `f b − f a` on `[0, T]`.
-/

namespace LeanCode

open Set Filter MeasureTheory
open scoped ENNReal NNReal

/-! ### Clamping ℝ onto `[0, T]` -/

/-- Clamp of the time line onto `[0, T]`: `t ↦ min (max t 0) T`. -/
noncomputable def clampIcc (T : ℝ) (t : ℝ) : ℝ := min (max t 0) T

theorem monotone_clampIcc (T : ℝ) : Monotone (clampIcc T) := fun a b hab => by
  unfold clampIcc; exact min_le_min (max_le_max hab le_rfl) le_rfl

theorem continuous_clampIcc (T : ℝ) : Continuous (clampIcc T) := by
  unfold clampIcc; fun_prop

theorem clampIcc_mem {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : clampIcc T t ∈ Icc 0 T :=
  ⟨le_min (le_max_right _ _) hT, min_le_right _ _⟩

theorem clampIcc_of_mem {T : ℝ} {t : ℝ} (ht : t ∈ Icc 0 T) : clampIcc T t = t := by
  unfold clampIcc; rw [max_eq_left ht.1, min_eq_left ht.2]

theorem clampIcc_image_univ {T : ℝ} (hT : 0 ≤ T) : clampIcc T '' univ = Icc 0 T := by
  apply Subset.antisymm
  · rintro x ⟨t, -, rfl⟩; exact clampIcc_mem hT t
  · intro x hx
    exact ⟨x, mem_univ _, clampIcc_of_mem hx⟩

/-- Clamped total extension of a coordinate function: agrees with `f` on `[0, T]`,
constant outside. -/
noncomputable def clampExt (T : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := f ∘ clampIcc T

theorem clampExt_of_mem {T : ℝ} (f : ℝ → ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    clampExt T f t = f t := by
  unfold clampExt; simp [clampIcc_of_mem ht]

theorem clampExt_continuous {T : ℝ} {f : ℝ → ℝ} (hT : 0 ≤ T)
    (hc : ContinuousOn f (Icc 0 T)) : Continuous (clampExt T f) :=
  hc.comp_continuous (continuous_clampIcc T) (clampIcc_mem hT)

theorem clampExt_bv {T : ℝ} {f : ℝ → ℝ} (hT : 0 ≤ T)
    (hbv : BoundedVariationOn f (Icc 0 T)) : BoundedVariationOn (clampExt T f) univ := by
  unfold BoundedVariationOn clampExt
  rw [eVariationOn.comp_eq_of_monotoneOn f (clampIcc T) ((monotone_clampIcc T).monotoneOn univ),
    clampIcc_image_univ hT]
  exact hbv

/-! ### Left continuity of the variation function (Mathlib gap) -/

/-- **Left mirror** of Mathlib's `BoundedVariationOn.continuousWithinAt_variationOnFromTo_Ici`
(only the `Ici` direction is shipped): if `f` has bounded variation on `univ` and is
left-continuous at `x`, so is `y ↦ variationOnFromTo f univ a y`.  Proof mirrors the
Mathlib `Ici` proof, on `tendsto_eVariationOn_Icc_zero_left`. -/
theorem _root_.BoundedVariationOn.continuousWithinAt_variationOnFromTo_Iic'
    {α : Type*} [LinearOrder α] {E : Type*} [PseudoEMetricSpace E] {f : α → E}
    [TopologicalSpace α] [OrderTopology α] (hf : BoundedVariationOn f univ) {a x : α}
    (hx : ContinuousWithinAt f (Iic x) x) :
    ContinuousWithinAt (variationOnFromTo f univ a) (Iic x) x := by
  have hrw : variationOnFromTo f univ a =
      fun y ↦ variationOnFromTo f univ a x + variationOnFromTo f univ x y := by
    ext y
    rw [variationOnFromTo.add hf.locallyBoundedVariationOn (mem_univ _) (mem_univ _) (mem_univ _)]
  rw [hrw]
  apply continuousWithinAt_const.add
  suffices H : ContinuousWithinAt (fun y ↦ (eVariationOn f (univ ∩ Icc y x)).toReal) (Iic x) x by
    have Hn := H.neg
    refine Hn.congr_of_mem (fun y hy ↦ ?_) ?_
    · rw [variationOnFromTo.eq_of_ge _ _ (mem_Iic.mp hy)]
    · simp
  simp only [ContinuousWithinAt, Icc_self]
  rw [eVariationOn.subsingleton _ (by grind [Set.Subsingleton])]
  apply (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
  apply Tendsto.mono_left _ (nhdsWithin_mono _ (subset_univ _))
  exact hf.tendsto_eVariationOn_Icc_zero_left (by simpa using hx)

/-! ### Explicit Jordan decomposition of a clamped coordinate -/

/-- Positive Jordan part `(V₀ + f)/2` of the clamped coordinate (explicit, no choice). -/
noncomputable def jordanPos (T : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun y => (variationOnFromTo (clampExt T f) univ 0 y + clampExt T f y) / 2

/-- Negative Jordan part `(V₀ − f)/2` of the clamped coordinate (explicit, no choice). -/
noncomputable def jordanNeg (T : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun y => (variationOnFromTo (clampExt T f) univ 0 y - clampExt T f y) / 2

theorem jordanPos_sub_jordanNeg (T : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    jordanPos T f y - jordanNeg T f y = clampExt T f y := by
  unfold jordanPos jordanNeg; ring

theorem jordanPos_monotone {T : ℝ} {f : ℝ → ℝ} (hT : 0 ≤ T)
    (hbv : BoundedVariationOn f (Icc 0 T)) : Monotone (jordanPos T f) := by
  intro a b hab
  have h := variationOnFromTo.add_self_monotoneOn
    (clampExt_bv hT hbv).locallyBoundedVariationOn (mem_univ (0:ℝ))
    (mem_univ a) (mem_univ b) hab
  simp only [Pi.add_apply] at h
  unfold jordanPos
  linarith

theorem jordanNeg_monotone {T : ℝ} {f : ℝ → ℝ} (hT : 0 ≤ T)
    (hbv : BoundedVariationOn f (Icc 0 T)) : Monotone (jordanNeg T f) := by
  intro a b hab
  have h := variationOnFromTo.sub_self_monotoneOn
    (clampExt_bv hT hbv).locallyBoundedVariationOn (mem_univ (0:ℝ))
    (mem_univ a) (mem_univ b) hab
  simp only [Pi.sub_apply] at h
  unfold jordanNeg
  linarith

/-! ### Bundled Stieltjes functions and their measures -/

/-- Stieltjes bundle of the positive Jordan part: monotone + right-continuous. -/
noncomputable def stieltjesPos {T : ℝ} {f : ℝ → ℝ} (hT : 0 ≤ T)
    (hc : ContinuousOn f (Icc 0 T)) (hbv : BoundedVariationOn f (Icc 0 T)) :
    StieltjesFunction ℝ where
  toFun := jordanPos T f
  mono' := jordanPos_monotone hT hbv
  right_continuous' := fun x => by
    have hg := clampExt_continuous hT hc
    have h1 : ContinuousWithinAt (variationOnFromTo (clampExt T f) univ 0) (Ici x) x :=
      (clampExt_bv hT hbv).continuousWithinAt_variationOnFromTo_Ici
        (hg.continuousAt.continuousWithinAt)
    exact (h1.add hg.continuousAt.continuousWithinAt).div_const 2

/-- Stieltjes bundle of the negative Jordan part: monotone + right-continuous. -/
noncomputable def stieltjesNeg {T : ℝ} {f : ℝ → ℝ} (hT : 0 ≤ T)
    (hc : ContinuousOn f (Icc 0 T)) (hbv : BoundedVariationOn f (Icc 0 T)) :
    StieltjesFunction ℝ where
  toFun := jordanNeg T f
  mono' := jordanNeg_monotone hT hbv
  right_continuous' := fun x => by
    have hg := clampExt_continuous hT hc
    have h1 : ContinuousWithinAt (variationOnFromTo (clampExt T f) univ 0) (Ici x) x :=
      (clampExt_bv hT hbv).continuousWithinAt_variationOnFromTo_Ici
        (hg.continuousAt.continuousWithinAt)
    exact (h1.sub hg.continuousAt.continuousWithinAt).div_const 2

/-- The positive-part Stieltjes measure has no atoms: path continuity kills jumps. -/
theorem stieltjesPos_measure_singleton {T : ℝ} {f : ℝ → ℝ} (hT : 0 ≤ T)
    (hc : ContinuousOn f (Icc 0 T)) (hbv : BoundedVariationOn f (Icc 0 T)) (a : ℝ) :
    (stieltjesPos hT hc hbv).measure {a} = 0 := by
  rw [StieltjesFunction.measure_singleton]
  have hg := clampExt_continuous hT hc
  have hleft : ContinuousWithinAt (jordanPos T f) (Iic a) a := by
    have h1 := (clampExt_bv hT hbv).continuousWithinAt_variationOnFromTo_Iic'
      (a := 0) (x := a) (hg.continuousAt.continuousWithinAt)
    exact (h1.add hg.continuousAt.continuousWithinAt).div_const 2
  have hll : Function.leftLim (jordanPos T f) a = jordanPos T f a :=
    leftLim_eq_of_tendsto ((inferInstance : (nhdsWithin a (Iio a)).NeBot).ne')
      (hleft.mono Iio_subset_Iic_self)
  show ENNReal.ofReal ((stieltjesPos hT hc hbv) a
      - Function.leftLim (stieltjesPos hT hc hbv) a) = 0
  have hfun : (stieltjesPos hT hc hbv : ℝ → ℝ) = jordanPos T f := rfl
  rw [hfun, hll]
  simp

/-- The negative-part Stieltjes measure has no atoms: path continuity kills jumps. -/
theorem stieltjesNeg_measure_singleton {T : ℝ} {f : ℝ → ℝ} (hT : 0 ≤ T)
    (hc : ContinuousOn f (Icc 0 T)) (hbv : BoundedVariationOn f (Icc 0 T)) (a : ℝ) :
    (stieltjesNeg hT hc hbv).measure {a} = 0 := by
  rw [StieltjesFunction.measure_singleton]
  have hg := clampExt_continuous hT hc
  have hleft : ContinuousWithinAt (jordanNeg T f) (Iic a) a := by
    have h1 := (clampExt_bv hT hbv).continuousWithinAt_variationOnFromTo_Iic'
      (a := 0) (x := a) (hg.continuousAt.continuousWithinAt)
    exact (h1.sub hg.continuousAt.continuousWithinAt).div_const 2
  have hll : Function.leftLim (jordanNeg T f) a = jordanNeg T f a :=
    leftLim_eq_of_tendsto ((inferInstance : (nhdsWithin a (Iio a)).NeBot).ne')
      (hleft.mono Iio_subset_Iic_self)
  show ENNReal.ofReal ((stieltjesNeg hT hc hbv) a
      - Function.leftLim (stieltjesNeg hT hc hbv) a) = 0
  have hfun : (stieltjesNeg hT hc hbv : ℝ → ℝ) = jordanNeg T f := rfl
  rw [hfun, hll]
  simp

end LeanCode
