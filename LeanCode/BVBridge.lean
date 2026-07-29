import LeanCode.BVSignature

namespace LeanCode

open Set Filter MeasureTheory intervalIntegral
open scoped BigOperators ENNReal NNReal

variable {d N : ℕ}

/-- Each coordinate of the clamp-sum interpolation is globally Lipschitz. -/
theorem DiscretePath.interp_coord_lipschitz (X : DiscretePath d N) (i : Fin d) :
    LipschitzWith (∑ k : Fin N, ‖X.incr k i‖₊) (fun t => X.interp t i) := by
  classical
  apply LipschitzWith.of_dist_le_mul
  intro t s
  rw [Real.dist_eq, Real.dist_eq, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
  simp only [DiscretePath.interp]
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  calc
    ‖∑ k : Fin N, (
        min 1 (max 0 (t - (k : ℕ))) * X.incr k i -
          min 1 (max 0 (s - (k : ℕ))) * X.incr k i)‖
        ≤ ∑ k : Fin N,
            ‖min 1 (max 0 (t - (k : ℕ))) * X.incr k i -
              min 1 (max 0 (s - (k : ℕ))) * X.incr k i‖ :=
      norm_sum_le _ _
    _ ≤ ∑ k : Fin N, ‖X.incr k i‖ * ‖t - s‖ := by
      apply Finset.sum_le_sum
      intro k _
      rw [← sub_mul, norm_mul, mul_comm]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      calc
        |min 1 (max 0 (t - (k : ℕ))) - min 1 (max 0 (s - (k : ℕ)))|
            ≤ max |(1 : ℝ) - 1|
                |max 0 (t - (k : ℕ)) - max 0 (s - (k : ℕ))| :=
          abs_min_sub_min_le_max _ _ _ _
        _ ≤ max |(1 : ℝ) - 1|
                (max |(0 : ℝ) - 0| |(t - (k : ℕ)) - (s - (k : ℕ))|) :=
          max_le_max le_rfl (abs_max_sub_max_le_max _ _ _ _)
        _ = |t - s| := by
          simp [show (t - (k : ℕ)) - (s - (k : ℕ)) = t - s by ring, abs_nonneg]
    _ = (↑(∑ k : Fin N, ‖X.incr k i‖₊) : ℝ) * ‖t - s‖ := by
      rw [NNReal.coe_sum]
      simp only [coe_nnnorm]
      exact (Finset.sum_mul _ _ _).symm

theorem lipschitzWith_boundedVariationOn {f : ℝ → ℝ} {K : NNReal} (h : LipschitzWith K f)
    (a b : ℝ) (hab : a ≤ b) : BoundedVariationOn f (Icc a b) := by
  unfold BoundedVariationOn
  have hid : eVariationOn (id : ℝ → ℝ) (Icc a b) ≤ ENNReal.ofReal (b - a) := by
    have hmono : MonotoneOn (id : ℝ → ℝ) (Icc a b) := fun p _ q _ hpq => hpq
    have := hmono.eVariationOn_le (a := a) (b := b) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
    simpa [inter_self] using this
  have hcomp : eVariationOn (f ∘ id) (Icc a b) ≤ K * eVariationOn id (Icc a b) :=
    h.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ _ _)
  have hlt : eVariationOn (f ∘ id) (Icc a b) < ⊤ :=
    lt_of_le_of_lt hcomp (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (lt_of_le_of_lt hid ENNReal.ofReal_lt_top))
  rw [show f ∘ id = f from rfl] at hlt
  exact hlt.ne

/-- The piecewise-linear interpolation, bundled as a continuous BV path on `[0,N]`. -/
noncomputable def DiscretePath.toBVPathOn (X : DiscretePath d N) : BVPathOn d where
  T := (N : ℝ)
  hT := Nat.cast_nonneg N
  toFun := fun t => X.interp t
  cont := fun i => ((continuous_apply i).comp X.interp_continuous).continuousOn
  bv := fun i => lipschitzWith_boundedVariationOn (X.interp_coord_lipschitz i) 0 N
    (Nat.cast_nonneg N)

private theorem DiscretePath.interp_coord_eq_zero_tail (X : DiscretePath d N) (i : Fin d)
    {t : ℝ} (ht : t ≤ 0) : X.interp t i = X.interp 0 i := by
  classical
  simp only [DiscretePath.interp]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  have hkn : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
  have hk : t - (k : ℕ) ≤ 0 := by linarith
  have hk0 : (0 : ℝ) - (k : ℕ) ≤ 0 := by linarith
  rw [max_eq_left hk, max_eq_left hk0]

private theorem DiscretePath.interp_coord_eq_right_tail (X : DiscretePath d N) (i : Fin d)
    {t : ℝ} (ht : (N : ℝ) ≤ t) : X.interp t i = X.interp (N : ℝ) i := by
  classical
  simp only [DiscretePath.interp]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  have hkN : (k : ℕ) + 1 ≤ N := k.isLt
  have hkNreal : ((k : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hkN
  have hkt : (1 : ℝ) ≤ t - (k : ℕ) := by
    linarith
  have hkN' : (1 : ℝ) ≤ (N : ℝ) - (k : ℕ) := by linarith
  rw [max_eq_right (le_trans zero_le_one hkt), max_eq_right (le_trans zero_le_one hkN'),
    min_eq_left hkt, min_eq_left hkN']

/-- Clamping the already constant-tail interpolation does not change it. -/
theorem DiscretePath.interp_coord_clampExt (X : DiscretePath d N) (i : Fin d) :
    clampExt (N : ℝ) (fun t => X.interp t i) = fun t => X.interp t i := by
  funext t
  by_cases ht0 : t < 0
  · have hc : clampIcc (N : ℝ) t = 0 := by
      unfold clampIcc
      rw [max_eq_right ht0.le, min_eq_left (Nat.cast_nonneg N)]
    rw [clampExt, Function.comp_apply, hc]
    exact (X.interp_coord_eq_zero_tail i ht0.le).symm
  · by_cases htN : t ≤ (N : ℝ)
    · exact clampExt_of_mem _ ⟨le_of_not_gt ht0, htN⟩
    · have hc : clampIcc (N : ℝ) t = N := by
        unfold clampIcc
        rw [max_eq_left (le_trans (Nat.cast_nonneg N) (lt_of_not_ge htN).le),
          min_eq_right (lt_of_not_ge htN).le]
      rw [clampExt, Function.comp_apply, hc]
      exact (X.interp_coord_eq_right_tail i (lt_of_not_ge htN).le).symm

/-- Variation of an affine real function with nonnegative slope. -/
theorem eVariationOn_affine_of_nonneg (c v x y : ℝ) (hv : 0 ≤ v) (hxy : x ≤ y) :
    eVariationOn (fun u => c + v * u) (Icc x y) = ENNReal.ofReal (v * (y - x)) := by
  apply le_antisymm
  · have hmono : MonotoneOn (fun u => c + v * u) (Icc x y) := by
      intro a _ b _ hab
      have := mul_le_mul_of_nonneg_left hab hv
      simp only
      linarith
    have h := hmono.eVariationOn_le (a := x) (b := y) ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩
    calc
      eVariationOn (fun u => c + v * u) (Icc x y)
          = eVariationOn (fun u => c + v * u) (Icc x y ∩ Icc x y) := by rw [inter_self]
      _ ≤ ENNReal.ofReal ((c + v * y) - (c + v * x)) := h
      _ = ENNReal.ofReal (v * (y - x)) := by ring_nf
  · have h := eVariationOn.edist_le (fun u => c + v * u)
      (show x ∈ Icc x y from ⟨le_rfl, hxy⟩) (show y ∈ Icc x y from ⟨hxy, le_rfl⟩)
    calc
      ENNReal.ofReal (v * (y - x)) = edist (c + v * x) (c + v * y) := by
        rw [edist_dist, Real.dist_eq]
        congr 1
        rw [show (c + v * x) - (c + v * y) = -(v * (y - x)) by ring, abs_neg,
          abs_of_nonneg (by nlinarith : (0 : ℝ) ≤ v * (y - x))]
      _ ≤ _ := h

/-- Taking the negative of a real-valued function leaves its variation unchanged. -/
theorem eVariationOn_neg (f : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun x => -f x) s = eVariationOn f s := by
  unfold eVariationOn
  congr 1
  ext p
  congr 1
  funext i
  exact edist_neg_neg _ _

/-- Variation of an affine real function with arbitrary slope. -/
theorem eVariationOn_affine (c v x y : ℝ) (hxy : x ≤ y) :
    eVariationOn (fun u => c + v * u) (Icc x y) =
      ENNReal.ofReal (|v| * (y - x)) := by
  rcases le_or_gt 0 v with hv | hv
  · rw [eVariationOn_affine_of_nonneg c v x y hv hxy, abs_of_nonneg hv]
  · have hv' : 0 ≤ -v := neg_nonneg.mpr hv.le
    rw [← eVariationOn_neg (fun u => c + v * u) (Icc x y)]
    have heq : (fun u : ℝ => -(c + v * u)) = fun u => -c + (-v) * u := by
      funext u
      ring
    rw [heq, eVariationOn_affine_of_nonneg (-c) (-v) x y hv' hxy,
      abs_of_neg hv]

/-- On one interpolation segment, coordinate variation is absolute slope times elapsed time. -/
theorem DiscretePath.variation_on_segment (X : DiscretePath d N) (i : Fin d) (k : Fin N)
    {u u' : ℝ} (hu : ((k : ℕ) : ℝ) ≤ u) (huu : u ≤ u')
    (hu' : u' ≤ ((k : ℕ) : ℝ) + 1) :
    variationOnFromTo (fun t => X.interp t i) univ u u'
      = |X.incr k i| * (u' - u) := by
  rw [variationOnFromTo.eq_of_le _ _ huu, univ_inter]
  have heq : EqOn (fun t => X.interp t i)
      (fun t => (X.pts k.castSucc i - ((k : ℕ) : ℝ) * X.incr k i) +
        X.incr k i * t) (Icc u u') := by
    intro t ht
    have hseg := X.interp_eqOn_segment k
      ⟨hu.trans ht.1, ht.2.trans hu'⟩
    have := congrFun hseg i
    dsimp only at this ⊢
    linarith
  rw [eVariationOn.congr heq, eVariationOn_affine _ _ _ _ huu,
    ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr huu))]

private theorem DiscretePath.interp_coord_bv_univ (X : DiscretePath d N) (i : Fin d) :
    BoundedVariationOn (fun t => X.interp t i) univ := by
  rw [← X.interp_coord_clampExt i]
  exact clampExt_bv (Nat.cast_nonneg N) (X.toBVPathOn.bv i)

/-- The coordinate variation vanishes on the constant left tail. -/
theorem DiscretePath.variation_left_tail (X : DiscretePath d N) (i : Fin d)
    {u u' : ℝ} (huu : u ≤ u') (h : u' ≤ 0) :
    variationOnFromTo (fun t => X.interp t i) univ u u' = 0 := by
  rw [variationOnFromTo.eq_of_le _ _ huu, univ_inter]
  have heq : EqOn (fun t => X.interp t i) (fun _ => X.interp 0 i) (Icc u u') := by
    intro t ht
    exact X.interp_coord_eq_zero_tail i (ht.2.trans h)
  rw [eVariationOn.congr heq]
  simp [eVariationOn]

/-- The coordinate variation vanishes on the constant right tail. -/
theorem DiscretePath.variation_right_tail (X : DiscretePath d N) (i : Fin d)
    {u u' : ℝ} (huu : u ≤ u') (h : (N : ℝ) ≤ u) :
    variationOnFromTo (fun t => X.interp t i) univ u u' = 0 := by
  rw [variationOnFromTo.eq_of_le _ _ huu, univ_inter]
  have heq : EqOn (fun t => X.interp t i) (fun _ => X.interp (N : ℝ) i) (Icc u u') := by
    intro t ht
    exact X.interp_coord_eq_right_tail i (h.trans ht.1)
  rw [eVariationOn.congr heq]
  simp [eVariationOn]

private theorem DiscretePath.interpDeriv_eq_of_mem_Ico (X : DiscretePath d N)
    (k : Fin N) (i : Fin d) {t : ℝ}
    (ht : t ∈ Ico ((k : ℕ) : ℝ) (((k : ℕ) : ℝ) + 1)) :
    X.interpDeriv t i = X.incr k i := by
  classical
  rcases ht with ⟨ht0, ht1⟩
  rw [DiscretePath.interpDeriv, Finset.sum_eq_single k]
  · rw [if_pos ⟨ht0, ht1⟩]
  · intro j _ hjk
    rw [if_neg]
    intro hj
    have hjkne : (j : ℕ) ≠ (k : ℕ) := by
      intro h
      exact hjk (Fin.ext h)
    by_cases hjlt : (j : ℕ) < (k : ℕ)
    · have hcast : ((j : ℕ) : ℝ) + 1 ≤ ((k : ℕ) : ℝ) := by
        exact_mod_cast (show (j : ℕ) + 1 ≤ (k : ℕ) by omega)
      exact (not_lt_of_ge (hcast.trans ht0)) hj.2
    · have hcast : ((k : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by
        exact_mod_cast (show (k : ℕ) + 1 ≤ (j : ℕ) by omega)
      exact (not_lt_of_ge (hcast.trans hj.1)) ht1
  · simp

private theorem DiscretePath.interpDeriv_eq_zero_of_lt (X : DiscretePath d N)
    (i : Fin d) {t : ℝ} (ht : t < 0) : X.interpDeriv t i = 0 := by
  classical
  simp only [DiscretePath.interpDeriv]
  apply Finset.sum_eq_zero
  intro k _
  rw [if_neg]
  intro hk
  have hkn : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
  linarith

private theorem DiscretePath.interpDeriv_eq_zero_of_ge (X : DiscretePath d N)
    (i : Fin d) {t : ℝ} (ht : (N : ℝ) ≤ t) : X.interpDeriv t i = 0 := by
  classical
  simp only [DiscretePath.interpDeriv]
  apply Finset.sum_eq_zero
  intro k _
  rw [if_neg]
  intro hk
  have hkN : (k : ℕ) + 1 ≤ N := k.isLt
  have hkNreal : ((k : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hkN
  linarith

/-- The interpolation coordinate has the prescribed right derivative at every real time,
including all integer nodes. -/
theorem DiscretePath.interp_coord_hasDerivWithinAt (X : DiscretePath d N) (i : Fin d)
    (y : ℝ) :
    HasDerivWithinAt (fun t => X.interp t i) (X.interpDeriv y i) (Ioi y) y := by
  by_cases hy0 : y < 0
  · rw [X.interpDeriv_eq_zero_of_lt i hy0]
    have hconst : HasDerivWithinAt (fun _ : ℝ => X.interp 0 i) 0 (Ioi y) y :=
      hasDerivWithinAt_const y (Ioi y) _
    apply hconst.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hy0)] with z hz hz0
      exact X.interp_coord_eq_zero_tail i hz0.le
    · exact X.interp_coord_eq_zero_tail i hy0.le
  · have hy0' : 0 ≤ y := le_of_not_gt hy0
    by_cases hyN : (N : ℝ) ≤ y
    · rw [X.interpDeriv_eq_zero_of_ge i hyN]
      have hconst : HasDerivWithinAt (fun _ : ℝ => X.interp (N : ℝ) i) 0 (Ioi y) y :=
        hasDerivWithinAt_const y (Ioi y) _
      apply hconst.congr_of_eventuallyEq
      · filter_upwards [self_mem_nhdsWithin] with z hz
        exact X.interp_coord_eq_right_tail i (hyN.trans hz.le)
      · exact X.interp_coord_eq_right_tail i hyN
    · have hyN' : y < (N : ℝ) := lt_of_not_ge hyN
      let n : ℕ := ⌊y⌋₊
      have hnle : (n : ℝ) ≤ y := Nat.floor_le hy0'
      have hylt : y < (n : ℝ) + 1 := Nat.lt_floor_add_one y
      have hnN : n < N := by
        by_contra h
        have hNn : N ≤ n := Nat.le_of_not_gt h
        have hNn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hNn
        linarith
      let k : Fin N := ⟨n, hnN⟩
      rw [X.interpDeriv_eq_of_mem_Ico k i
        (show y ∈ Ico ((k : ℕ) : ℝ) (((k : ℕ) : ℝ) + 1) by
          simpa [k] using And.intro hnle hylt)]
      have haff : HasDerivWithinAt
          (fun z : ℝ => X.pts k.castSucc i + (z - ((k : ℕ) : ℝ)) * X.incr k i)
          (X.incr k i) (Ioi y) y := by
        simpa using
          ((((hasDerivWithinAt_id y (Ioi y)).sub_const (((k : ℕ) : ℝ))).mul_const
            (X.incr k i)).const_add (X.pts k.castSucc i))
      apply haff.congr_of_eventuallyEq
      · filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hylt)] with z hz hzlt
        have hseg := X.interp_eqOn_segment k
          (show z ∈ Icc ((k : ℕ) : ℝ) (((k : ℕ) : ℝ) + 1) from
            ⟨hnle.trans hz.le, hzlt.le⟩)
        exact congrFun hseg i
      · have hseg := X.interp_eqOn_segment k
          (show y ∈ Icc ((k : ℕ) : ℝ) (((k : ℕ) : ℝ) + 1) from
            ⟨hnle, hylt.le⟩)
        exact congrFun hseg i

/-- The signed variation primitive has right derivative equal to the absolute interpolation
slope at every real time. -/
theorem DiscretePath.variation_hasDerivWithinAt (X : DiscretePath d N) (i : Fin d)
    (x : ℝ) (y : ℝ) :
    HasDerivWithinAt
      (fun z => variationOnFromTo (fun t => X.interp t i) univ x z)
      |X.interpDeriv y i| (Ioi y) y := by
  let g : ℝ → ℝ := fun t => X.interp t i
  have hgbv : BoundedVariationOn g univ := X.interp_coord_bv_univ i
  by_cases hy0 : y < 0
  · rw [X.interpDeriv_eq_zero_of_lt i hy0, abs_zero]
    have hconst : HasDerivWithinAt
        (fun _ : ℝ => variationOnFromTo g univ x y) 0 (Ioi y) y :=
      hasDerivWithinAt_const y (Ioi y) _
    apply hconst.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hy0)] with z hz hz0
      calc
        variationOnFromTo g univ x z =
            variationOnFromTo g univ x y + variationOnFromTo g univ y z := by
              symm
              exact variationOnFromTo.add hgbv.locallyBoundedVariationOn
                (mem_univ _) (mem_univ _) (mem_univ _)
        _ = variationOnFromTo g univ x y := by
          rw [X.variation_left_tail i hz.le hz0.le, add_zero]
    · rfl
  · have hy0' : 0 ≤ y := le_of_not_gt hy0
    by_cases hyN : (N : ℝ) ≤ y
    · rw [X.interpDeriv_eq_zero_of_ge i hyN, abs_zero]
      have hconst : HasDerivWithinAt
          (fun _ : ℝ => variationOnFromTo g univ x y) 0 (Ioi y) y :=
        hasDerivWithinAt_const y (Ioi y) _
      apply hconst.congr_of_eventuallyEq
      · filter_upwards [self_mem_nhdsWithin] with z hz
        calc
          variationOnFromTo g univ x z =
              variationOnFromTo g univ x y + variationOnFromTo g univ y z := by
                symm
                exact variationOnFromTo.add hgbv.locallyBoundedVariationOn
                  (mem_univ _) (mem_univ _) (mem_univ _)
          _ = variationOnFromTo g univ x y := by
            rw [X.variation_right_tail i hz.le hyN, add_zero]
      · simp [g]
    · have hyN' : y < (N : ℝ) := lt_of_not_ge hyN
      let n : ℕ := ⌊y⌋₊
      have hnle : (n : ℝ) ≤ y := Nat.floor_le hy0'
      have hylt : y < (n : ℝ) + 1 := Nat.lt_floor_add_one y
      have hnN : n < N := by
        by_contra h
        have hNn : N ≤ n := Nat.le_of_not_gt h
        have hNn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hNn
        linarith
      let k : Fin N := ⟨n, hnN⟩
      rw [X.interpDeriv_eq_of_mem_Ico k i
        (show y ∈ Ico ((k : ℕ) : ℝ) (((k : ℕ) : ℝ) + 1) by
          simpa [k] using And.intro hnle hylt)]
      have haff : HasDerivWithinAt
          (fun z : ℝ => variationOnFromTo g univ x y + |X.incr k i| * (z - y))
          |X.incr k i| (Ioi y) y := by
        simpa using
          (((hasDerivWithinAt_id y (Ioi y)).sub_const y).const_mul
            |X.incr k i|).const_add (variationOnFromTo g univ x y)
      apply haff.congr_of_eventuallyEq
      · filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hylt)] with z hz hzlt
        calc
          variationOnFromTo g univ x z =
              variationOnFromTo g univ x y + variationOnFromTo g univ y z := by
                symm
                exact variationOnFromTo.add hgbv.locallyBoundedVariationOn
                  (mem_univ _) (mem_univ _) (mem_univ _)
          _ = variationOnFromTo g univ x y + |X.incr k i| * (z - y) := by
            rw [X.variation_on_segment i k hnle hz.le hzlt.le]
      · simp [g]

private theorem DiscretePath.variation_primitive_continuous (X : DiscretePath d N)
    (i : Fin d) (x : ℝ) :
    Continuous (fun z => variationOnFromTo (fun t => X.interp t i) univ x z) := by
  let g : ℝ → ℝ := fun t => X.interp t i
  have hg : Continuous g := (continuous_apply i).comp X.interp_continuous
  have hgbv : BoundedVariationOn g (Icc (0 : ℝ) N) := X.toBVPathOn.bv i
  have hj : Continuous (jordanPos (N : ℝ) g) :=
    jordanPos_continuous (Nat.cast_nonneg N) hg.continuousOn hgbv
  have hV0 : Continuous (fun z => variationOnFromTo g univ 0 z) := by
    have hc := (hj.const_mul 2).sub hg
    convert hc using 1
    funext z
    unfold jordanPos
    rw [X.interp_coord_clampExt i]
    ring
  have hgbv' : BoundedVariationOn g univ := X.interp_coord_bv_univ i
  have hc : Continuous
      (fun z => variationOnFromTo g univ 0 z - variationOnFromTo g univ 0 x) :=
    hV0.sub continuous_const
  convert hc using 1
  funext z
  have hadd := variationOnFromTo.add hgbv'.locallyBoundedVariationOn
    (a := 0) (b := x) (c := z) (mem_univ _) (mem_univ _) (mem_univ _)
  dsimp only [g] at hadd ⊢
  linarith

/-- Coordinate variation equals the integral of the absolute piecewise-constant slope. -/
theorem DiscretePath.variation_eq_integral (X : DiscretePath d N) (i : Fin d)
    {x y : ℝ} (hxy : x ≤ y) :
    variationOnFromTo (fun t => X.interp t i) univ x y
      = ∫ u in x..y, |X.interpDeriv u i| := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hxy
    (X.variation_primitive_continuous i x).continuousOn
    (fun z _ => X.variation_hasDerivWithinAt i x z)
    (X.interpDeriv_intervalIntegrable i x y).norm
  simpa [Real.norm_eq_abs, variationOnFromTo.self] using hftc.symm

/-- The coordinate increment equals the integral of `interpDeriv` on every ordered interval. -/
theorem DiscretePath.interp_coord_eq_integral (X : DiscretePath d N) (i : Fin d)
    {x y : ℝ} (hxy : x ≤ y) :
    X.interp y i - X.interp x i = ∫ u in x..y, X.interpDeriv u i := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hxy
    (((continuous_apply i).comp X.interp_continuous).continuousOn)
    (fun z _ => X.interp_coord_hasDerivWithinAt i z)
    (X.interpDeriv_intervalIntegrable i x y)
  exact hftc.symm

private theorem max_self_zero_eq (a : ℝ) : max a 0 = (|a| + a) / 2 := by
  by_cases ha : 0 ≤ a
  · rw [max_eq_left ha, abs_of_nonneg ha]
    ring
  · have ha' : a < 0 := lt_of_not_ge ha
    rw [max_eq_right ha'.le, abs_of_neg ha']
    ring

private theorem max_neg_zero_eq (a : ℝ) : max (-a) 0 = (|a| - a) / 2 := by
  by_cases ha : 0 ≤ a
  · rw [max_eq_right (neg_nonpos.mpr ha), abs_of_nonneg ha]
    ring
  · have ha' : a < 0 := lt_of_not_ge ha
    rw [max_eq_left (neg_nonneg.mpr ha'.le), abs_of_neg ha']
    ring

private theorem DiscretePath.interpDeriv_measurable (X : DiscretePath d N) (i : Fin d) :
    Measurable (fun u => X.interpDeriv u i) := by
  classical
  unfold DiscretePath.interpDeriv
  generalize (Finset.univ : Finset (Fin N)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
      simp only [Finset.sum_insert hks]
      exact (Measurable.ite measurableSet_Ico measurable_const measurable_const).add ih

private theorem DiscretePath.interpDeriv_pos_intervalIntegrable (X : DiscretePath d N)
    (i : Fin d) (a b : ℝ) :
    IntervalIntegrable (fun u => max (X.interpDeriv u i) 0) volume a b := by
  have hfun : (fun u => max (X.interpDeriv u i) 0) =
      fun u => (|X.interpDeriv u i| + X.interpDeriv u i) / 2 := by
    funext u
    exact max_self_zero_eq _
  rw [hfun]
  exact ((X.interpDeriv_intervalIntegrable i a b).norm.add
    (X.interpDeriv_intervalIntegrable i a b)).div_const 2

private theorem DiscretePath.interpDeriv_neg_intervalIntegrable (X : DiscretePath d N)
    (i : Fin d) (a b : ℝ) :
    IntervalIntegrable (fun u => max (-X.interpDeriv u i) 0) volume a b := by
  have hfun : (fun u => max (-X.interpDeriv u i) 0) =
      fun u => (|X.interpDeriv u i| - X.interpDeriv u i) / 2 := by
    funext u
    exact max_neg_zero_eq _
  rw [hfun]
  exact ((X.interpDeriv_intervalIntegrable i a b).norm.sub
    (X.interpDeriv_intervalIntegrable i a b)).div_const 2

/-- The positive Jordan increment is the integral of the positive slope. -/
theorem DiscretePath.jordanPos_incr (X : DiscretePath d N) (i : Fin d)
    {x y : ℝ} (hxy : x ≤ y) :
    jordanPos (N : ℝ) (fun t => X.interp t i) y -
        jordanPos (N : ℝ) (fun t => X.interp t i) x
      = ∫ u in x..y, max (X.interpDeriv u i) 0 := by
  let g : ℝ → ℝ := fun t => X.interp t i
  have hgbv : BoundedVariationOn g univ := X.interp_coord_bv_univ i
  have hadd := variationOnFromTo.add hgbv.locallyBoundedVariationOn
    (a := 0) (b := x) (c := y) (mem_univ _) (mem_univ _) (mem_univ _)
  have hv := X.variation_eq_integral i hxy
  have hg := X.interp_coord_eq_integral i hxy
  have habs : IntervalIntegrable (fun u => |X.interpDeriv u i|) volume x y := by
    simpa only [Real.norm_eq_abs] using (X.interpDeriv_intervalIntegrable i x y).norm
  have hder := X.interpDeriv_intervalIntegrable i x y
  have hfun : (fun u => max (X.interpDeriv u i) 0) =
      fun u => (|X.interpDeriv u i| + X.interpDeriv u i) / 2 := by
    funext u
    exact max_self_zero_eq _
  unfold jordanPos
  rw [X.interp_coord_clampExt i]
  dsimp only [g] at hadd
  calc
    (variationOnFromTo (fun t => X.interp t i) univ 0 y + X.interp y i) / 2 -
          (variationOnFromTo (fun t => X.interp t i) univ 0 x + X.interp x i) / 2 =
        (variationOnFromTo (fun t => X.interp t i) univ x y +
          (X.interp y i - X.interp x i)) / 2 := by linarith
    _ = ((∫ u in x..y, |X.interpDeriv u i|) +
          ∫ u in x..y, X.interpDeriv u i) / 2 := by rw [hv, hg]
    _ = ∫ u in x..y, max (X.interpDeriv u i) 0 := by
      rw [hfun, intervalIntegral.integral_div,
        intervalIntegral.integral_add habs hder]

/-- The negative Jordan increment is the integral of the negative slope. -/
theorem DiscretePath.jordanNeg_incr (X : DiscretePath d N) (i : Fin d)
    {x y : ℝ} (hxy : x ≤ y) :
    jordanNeg (N : ℝ) (fun t => X.interp t i) y -
        jordanNeg (N : ℝ) (fun t => X.interp t i) x
      = ∫ u in x..y, max (-X.interpDeriv u i) 0 := by
  let g : ℝ → ℝ := fun t => X.interp t i
  have hgbv : BoundedVariationOn g univ := X.interp_coord_bv_univ i
  have hadd := variationOnFromTo.add hgbv.locallyBoundedVariationOn
    (a := 0) (b := x) (c := y) (mem_univ _) (mem_univ _) (mem_univ _)
  have hv := X.variation_eq_integral i hxy
  have hg := X.interp_coord_eq_integral i hxy
  have habs : IntervalIntegrable (fun u => |X.interpDeriv u i|) volume x y := by
    simpa only [Real.norm_eq_abs] using (X.interpDeriv_intervalIntegrable i x y).norm
  have hder := X.interpDeriv_intervalIntegrable i x y
  have hfun : (fun u => max (-X.interpDeriv u i) 0) =
      fun u => (|X.interpDeriv u i| - X.interpDeriv u i) / 2 := by
    funext u
    exact max_neg_zero_eq _
  unfold jordanNeg
  rw [X.interp_coord_clampExt i]
  dsimp only [g] at hadd
  calc
    (variationOnFromTo (fun t => X.interp t i) univ 0 y - X.interp y i) / 2 -
          (variationOnFromTo (fun t => X.interp t i) univ 0 x - X.interp x i) / 2 =
        (variationOnFromTo (fun t => X.interp t i) univ x y -
          (X.interp y i - X.interp x i)) / 2 := by linarith
    _ = ((∫ u in x..y, |X.interpDeriv u i|) -
          ∫ u in x..y, X.interpDeriv u i) / 2 := by rw [hv, hg]
    _ = ∫ u in x..y, max (-X.interpDeriv u i) 0 := by
      rw [hfun, intervalIntegral.integral_div,
        intervalIntegral.integral_sub habs hder]

/-- The positive Stieltjes measure of the interpolation is Lebesgue measure with density
the positive part of `interpDeriv`. -/
theorem DiscretePath.muPos_eq_withDensity (X : DiscretePath d N) (i : Fin d) :
    X.toBVPathOn.muPos i =
      volume.withDensity
        (fun u => ENNReal.ofReal (max (X.interpDeriv u i) 0)) := by
  apply Measure.ext_of_Ioc
  intro a b hab
  change
    (X.toBVPathOn.stPos i).measure (Ioc a b) =
      volume.withDensity
        (fun u => ENNReal.ofReal (max (X.interpDeriv u i) 0)) (Ioc a b)
  rw [StieltjesFunction.measure_Ioc,
    MeasureTheory.withDensity_apply _ measurableSet_Ioc]
  change ENNReal.ofReal
    (jordanPos (N : ℝ) (fun t => X.interp t i) b -
      jordanPos (N : ℝ) (fun t => X.interp t i) a) =
    ∫⁻ u in Ioc a b, ENNReal.ofReal (max (X.interpDeriv u i) 0)
  rw [X.jordanPos_incr i hab.le,
    intervalIntegral.integral_of_le hab.le]
  have hint : IntegrableOn (fun u => max (X.interpDeriv u i) 0) (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp
      (X.interpDeriv_pos_intervalIntegrable i a b)
  exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun u => le_max_right _ _)

/-- The negative Stieltjes measure of the interpolation is Lebesgue measure with density
the negative part of `interpDeriv`. -/
theorem DiscretePath.muNeg_eq_withDensity (X : DiscretePath d N) (i : Fin d) :
    X.toBVPathOn.muNeg i =
      volume.withDensity
        (fun u => ENNReal.ofReal (max (-X.interpDeriv u i) 0)) := by
  apply Measure.ext_of_Ioc
  intro a b hab
  change
    (X.toBVPathOn.stNeg i).measure (Ioc a b) =
      volume.withDensity
        (fun u => ENNReal.ofReal (max (-X.interpDeriv u i) 0)) (Ioc a b)
  rw [StieltjesFunction.measure_Ioc,
    MeasureTheory.withDensity_apply _ measurableSet_Ioc]
  change ENNReal.ofReal
    (jordanNeg (N : ℝ) (fun t => X.interp t i) b -
      jordanNeg (N : ℝ) (fun t => X.interp t i) a) =
    ∫⁻ u in Ioc a b, ENNReal.ofReal (max (-X.interpDeriv u i) 0)
  rw [X.jordanNeg_incr i hab.le,
    intervalIntegral.integral_of_le hab.le]
  have hint : IntegrableOn (fun u => max (-X.interpDeriv u i) 0) (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp
      (X.interpDeriv_neg_intervalIntegrable i a b)
  exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun u => le_max_right _ _)

/-- Integration against the positive-minus-negative Stieltjes pair is ordinary integration
against the piecewise-constant interpolation derivative. -/
theorem DiscretePath.stieltjes_pair_integral (X : DiscretePath d N) (i : Fin d)
    {h : ℝ → ℝ} (hh : Continuous h) {s t : ℝ} (hst : s ≤ t) :
    (∫ u in Ioc s t, h u ∂(X.toBVPathOn.muPos i)) -
        ∫ u in Ioc s t, h u ∂(X.toBVPathOn.muNeg i)
      = ∫ u in s..t, h u * X.interpDeriv u i := by
  have hd : Measurable (fun u => X.interpDeriv u i) := X.interpDeriv_measurable i
  have hdp : Measurable
      (fun u => ENNReal.ofReal (max (X.interpDeriv u i) 0)) :=
    (hd.max measurable_const).ennreal_ofReal
  have hdn : Measurable
      (fun u => ENNReal.ofReal (max (-X.interpDeriv u i) 0)) :=
    (hd.neg.max measurable_const).ennreal_ofReal
  have htopP : ∀ᵐ u ∂volume.restrict (Ioc s t),
      ENNReal.ofReal (max (X.interpDeriv u i) 0) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have htopN : ∀ᵐ u ∂volume.restrict (Ioc s t),
      ENNReal.ofReal (max (-X.interpDeriv u i) 0) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [X.muPos_eq_withDensity i, X.muNeg_eq_withDensity i,
    setIntegral_withDensity_eq_setIntegral_toReal_smul
      hdp htopP h measurableSet_Ioc,
    setIntegral_withDensity_eq_setIntegral_toReal_smul
      hdn htopN h measurableSet_Ioc]
  simp only [ENNReal.toReal_ofReal (le_max_right _ _), smul_eq_mul]
  have hp : IntervalIntegrable
      (fun u => h u * max (X.interpDeriv u i) 0) volume s t := by
    simpa only [mul_comm] using
      (X.interpDeriv_pos_intervalIntegrable i s t).continuousOn_mul hh.continuousOn
  have hn : IntervalIntegrable
      (fun u => h u * max (-X.interpDeriv u i) 0) volume s t := by
    simpa only [mul_comm] using
      (X.interpDeriv_neg_intervalIntegrable i s t).continuousOn_mul hh.continuousOn
  calc
    (∫ u in Ioc s t, max (X.interpDeriv u i) 0 * h u) -
          ∫ u in Ioc s t, max (-X.interpDeriv u i) 0 * h u =
        (∫ u in s..t, h u * max (X.interpDeriv u i) 0) -
          ∫ u in s..t, h u * max (-X.interpDeriv u i) 0 := by
            rw [intervalIntegral.integral_of_le hst,
              intervalIntegral.integral_of_le hst]
            congr 1 <;> apply MeasureTheory.integral_congr_ae <;>
              filter_upwards [] with u <;> ring
    _ = ∫ u in s..t,
          (h u * max (X.interpDeriv u i) 0 -
            h u * max (-X.interpDeriv u i) 0) := by
          rw [intervalIntegral.integral_sub hp hn]
    _ = ∫ u in s..t, h u * X.interpDeriv u i := by
      apply intervalIntegral.integral_congr
      intro u _
      dsimp only
      by_cases hu : 0 ≤ X.interpDeriv u i
      · rw [max_eq_left hu, max_eq_right (neg_nonpos.mpr hu)]
        ring
      · have hu' : X.interpDeriv u i < 0 := lt_of_not_ge hu
        rw [max_eq_right hu'.le, max_eq_left (neg_nonneg.mpr hu'.le)]
        ring

/-- The reversed-word BV recursion agrees with the ordinary iterated-integral recursion on
every ordered interval. -/
theorem DiscretePath.sigBVRev_toBVPathOn (X : DiscretePath d N) (s : ℝ)
    (w : List (Fin d)) {t : ℝ} (hst : s ≤ t) :
    X.toBVPathOn.sigBVRev s w t = X.sigIntRev s w t := by
  induction w generalizing t with
  | nil =>
      simp [BVPathOn.sigBVRev, DiscretePath.sigIntRev]
  | cons i w ih =>
      simp only [BVPathOn.sigBVRev, DiscretePath.sigIntRev]
      calc
        (∫ u in Ioc s t, X.toBVPathOn.sigBVRev s w u ∂(X.toBVPathOn.muPos i)) -
              ∫ u in Ioc s t, X.toBVPathOn.sigBVRev s w u ∂(X.toBVPathOn.muNeg i) =
            ∫ u in s..t,
              X.toBVPathOn.sigBVRev s w u * X.interpDeriv u i :=
          X.stieltjes_pair_integral i
            (X.toBVPathOn.sigBVRev_continuous s w) hst
        _ = ∫ u in s..t, X.sigIntRev s w u * X.interpDeriv u i := by
          apply intervalIntegral.integral_congr
          intro u hu
          rw [uIcc_of_le hst] at hu
          dsimp only
          rw [ih hu.1]

/-- Welding theorem: the BV/Stieltjes signature of the interpolated path equals its
piecewise-linear derivative signature for all `s ≤ t` on the real line. -/
theorem DiscretePath.sigBV_toBVPathOn (X : DiscretePath d N) {s t : ℝ} (hst : s ≤ t)
    (w : FreeMonoid (Fin d)) :
    X.toBVPathOn.sigBV s t w = X.sigInt s t w := by
  unfold BVPathOn.sigBV DiscretePath.sigInt
  exact X.sigBVRev_toBVPathOn s (FreeMonoid.toList w).reverse hst

/-! ### F10-B4 ammunition: truncated sigBV functionals and piecewise-smooth paths -/

private def sigBVWordsLEEquiv (d M : ℕ) :
    {w : FreeMonoid (Fin d) // (FreeMonoid.toList w).length ≤ M} ≃
      (Σ k : Fin (M + 1), List.Vector (Fin d) k) where
  toFun w := ⟨⟨(FreeMonoid.toList w.1).length, Nat.lt_succ_of_le w.2⟩,
    ⟨FreeMonoid.toList w.1, rfl⟩⟩
  invFun p := ⟨p.2.1, by
    change p.2.1.length ≤ M
    have h1 := p.2.2
    have h2 := p.1.isLt
    omega⟩
  left_inv w := rfl
  right_inv := by
    rintro ⟨⟨k, hk⟩, ⟨v, hv⟩⟩
    have hv' : v.length = k := hv
    subst hv'
    rfl

private noncomputable local instance sigBVWordsLEFintype (d M : ℕ) :
    Fintype {w : FreeMonoid (Fin d) // (FreeMonoid.toList w).length ≤ M} :=
  Fintype.ofEquiv _ (sigBVWordsLEEquiv d M).symm

/-- Truncated two-parameter sigBV functional (mirror of `DiscretePath.sigIntTrunc`). -/
noncomputable def BVPathOn.sigBVTrunc {d : ℕ} (Y : BVPathOn d) (M : ℕ) (s t : ℝ) :
    TensorAlg d :=
  Finsupp.indicator
    ((@Finset.univ {w : FreeMonoid (Fin d) // (FreeMonoid.toList w).length ≤ M} _).map
      (Function.Embedding.subtype fun w => (FreeMonoid.toList w).length ≤ M))
    (fun w _ => Y.sigBV s t w)

@[simp] theorem BVPathOn.sigBVTrunc_apply {d : ℕ} (Y : BVPathOn d) (M : ℕ) (s t : ℝ)
    (w : FreeMonoid (Fin d)) :
    Y.sigBVTrunc M s t w
      = if (FreeMonoid.toList w).length ≤ M then Y.sigBV s t w else 0 := by
  classical
  rw [BVPathOn.sigBVTrunc, Finsupp.indicator_apply]
  by_cases hw : (FreeMonoid.toList w).length ≤ M
  · have hmem : w ∈
        ((@Finset.univ {v : FreeMonoid (Fin d) // (FreeMonoid.toList v).length ≤ M} _).map
          (Function.Embedding.subtype fun v => (FreeMonoid.toList v).length ≤ M)) :=
      Finset.mem_map.mpr ⟨⟨w, hw⟩, Finset.mem_univ _, rfl⟩
    simp [hw, hmem]
  · have hmem : w ∉
        ((@Finset.univ {v : FreeMonoid (Fin d) // (FreeMonoid.toList v).length ≤ M} _).map
          (Function.Embedding.subtype fun v => (FreeMonoid.toList v).length ≤ M)) := by
      intro hmem
      rcases Finset.mem_map.mp hmem with ⟨v, _, hv⟩
      exact hw (hv ▸ v.2)
    simp [hw, hmem]

@[simp] theorem BVPathOn.sigBVTrunc_empty {d : ℕ} (Y : BVPathOn d) (M : ℕ) (s t : ℝ) :
    Y.sigBVTrunc M s t 1 = 1 := by
  simp [BVPathOn.sigBVTrunc_apply]

theorem BVPathOn.sigBVTrunc_diagonal {d : ℕ} (Y : BVPathOn d) (M : ℕ) (a : ℝ) :
    Y.sigBVTrunc M a a = 1 := by
  classical
  ext w
  rw [BVPathOn.sigBVTrunc_apply]
  simp only [MonoidAlgebra.one_def, Finsupp.single_apply]
  by_cases hwM : (FreeMonoid.toList w).length ≤ M
  · rw [if_pos hwM]
    by_cases hw : w = 1
    · subst w
      simp
    · rw [Y.sigBV_same a w hw]
      have hw' : 1 ≠ w := fun h => hw h.symm
      simp [hw']
  · rw [if_neg hwM]
    have hw : w ≠ 1 := by
      intro hw
      subst w
      simp at hwM
    simp [Ne.symm hw]

/-- Piecewise-smooth (C^∞ on each closed piece) continuous BV path: the paper's
"(piecewise) smooth" class of Def 2.4 / the generator class of Def A.6.

Review notes (dual review 2026-07-29): smoothness is `ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)` —
NOT `⊤`, which in current Mathlib means `ω` (analytic) and would silently shrink the
class to piecewise-analytic (Fable review, MAJOR M1).  `Monotone τ` (not strict) admits
degenerate (subsingleton) pieces; these cover no ground and hide nothing — the endpoint
pins `τ 0 = 0`, `τ last = T` force full coverage of `[0, T]` (verified in review). -/
def BVPathOn.PiecewiseSmooth {d : ℕ} (Y : BVPathOn d) : Prop :=
  ∃ (n : ℕ) (τ : Fin (n + 1) → ℝ), Monotone τ ∧ τ 0 = 0 ∧ τ (Fin.last n) = Y.T ∧
    ∀ j : Fin n, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => Y.toFun t)
      (Set.Icc (τ j.castSucc) (τ j.succ))

/-- The PL interpolation is piecewise smooth (nodes as pieces; each piece affine). -/
theorem DiscretePath.toBVPathOn_piecewiseSmooth {d N : ℕ} (X : DiscretePath d N) :
    X.toBVPathOn.PiecewiseSmooth := by
  refine ⟨N, (fun j => ((j : ℕ) : ℝ)), ?_, ?_, ?_, ?_⟩
  · intro i j hij
    change ((i : ℕ) : ℝ) ≤ ((j : ℕ) : ℝ)
    exact_mod_cast hij
  · simp
  · rfl
  · intro j
    have hsmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun t : ℝ => fun i : Fin d =>
          X.pts j.castSucc i + (t - (j : ℕ)) * X.incr j i) := by
      apply contDiff_pi.2
      intro i
      exact contDiff_const.add ((contDiff_id.sub contDiff_const).mul contDiff_const)
    apply hsmooth.contDiffOn.congr
    intro t ht
    apply X.interp_eqOn_segment j
    simpa using ht

end LeanCode
