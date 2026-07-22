import LeanCode.Signature

/-!
# Rough-path layer, Part R1–R2

Piecewise-linear interpolation of discrete paths (the continuous-world scaffold) and the
genuine p-variation of Def A.4: a supremum over all finite increasing partitions, rather than
only the node partition.  The older `pVar` stand-in, if present elsewhere, is left untouched for
comparison lemmas.
-/

namespace LeanCode

open scoped BigOperators ENNReal NNReal

variable {d N : ℕ}

/-- **R1.** Piecewise-linear interpolation of a discrete path, node `k` placed at time `k : ℝ`.
Clamp-sum formula (no `if`/`⌊·⌋`, manifestly continuous):
`interp X t i = pts 0 i + ∑_{k<N} clamp(t − k) · (incr k i)` with
`clamp r = min 1 (max 0 r)`.  On `[k, k+1]` exactly the `k`-th summand varies linearly; outside
`[0, N]` the path is constant (clamped).  Intent (to be proved by later bridge lemmas, not
established here): constant tails contribute nothing to p-variation or signature, so nothing is
lost outside `[0, N]`; and node-at-integer-times is harmless since both quantities are invariant
under increasing reparametrisation. -/
noncomputable def DiscretePath.interp (X : DiscretePath d N) (t : ℝ) : Fin d → ℝ :=
  fun i => X.pts 0 i + ∑ k : Fin N, (min 1 (max 0 (t - (k : ℕ)))) * X.incr k i

theorem DiscretePath.interp_continuous (X : DiscretePath d N) : Continuous X.interp := by
  apply continuous_pi
  intro i
  simp only [DiscretePath.interp]
  apply Continuous.add continuous_const
  apply continuous_finsetSum
  intro k _
  exact (continuous_const.min (continuous_const.max (continuous_id.sub continuous_const))).mul
    continuous_const

/-- The interpolation passes through the nodes: `interp m = pts m` at integer times `m ≤ N`. -/
theorem DiscretePath.interp_node (X : DiscretePath d N) (m : Fin (N + 1)) :
    X.interp ((m : ℕ) : ℝ) = X.pts m := by
  classical
  funext i
  change X.pts 0 i + ∑ k : Fin N,
      min 1 (max 0 (((m : ℕ) : ℝ) - (k : ℕ))) * X.incr k i = X.pts m i
  have hcoeff : ∀ k : Fin N,
      min 1 (max 0 (((m : ℕ) : ℝ) - (k : ℕ))) =
        if (k : ℕ) < (m : ℕ) then 1 else 0 := by
    intro k
    by_cases hkm : (k : ℕ) < (m : ℕ)
    · have hcast : ((k : ℕ) : ℝ) + 1 ≤ ((m : ℕ) : ℝ) := by
        exact_mod_cast (show (k : ℕ) + 1 ≤ (m : ℕ) by omega)
      have hsub : (1 : ℝ) ≤ ((m : ℕ) : ℝ) - (k : ℕ) := by linarith
      have hnonneg : (0 : ℝ) ≤ ((m : ℕ) : ℝ) - (k : ℕ) := le_trans (by norm_num) hsub
      rw [if_pos hkm, max_eq_right hnonneg, min_eq_left hsub]
    · have hcast : ((m : ℕ) : ℝ) ≤ ((k : ℕ) : ℝ) := by
        exact_mod_cast (Nat.le_of_not_gt hkm)
      have hsub : ((m : ℕ) : ℝ) - (k : ℕ) ≤ 0 := sub_nonpos.mpr hcast
      rw [if_neg hkm, max_eq_left hsub]
      norm_num
  rw [Finset.sum_congr rfl (fun k _ => by rw [hcoeff k])]
  let q : ℕ → ℝ := fun j => X.pts ⟨min j (m : ℕ), by omega⟩ i
  have hincr : ∀ k : Fin N,
      (if (k : ℕ) < (m : ℕ) then 1 else 0) * X.incr k i = q (↑k + 1) - q ↑k := by
    intro k
    by_cases hkm : (k : ℕ) < (m : ℕ)
    · have h1 : q ((k : ℕ) + 1) = X.pts k.succ i := by
        show X.pts _ i = _
        congr 1
        exact Fin.ext (by simp [Nat.min_eq_left (show (k : ℕ) + 1 ≤ (m : ℕ) by omega)])
      have h0 : q (k : ℕ) = X.pts k.castSucc i := by
        show X.pts _ i = _
        congr 1
        exact Fin.ext (by simp [Nat.min_eq_left (Nat.le_of_lt hkm)])
      rw [if_pos hkm, one_mul, h1, h0]
      rfl
    · have hmk : (m : ℕ) ≤ (k : ℕ) := Nat.le_of_not_gt hkm
      have h1 : q ((k : ℕ) + 1) = X.pts m i := by
        show X.pts _ i = _
        congr 1
        exact Fin.ext (by simp [Nat.min_eq_right (by omega : (m : ℕ) ≤ (k : ℕ) + 1)])
      have h0 : q (k : ℕ) = X.pts m i := by
        show X.pts _ i = _
        congr 1
        exact Fin.ext (by simp [Nat.min_eq_right hmk])
      rw [if_neg hkm, zero_mul, h1, h0, sub_self]
  rw [Finset.sum_congr rfl (fun k _ => hincr k),
    Fin.sum_univ_eq_sum_range (fun k => q (k + 1) - q k) N,
    Finset.sum_range_sub q N]
  have hqN : q N = X.pts m i := by
    simp only [q, Nat.min_eq_right (by omega : (m : ℕ) ≤ N)]
  have hq0 : q 0 = X.pts 0 i := by
    simp only [q, Nat.zero_min]
    congr 1
  rw [hqN, hq0]
  ring

variable {α : Type*} [LinearOrder α] {E : Type*} [PseudoEMetricSpace E]

/-- **R2 (Def A.4, raw supremum).** The `p`-th variation sum of `f` on `s`: supremum over all
finite increasing sequences in `s` of `∑ edist(f uᵢ₊₁, f uᵢ)^p` (the paper takes the supremum
over partitions of the interval; monotone sequences encode partitions faithfully since repeated
points contribute `0^p = 0` for `p > 0`).  This mirrors `eVariationOn`, the case `p = 1`.
**Intended for `1 ≤ p`** (the paper's standing assumption).  For `0 < p < 1` it is still the
extended-valued p-variation (infinite on nonconstant continuous paths); for `p ≤ 0` the rpow
conventions produce junk values (`p = 0`: `∞`; `p < 0`: `∞` from any repeated point) — callers
must supply `1 ≤ p` in downstream lemmas.  On `Fin d → ℝ` the Pi `edist` is the `ℓ∞` norm, one
valid instance of the paper's "any norm on ℝ^d". -/
noncomputable def pVarSum (p : ℝ) (f : α → E) (s : Set α) : ℝ≥0∞ :=
  ⨆ q : ℕ × { u : ℕ → α // Monotone u ∧ ∀ i, u i ∈ s },
    ∑ i ∈ Finset.range q.1, edist (f (q.2.1 (i + 1))) (f (q.2.1 i)) ^ p

/-- **R2 (Def A.4).** The p-variation seminorm `‖f‖_{p,s} = (pVarSum)^{1/p}`.  The paper puts
the `1/p`-th power inside the supremum; for `p > 0` the map `x ↦ x^{1/p}` is an order
**isomorphism** of `[0,∞]` and hence preserves suprema, so the two formulations agree (mere
monotonicity would not suffice; to be recorded as a lemma if a downstream proof needs the
paper's literal inside-the-sup form). -/
noncomputable def pVariationOn (p : ℝ) (f : α → E) (s : Set α) : ℝ≥0∞ :=
  pVarSum p f s ^ p⁻¹

/-- `p = 1` recovers Mathlib's `eVariationOn` (our Def A.4 extends the library). -/
theorem pVarSum_one (f : α → E) (s : Set α) : pVarSum 1 f s = eVariationOn f s := by
  unfold pVarSum eVariationOn
  simp only [ENNReal.rpow_one]

theorem pVariationOn_one (f : α → E) (s : Set α) : pVariationOn 1 f s = eVariationOn f s := by
  rw [pVariationOn, pVarSum_one]
  simp

/-- Any single admissible partition sum is dominated by the supremum. -/
theorem sum_le_pVarSum (p : ℝ) (f : α → E) {s : Set α} {u : ℕ → α}
    (hu : Monotone u) (us : ∀ i, u i ∈ s) (n : ℕ) :
    ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) ^ p ≤ pVarSum p f s := by
  exact le_iSup_of_le ⟨n, u, hu, us⟩ le_rfl

theorem pVarSum_mono_set (p : ℝ) (f : α → E) {s t : Set α} (hst : s ⊆ t) :
    pVarSum p f s ≤ pVarSum p f t := by
  unfold pVarSum
  apply iSup_le
  rintro ⟨n, u, hu, us⟩
  exact le_iSup_of_le ⟨n, u, hu, fun i => hst (us i)⟩ le_rfl

/-- **R3 (Def A.5).** The space `C^{p-var}` of continuous paths of finite p-variation on `s`
(paper: `C^{p-var}([0,T]; ℝ^d)`; here for a general ordered-topological domain and
pseudo-emetric target, specialized to `ℝ → (Fin d → ℝ)` downstream).  Membership depends only
on the restriction of `f` to `s`, so this faithfully stands in for paths defined on `[0,T]`.
As with `pVarSum`, intended for `1 ≤ p`: at `p ≤ 0` the rpow junk values make the finiteness
condition trivially true, collapsing the set to "all `ContinuousOn` functions". -/
def CpVarOn {α : Type*} [LinearOrder α] [TopologicalSpace α] {E : Type*} [PseudoEMetricSpace E]
    (p : ℝ) (s : Set α) : Set (α → E) :=
  {f | ContinuousOn f s ∧ pVariationOn p f s ≠ ∞}

/-- On the segment `[k, k+1]` the interpolation is the affine map `t ↦ pts k + (t−k) • incr k`. -/
theorem DiscretePath.interp_eqOn_segment (X : DiscretePath d N) (k : Fin N) :
    Set.EqOn X.interp (fun t => fun i => X.pts k.castSucc i + (t - (k : ℕ)) * X.incr k i)
      (Set.Icc ((k : ℕ) : ℝ) (((k : ℕ) : ℝ) + 1)) := by
  classical
  intro t ht
  funext i
  change X.pts 0 i + ∑ j : Fin N,
      min 1 (max 0 (t - (j : ℕ))) * X.incr j i =
        X.pts k.castSucc i + (t - (k : ℕ)) * X.incr k i
  have ht0 : ((k : ℕ) : ℝ) ≤ t := ht.1
  have ht1 : t ≤ ((k : ℕ) : ℝ) + 1 := ht.2
  have hcoeff : ∀ j : Fin N,
      min 1 (max 0 (t - (j : ℕ))) =
        if (j : ℕ) < (k : ℕ) then 1 else if (j : ℕ) = (k : ℕ) then t - (k : ℕ) else 0 := by
    intro j
    by_cases hjk : (j : ℕ) < (k : ℕ)
    · have hsub : (1 : ℝ) ≤ t - (j : ℕ) := by
        have : ((j : ℕ) : ℝ) + 1 ≤ ((k : ℕ) : ℝ) := by exact_mod_cast (by omega)
        linarith
      rw [if_pos hjk, max_eq_right (by linarith), min_eq_left hsub]
    · have hkj : (k : ℕ) ≤ (j : ℕ) := Nat.le_of_not_gt hjk
      by_cases hjeq : (j : ℕ) = (k : ℕ)
      · have hjr : ((j : ℕ) : ℝ) = ((k : ℕ) : ℝ) := by exact_mod_cast hjeq
        rw [if_neg hjk, if_pos hjeq, hjr, max_eq_right (by linarith)]
        exact min_eq_right (by linarith)
      · have hlt : (k : ℕ) + 1 ≤ (j : ℕ) := by omega
        have hsub : t - (j : ℕ) ≤ 0 := by
          have : ((k : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hlt
          linarith
        rw [if_neg hjk, if_neg hjeq, max_eq_left hsub]
        norm_num
  rw [Finset.sum_congr rfl (fun j _ => by rw [hcoeff j])]
  let q : ℕ → ℝ := fun n => if h : n ≤ (k : ℕ) then X.pts ⟨n, by omega⟩ i
    else X.pts k.castSucc i + (t - (k : ℕ)) * X.incr k i
  have hincr : ∀ j : Fin N,
      (if (j : ℕ) < (k : ℕ) then 1 else if (j : ℕ) = (k : ℕ) then t - (k : ℕ) else 0)
          * X.incr j i = q (↑j + 1) - q ↑j := by
    intro j
    by_cases hjk : (j : ℕ) < (k : ℕ)
    · have hj1 : (j : ℕ) + 1 ≤ (k : ℕ) := by omega
      rw [if_pos hjk]
      simp only [q, dif_pos hj1, dif_pos (Nat.le_of_lt hjk), one_mul]
      change X.incr j i = X.pts j.succ i - X.pts j.castSucc i
      rfl
    · have hkj : (k : ℕ) ≤ (j : ℕ) := Nat.le_of_not_gt hjk
      by_cases hjeq : (j : ℕ) = (k : ℕ)
      · have hj : j = k := Fin.ext hjeq
        subst hj
        rw [if_neg (Nat.lt_irrefl _), if_pos rfl]
        simp only [q, dif_neg (by omega : ¬ (j : ℕ) + 1 ≤ (j : ℕ)), dif_pos le_rfl]
        have hjc : (⟨(j : ℕ), by omega⟩ : Fin (N + 1)) = j.castSucc := by ext; simp
        rw [hjc]
        ring
      · have hlt : (k : ℕ) + 1 ≤ (j : ℕ) := by omega
        rw [if_neg hjk, if_neg hjeq]
        simp only [q, dif_neg (by omega : ¬ (j : ℕ) ≤ (k : ℕ)),
          dif_neg (by omega : ¬ (j : ℕ) + 1 ≤ (k : ℕ)), zero_mul, sub_self]
  rw [Finset.sum_congr rfl (fun j _ => hincr j),
    Fin.sum_univ_eq_sum_range (fun j => q (j + 1) - q j) N,
    Finset.sum_range_sub q N]
  simp only [q, dif_pos (Nat.zero_le (k : ℕ)),
    dif_neg (by exact Nat.not_le_of_lt k.isLt)]
  have h00 : (⟨0, by omega⟩ : Fin (N + 1)) = 0 := by ext; simp
  rw [h00]
  ring

/-- 1-variation of the interpolation on one segment = distance between its endpoints. -/
theorem DiscretePath.eVariationOn_interp_segment (X : DiscretePath d N) (k : Fin N) :
    eVariationOn X.interp (Set.Icc ((k : ℕ) : ℝ) (((k : ℕ) : ℝ) + 1))
      = edist (X.pts k.castSucc) (X.pts k.succ) := by
  let v : Fin d → ℝ := X.incr k
  let g : ℝ → Fin d → ℝ := fun r => X.pts k.castSucc + r • v
  let h : ℝ → ℝ := fun t => t - (k : ℕ)
  have hg : LipschitzWith ‖v‖₊ g := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    have hsub : g a - g b = (a - b) • v := by
      ext i
      simp only [g, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
      ring
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, coe_nnnorm, Real.dist_eq]
    exact (mul_comm _ _).le
  have hhmono : MonotoneOn h Set.univ := by
    intro a _ b _ hab
    dsimp [h]
    linarith
  have hhvar : eVariationOn h (Set.Icc ((k : ℕ) : ℝ) (((k : ℕ) : ℝ) + 1)) ≤ 1 := by
    simpa [h] using
      (MonotoneOn.eVariationOn_le hhmono (a := ((k : ℕ) : ℝ))
        (b := ((k : ℕ) : ℝ) + 1) (Set.mem_univ _) (Set.mem_univ _))
  have heq : Set.EqOn X.interp (g ∘ h)
      (Set.Icc ((k : ℕ) : ℝ) (((k : ℕ) : ℝ) + 1)) := by
    intro t ht
    rw [X.interp_eqOn_segment k ht]
    funext i
    simp [g, h, v, Pi.smul_apply, smul_eq_mul]
  apply le_antisymm
  · rw [eVariationOn.congr heq]
    calc
      eVariationOn (g ∘ h) (Set.Icc ((k : ℕ) : ℝ) (((k : ℕ) : ℝ) + 1)) ≤
          (‖v‖₊ : ℝ≥0∞) * eVariationOn h (Set.Icc ((k : ℕ) : ℝ) (((k : ℕ) : ℝ) + 1)) :=
        hg.lipschitzOnWith.comp_eVariationOn_le (Set.mapsTo_univ _ _)
      _ ≤ (‖v‖₊ : ℝ≥0∞) * 1 := mul_le_mul_left' hhvar _
      _ = edist (X.pts k.castSucc) (X.pts k.succ) := by
        rw [mul_one, edist_eq_enorm_sub]
        have hv : X.pts k.castSucc - X.pts k.succ = -v := by
          funext i
          have : X.incr k i = X.pts k.succ i - X.pts k.castSucc i := rfl
          simp only [v, Pi.neg_apply, Pi.sub_apply, this]
          ring
        rw [hv, enorm_neg, enorm_eq_nnnorm]
  · have e1 : X.interp ((k : ℕ) : ℝ) = X.pts k.castSucc := by simpa using X.interp_node k.castSucc
    have e2 : X.interp (((k : ℕ) : ℝ) + 1) = X.pts k.succ := by
      have h := X.interp_node k.succ
      rw [Fin.val_succ] at h
      push_cast at h
      simpa using h
    rw [← e1, ← e2]
    exact eVariationOn.edist_le X.interp ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩

/-- **R3 bridge (Remark A.3, quantitative).** The genuine 1-variation of the PL interpolation on
`[0, N]` is the sum of the node distances (norm-agnostic form; with the Pi `edist` this is
`∑ ‖ΔX_k‖_∞`). -/
theorem DiscretePath.eVariationOn_interp (X : DiscretePath d N) :
    eVariationOn X.interp (Set.Icc (0 : ℝ) (N : ℕ))
      = ∑ k : Fin N, edist (X.pts k.castSucc) (X.pts k.succ) := by
  have hrw : (∑ k : Fin N, edist (X.pts k.castSucc) (X.pts k.succ))
      = ∑ k : Fin N, eVariationOn X.interp (Set.Icc ((k : ℕ) : ℝ) (((k : ℕ) : ℝ) + 1)) :=
    Finset.sum_congr rfl (fun k _ => (X.eVariationOn_interp_segment k).symm)
  rw [hrw, Fin.sum_univ_eq_sum_range
    (fun n => eVariationOn X.interp (Set.Icc (n : ℝ) ((n : ℝ) + 1))) N]
  have hsum2 := (eVariationOn.sum' X.interp (I := fun n : ℕ => (n : ℝ)) (by
    intro a b hab
    exact Nat.cast_le.mpr hab) (n := N)).symm
  simpa using hsum2

/-- **R3 (Remark A.3, PL instance).** The PL interpolation of a discrete path lies in
`C^{1-var}([0,N]; ℝ^d)`.  This is the piecewise-linear *instance* of Remark A.3 ("all continuous
piecewise smooth paths lie in `C^{1-var}`") — the only instance the discrete route needs; the
general piecewise-smooth statement is not formalized. -/
theorem DiscretePath.interp_mem_CpVarOn_one (X : DiscretePath d N) :
    X.interp ∈ CpVarOn 1 (Set.Icc (0 : ℝ) (N : ℕ)) := by
  refine ⟨X.interp_continuous.continuousOn, ?_⟩
  rw [pVariationOn_one, X.eVariationOn_interp]
  exact (ENNReal.sum_lt_top.mpr fun _ _ => edist_lt_top _ _).ne

/-- Comparison with the discrete `ℓ¹` total variation: the (ℓ∞-edist) 1-variation of the
interpolation is at most `totalVar` (equality iff every increment has at most one nonzero
coordinate — e.g. axis-aligned or constant paths in any `d`, and all paths when `d = 1`;
in general strict for `d ≥ 2`.  The paper's "any norm" makes the class, not the value,
norm-independent). -/
theorem DiscretePath.eVariationOn_interp_le_totalVar (X : DiscretePath d N) :
    eVariationOn X.interp (Set.Icc (0 : ℝ) (N : ℕ)) ≤ ENNReal.ofReal (totalVar X) := by
  rw [X.eVariationOn_interp]
  calc
    (∑ k : Fin N, edist (X.pts k.castSucc) (X.pts k.succ)) ≤
        ∑ k : Fin N, ENNReal.ofReal (∑ i : Fin d, |X.incr k i|) := by
      apply Finset.sum_le_sum
      intro k _
      apply edist_pi_le_iff.mpr
      intro i
      rw [edist_dist, Real.dist_eq]
      apply ENNReal.ofReal_le_ofReal
      rw [abs_sub_comm]
      exact Finset.single_le_sum (fun j _ => abs_nonneg (X.incr k j)) (Finset.mem_univ i)
    _ = ENNReal.ofReal (∑ k : Fin N, ∑ i : Fin d, |X.incr k i|) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      intro k _
      exact Finset.sum_nonneg fun i _ => abs_nonneg (X.incr k i)
    _ = ENNReal.ofReal (totalVar X) := rfl

end LeanCode

namespace LeanCode

open scoped BigOperators

variable {d N : ℕ}

/-- **R4.** Almost-everywhere derivative of the PL interpolation: the piecewise-constant
function equal to `incr k` on `[k, k+1)` and `0` outside `[0, N)`.  **Intended** as the a.e.
`dX/du` of `interp` (constant slope on each segment, `0` on the constant tails) — the
`HasDerivAt` link to `interp` is formalized by `interp_hasDerivAt`, with the derivative-function
side recorded by `interpDeriv_eq_on_segment`.  The node set is
Lebesgue-null so any endpoint convention is equivalent for integration purposes. -/
noncomputable def DiscretePath.interpDeriv (X : DiscretePath d N) (u : ℝ) : Fin d → ℝ :=
  fun i => ∑ k : Fin N, if ((k : ℕ) : ℝ) ≤ u ∧ u < ((k : ℕ) : ℝ) + 1 then X.incr k i else 0

/-- Each coordinate of `interpDeriv` is interval-integrable on any `[a, b]`
(finite sum of indicators of intervals times constants). -/
theorem DiscretePath.interpDeriv_intervalIntegrable (X : DiscretePath d N) (i : Fin d)
    (a b : ℝ) : IntervalIntegrable (fun u => X.interpDeriv u i) MeasureTheory.volume a b := by
  classical
  apply MeasureTheory.Integrable.intervalIntegrable
  apply MeasureTheory.integrable_finsetSum Finset.univ
  intro k _
  have hk : MeasureTheory.IntegrableOn (fun _ : ℝ => X.incr k i)
      (Set.Ico (((k : ℕ) : ℝ)) (((k : ℕ) : ℝ) + 1)) MeasureTheory.volume :=
    MeasureTheory.integrableOn_const measure_Ico_lt_top.ne
  apply (hk.integrable_indicator measurableSet_Ico).congr
  filter_upwards [] with u
  simp only [Set.indicator_apply, Set.mem_Ico]

/-- Auxiliary recursion for the integral signature, on the REVERSED word: the head of the
list is the OUTERMOST (last) letter of the word.  `sigIntRev X s [] t = 1` and
`sigIntRev X s (i :: w) t = ∫ u in s..t, sigIntRev X s w u * interpDeriv X u i`. -/
noncomputable def DiscretePath.sigIntRev (X : DiscretePath d N) (s : ℝ) :
    List (Fin d) → ℝ → ℝ
  | [], _ => 1
  | i :: w, t => ∫ u in s..t, X.sigIntRev s w u * X.interpDeriv u i

/-- **R4 (Def 2.4, two-parameter integral signature of the PL path).** `sigInt X s t w` is the
**candidate** iterated (Stieltjes) integral coefficient ⟨w, X_{s,t}⟩ of the PL interpolation,
defined by the paper's word recursion (Ex A.3(2)) against the **intended** a.e. derivative
`interpDeriv`.  Two-parameter in `(s, t)` as in Def 2.4.  The machine-checked identification
with `interp`'s signature now has the derivative bridge `interp_hasDerivAt` and the inductive
integrability result `sigIntRev_intervalIntegrable`; level 1 is recorded by `sigInt_single`.

For `s ≤ t` in `[0, N]` this is Def 2.4's object (classical evaluation of Stieltjes integrals
for a piecewise-C¹ integrator).  For `t < s` the signed `intervalIntegral` yields the
backward-orientation (Chen) extension, and outside `[0, N]` the constant-tail extension —
conservative extensions beyond the quoted definition, not paper content.  General BV/Stieltjes
integration is deliberately not formalized here, and the identification with the algebraic
engine `sigFull` is left to R6. -/
noncomputable def DiscretePath.sigInt (X : DiscretePath d N) (s t : ℝ)
    (w : FreeMonoid (Fin d)) : ℝ :=
  X.sigIntRev s (FreeMonoid.toList w).reverse t

@[simp] theorem DiscretePath.sigInt_nil (X : DiscretePath d N) (s t : ℝ) :
    X.sigInt s t 1 = 1 := by
  simp [DiscretePath.sigInt, DiscretePath.sigIntRev]

/-- **The defining recursion in paper form (Ex A.3(2)):** appending a letter integrates the
previous coefficient against `dX^i`. -/
theorem DiscretePath.sigInt_snoc (X : DiscretePath d N) (s t : ℝ)
    (w : FreeMonoid (Fin d)) (i : Fin d) :
    X.sigInt s t (w * FreeMonoid.of i)
      = ∫ u in s..t, X.sigInt s u w * X.interpDeriv u i := by
  simp [DiscretePath.sigInt, DiscretePath.sigIntRev, FreeMonoid.toList_mul,
    FreeMonoid.toList_of, List.reverse_append]

/-- Integrating the a.e. derivative over `[0, N]` recovers the total increment
(fundamental-theorem sanity check at level 1). -/
theorem DiscretePath.integral_interpDeriv (X : DiscretePath d N) (i : Fin d) :
    ∫ u in (0 : ℝ)..((N : ℕ) : ℝ), X.interpDeriv u i
      = X.pts (Fin.last N) i - X.pts 0 i := by
  classical
  have hinterp (k : Fin N) {u : ℝ} (hu0 : ((k : ℕ) : ℝ) < u)
      (hu1 : u < ((k : ℕ) : ℝ) + 1) : X.interpDeriv u i = X.incr k i := by
    rw [DiscretePath.interpDeriv, Finset.sum_eq_single k]
    · rw [if_pos ⟨hu0.le, hu1⟩]
    · intro j _ hjk
      rw [if_neg]
      intro hj
      have hjkne : (j : ℕ) ≠ (k : ℕ) := by
        intro h
        exact hjk (Fin.ext h)
      by_cases hjlt : (j : ℕ) < (k : ℕ)
      · have hcast : ((j : ℕ) : ℝ) + 1 ≤ ((k : ℕ) : ℝ) := by
          exact_mod_cast (show (j : ℕ) + 1 ≤ (k : ℕ) by omega)
        linarith
      · have hcast : ((k : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by
          exact_mod_cast (show (k : ℕ) + 1 ≤ (j : ℕ) by omega)
        linarith
    · simp
  have hsegment (k : Fin N) :
      ∫ u in ((k : ℕ) : ℝ)..((k : ℕ) : ℝ) + 1, X.interpDeriv u i = X.incr k i := by
    calc
      ∫ u in ((k : ℕ) : ℝ)..((k : ℕ) : ℝ) + 1, X.interpDeriv u i =
          ∫ _u in ((k : ℕ) : ℝ)..((k : ℕ) : ℝ) + 1, X.incr k i := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume
          (((k : ℕ) : ℝ) + 1)] with u huend
        intro hu
        have hkorder : ((k : ℕ) : ℝ) ≤ ((k : ℕ) : ℝ) + 1 := by linarith
        rw [Set.uIoc_of_le hkorder] at hu
        apply hinterp k hu.1
        exact lt_of_le_of_ne hu.2 huend
      _ = X.incr k i := by simp
  have hadj := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun u => X.interpDeriv u i) (μ := MeasureTheory.volume)
    (a := fun k : ℕ => (k : ℝ)) (n := N)
    (fun k hk => X.interpDeriv_intervalIntegrable i (k : ℝ) ((k + 1 : ℕ) : ℝ))
  calc
    ∫ u in (0 : ℝ)..((N : ℕ) : ℝ), X.interpDeriv u i =
        ∑ k ∈ Finset.range N,
          ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), X.interpDeriv u i := by
      simpa using hadj.symm
    _ = ∑ k ∈ Finset.range N,
        (let q : ℕ → ℝ := fun j => if h : j ≤ N then X.pts ⟨j, by omega⟩ i else 0
         q (k + 1) - q k) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hkN : k < N := Finset.mem_range.mp hk
      have hk1 : k + 1 ≤ N := hkN
      have hk0 : k ≤ N := hkN.le
      rw [show ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), X.interpDeriv u i =
          X.incr (⟨k, hkN⟩ : Fin N) i by
        simpa only [Nat.cast_add, Nat.cast_one] using hsegment ⟨k, hkN⟩]
      change X.pts (⟨k, hkN⟩ : Fin N).succ i - X.pts (⟨k, hkN⟩ : Fin N).castSucc i =
        (if h : k + 1 ≤ N then X.pts ⟨k + 1, by omega⟩ i else 0) -
          (if h : k ≤ N then X.pts ⟨k, by omega⟩ i else 0)
      simp only [dif_pos hk1, dif_pos hk0]
      congr 2
    _ = X.pts (Fin.last N) i - X.pts 0 i := by
      let q : ℕ → ℝ := fun k => if h : k ≤ N then X.pts ⟨k, by omega⟩ i else 0
      change (∑ k ∈ Finset.range N, (q (k + 1) - q k)) = _
      rw [Finset.sum_range_sub]
      have hqN : q N = X.pts (Fin.last N) i := by
        simp only [q, dif_pos (le_refl N)]
        congr 1
      have hq0 : q 0 = X.pts 0 i := by
        simp only [q, dif_pos (Nat.zero_le N)]
        congr 1
      rw [hqN, hq0]

/-- **Level-1 integral signature = total increment** (matches the algebraic engine's
`sig_baseCase_full`; the general identification `sigInt = sigFull` is R6, not claimed here). -/
theorem DiscretePath.sigInt_single (X : DiscretePath d N) (i : Fin d) :
    X.sigInt 0 ((N : ℕ) : ℝ) (FreeMonoid.of i)
      = X.pts (Fin.last N) i - X.pts 0 i := by
  rw [show FreeMonoid.of i = 1 * FreeMonoid.of i by simp, X.sigInt_snoc]
  simp only [X.sigInt_nil, one_mul]
  exact X.integral_interpDeriv i

end LeanCode

namespace LeanCode

open scoped BigOperators

variable {d N : ℕ}

/-- **R6-pre-a (derivative bridge).** On the open segment `(k, k+1)` the interpolation has
derivative `incr k` in each coordinate: `interpDeriv` really is the derivative of `interp`
away from the (null) node set. -/
theorem DiscretePath.interp_hasDerivAt (X : DiscretePath d N) (k : Fin N) (i : Fin d)
    {t : ℝ} (ht : t ∈ Set.Ioo ((k : ℕ) : ℝ) (((k : ℕ) : ℝ) + 1)) :
    HasDerivAt (fun u => X.interp u i) (X.incr k i) t := by
  let g : ℝ → ℝ := fun u => X.pts k.castSucc i +
    (u - ((k : ℕ) : ℝ)) * X.incr k i
  have hg : HasDerivAt g (X.incr k i) t := by
    simpa [g] using (((hasDerivAt_id t).sub_const (((k : ℕ) : ℝ))).mul_const
      (X.incr k i)).const_add (X.pts k.castSucc i)
  have hmem : Set.Ioo ((k : ℕ) : ℝ) (((k : ℕ) : ℝ) + 1) ∈ nhds t :=
    isOpen_Ioo.mem_nhds ht
  have hev : (fun u => X.interp u i) =ᶠ[nhds t] g :=
    Filter.eventuallyEq_of_mem hmem (fun u hu => by
      have h := X.interp_eqOn_segment k (Set.Ioo_subset_Icc_self hu)
      exact congrFun h i)
  exact hg.congr_of_eventuallyEq hev

/-- On the open segment interiors, `interpDeriv` agrees with the value provided by
`interp_hasDerivAt` (link stated on the derivative-function side). -/
theorem DiscretePath.interpDeriv_eq_on_segment (X : DiscretePath d N) (k : Fin N) (i : Fin d)
    {t : ℝ} (ht : t ∈ Set.Ioo ((k : ℕ) : ℝ) (((k : ℕ) : ℝ) + 1)) :
    X.interpDeriv t i = X.incr k i := by
  classical
  rcases ht with ⟨ht0, ht1⟩
  rw [DiscretePath.interpDeriv, Finset.sum_eq_single k]
  · rw [if_pos ⟨ht0.le, ht1⟩]
  · intro j _ hjk
    rw [if_neg]
    intro hj
    have hjkne : (j : ℕ) ≠ (k : ℕ) := by
      intro h
      exact hjk (Fin.ext h)
    by_cases hjlt : (j : ℕ) < (k : ℕ)
    · have hcast : ((j : ℕ) : ℝ) + 1 ≤ ((k : ℕ) : ℝ) := by
        exact_mod_cast (show (j : ℕ) + 1 ≤ (k : ℕ) by omega)
      exact (not_lt_of_ge (le_trans hcast ht0.le)) hj.2
    · have hcast : ((k : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by
        exact_mod_cast (show (k : ℕ) + 1 ≤ (j : ℕ) by omega)
      exact (not_lt_of_ge (le_trans hcast hj.1)) ht1
  · simp

/-- **R6-pre-b1 (continuity, by induction on the word).** Each `sigIntRev` coefficient is a
continuous function of the endpoint. -/
theorem DiscretePath.sigIntRev_continuous (X : DiscretePath d N) (s : ℝ) (w : List (Fin d)) :
    Continuous (X.sigIntRev s w) := by
  induction w with
  | nil => exact continuous_const
  | cons i w ih =>
      have hint : ∀ a b : ℝ, IntervalIntegrable
          (fun u => X.sigIntRev s w u * X.interpDeriv u i) MeasureTheory.volume a b :=
        fun a b => (X.interpDeriv_intervalIntegrable i a b).continuousOn_mul ih.continuousOn
      simpa [DiscretePath.sigIntRev] using intervalIntegral.continuous_primitive hint s

/-- **R6-pre-b2 (level-n integrand integrability).** The integrand of the `sigInt` recursion is
interval-integrable at every level — Bochner's junk-0 default is never triggered, so `sigInt`
denotes the genuine iterated integral at every word. -/
theorem DiscretePath.sigIntRev_intervalIntegrable (X : DiscretePath d N) (s : ℝ)
    (w : List (Fin d)) (i : Fin d) (a b : ℝ) :
    IntervalIntegrable (fun u => X.sigIntRev s w u * X.interpDeriv u i)
      MeasureTheory.volume a b := by
  exact (X.interpDeriv_intervalIntegrable i a b).continuousOn_mul
    (X.sigIntRev_continuous s w).continuousOn

end LeanCode
