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

end LeanCode
