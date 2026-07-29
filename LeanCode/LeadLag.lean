import Mathlib
import LeanCode.WordTensor
import LeanCode.Signature

/-!
# Phase C (path transforms) — time augmentation, Hoff lead-lag, finite sums

**Definition layer of Phase C** (see `PHASE_C.md`). This file lands the *definitions* and their
easy lemmas, plus the provable theorems (T2 Hoff-integral = delayed sum, T3 `S_H = S_X − ½Q −
Adj`). The mesh→0 stochastic recovery step (Thm 2.10's limit, delayed sum → Itô) is an
**external citation boundary** ([FHL16] Thm 5.1), NOT a Lean axiom — Phase D ruling 2026-07-29,
rationale in `PHASE_D.md` §4 (thesis docs repo root, one level above this Lean project).
All statements here were vetted with an independent Codex (gpt-5.6-sol/max) review.

* `timeAugAt` / `timeAug` — Def 2.2 (add-time), at given times `τ` (uniform version wraps it).
* `incrN` — increment as a total `ℕ`-indexed function (`0` past the end), so `k+1`/`k+2` sums
  need no `Fin` arithmetic or `clamp`.
* `quadCov` / `adjacentCov` / `leftSum` — the finite sums `Q^{ij}`, `Adj^{ij}`, and the plain
  left-point sum used to state T3 and to contrast with the Hoff **delayed** sum.
-/

namespace LeanCode

open scoped BigOperators

variable {d N : ℕ}

/-- **Def 2.2 (add-time), at prescribed times `τ`.** Prepend a time coordinate `τ k` at node `k`.
Uses the *actual* times `τ` (not `k/N`): once time is a path coordinate, replacing `t_k` by `k/N`
changes the geometric trajectory in time–state space (Codex review), so the general version takes
`τ` and the uniform grid is just a wrapper. -/
def timeAugAt (τ : Fin (N + 1) → ℝ) (X : DiscretePath d N) : DiscretePath (d + 1) N where
  pts := fun k => Fin.cons (τ k) (X.pts k)

/-- Uniform time grid `τ_k = k / N` as a wrapper around `timeAugAt`. -/
noncomputable def timeAug (X : DiscretePath d N) : DiscretePath (d + 1) N :=
  timeAugAt (fun k => (k : ℝ) / N) X

/-- Increment of segment `k` as a total function of `k : ℕ` (`0` once `k ≥ N`), so adjacent /
delayed sums over `k+1`, `k+2` need no `Fin` bounds juggling. -/
def DiscretePath.incrN (X : DiscretePath d N) (k : ℕ) (i : Fin d) : ℝ :=
  if h : k < N then X.incr ⟨k, h⟩ i else 0

/-- **Quadratic variation** `Q^{ij}(X) = ∑_k ΔXⁱ_k · ΔXʲ_k` (over all `N` segments). The
Itô–Stratonovich correction term of T3. -/
def quadCov (X : DiscretePath d N) (i j : Fin d) : ℝ :=
  ∑ k : Fin N, X.incr k i * X.incr k j

/-- **Adjacent covariation** `Adj^{ij}(X) = ∑_k ΔXⁱ_k · ΔXʲ_{k+1}` (the `k = N-1` term is `0`
since `incrN X N = 0`, so this ranges effectively over `k = 0 … N-2`). The Hoff-shift-specific
error term of T3, which vanishes only in the `mesh → 0` limit. -/
def adjacentCov (X : DiscretePath d N) (i j : Fin d) : ℝ :=
  ∑ k ∈ Finset.range N, X.incrN k i * X.incrN (k + 1) j

/-- **Left-point sum** `leftSum^{ij}(X) = ∑_k Xⁱ_{t_k} · ΔXʲ_k` (naive Itô discretisation). Kept
for contrast: it is **not** equal to the Hoff *delayed* sum (see `PHASE_C.md` §4). -/
def leftSum (X : DiscretePath d N) (i j : Fin d) : ℝ :=
  ∑ k : Fin N, X.pts k.castSucc i * X.incr k j

/-- Time coordinate of `timeAugAt` has increment `τ_{k+1} − τ_k`; asset coordinates are unchanged. -/
@[simp] theorem timeAugAt_incr_succ (τ : Fin (N + 1) → ℝ) (X : DiscretePath d N)
    (k : Fin N) (i : Fin d) :
    (timeAugAt τ X).incr k i.succ = X.incr k i := by
  simp [timeAugAt, DiscretePath.incr, Fin.cons_succ]

/-- `incrN` agrees with `incr` in range. -/
theorem incrN_of_lt (X : DiscretePath d N) {k : ℕ} (h : k < N) (i : Fin d) :
    X.incrN k i = X.incr ⟨k, h⟩ i := dif_pos h

/-- `incrN` is `0` past the last segment. -/
@[simp] theorem incrN_of_ge (X : DiscretePath d N) {k : ℕ} (h : N ≤ k) (i : Fin d) :
    X.incrN k i = 0 := dif_neg (Nat.not_lt.mpr h)

section HoffLeadLag

variable {q N : ℕ}

/-- **Def 2.3 (Hoff lead-lag), faithful shifted version.** Input path with `N+1` segments
(nodes a₀…a_{N+1}); output a `(q+q)`-dim path with `2N` segments, coordinate order (lag, lead).
Even Hoff node H_{2k} = (a_k, a_{k+1}); odd node H_{2k+1} = (a_k, a_{k+2}). -/
def hoffLeadLag (X : DiscretePath q (N + 1)) : DiscretePath (q + q) (2 * N) where
  pts m := Fin.append
    (X.pts ⟨m.val / 2, by omega⟩)
    (X.pts ⟨m.val / 2 + 1 + m.val % 2, by omega⟩)

@[simp] theorem hoffLeadLag_pts (X : DiscretePath q (N + 1)) (m : Fin (2 * N + 1)) :
    (hoffLeadLag X).pts m =
      Fin.append (X.pts ⟨m.val / 2, by omega⟩)
                 (X.pts ⟨m.val / 2 + 1 + m.val % 2, by omega⟩) := rfl

theorem hoff_pts_even (X : DiscretePath q (N + 1)) (k : ℕ) (hk : k ≤ N) :
    (hoffLeadLag X).pts ⟨2 * k, by omega⟩
      = Fin.append (X.pts ⟨k, by omega⟩) (X.pts ⟨k + 1, by omega⟩) := by
  have h₁ : (2 * k) / 2 = k := by omega
  have h₂ : (2 * k) % 2 = 0 := by omega
  simp only [hoffLeadLag_pts]
  simp only [h₁, h₂, add_zero]

theorem hoff_pts_odd (X : DiscretePath q (N + 1)) (k : ℕ) (hk : k < N) :
    (hoffLeadLag X).pts ⟨2 * k + 1, by omega⟩
      = Fin.append (X.pts ⟨k, by omega⟩) (X.pts ⟨k + 2, by omega⟩) := by
  have h₁ : (2 * k + 1) / 2 = k := by omega
  have h₂ : (2 * k + 1) % 2 = 1 := by omega
  simp only [hoffLeadLag_pts]
  simp only [h₁, h₂]

theorem hoffLeadLag_incr_even_lead (X : DiscretePath q (N + 1)) (k : ℕ) (hk : k < N)
    (i : Fin q) :
    (hoffLeadLag X).incr ⟨2 * k, by omega⟩ (Fin.natAdd q i) = X.incr ⟨k + 1, by omega⟩ i := by
  have h₁ : (2 * k + 1) / 2 = k := by omega
  have h₂ : (2 * k + 1) % 2 = 1 := by omega
  have h₃ : (2 * k) / 2 = k := by omega
  have h₄ : (2 * k) % 2 = 0 := by omega
  simp only [DiscretePath.incr, Fin.succ_mk, Fin.castSucc_mk, hoffLeadLag_pts,
    Fin.append_right, h₁, h₂, h₃, h₄, add_zero]

theorem hoffLeadLag_incr_even_lag (X : DiscretePath q (N + 1)) (k : ℕ) (hk : k < N)
    (i : Fin q) :
    (hoffLeadLag X).incr ⟨2 * k, by omega⟩ (Fin.castAdd q i) = 0 := by
  have h₁ : (2 * k + 1) / 2 = k := by omega
  have h₂ : (2 * k) / 2 = k := by omega
  simp only [DiscretePath.incr, Fin.succ_mk, Fin.castSucc_mk, hoffLeadLag_pts,
    Fin.append_left, h₁, h₂, sub_self]

theorem hoffLeadLag_incr_odd_lag (X : DiscretePath q (N + 1)) (k : ℕ) (hk : k < N)
    (i : Fin q) :
    (hoffLeadLag X).incr ⟨2 * k + 1, by omega⟩ (Fin.castAdd q i) = X.incr ⟨k, by omega⟩ i := by
  have h₁ : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  have h₂ : (2 * k + 1) / 2 = k := by omega
  simp only [DiscretePath.incr, Fin.succ_mk, Fin.castSucc_mk, hoffLeadLag_pts,
    Fin.append_left, h₁, h₂]

theorem hoffLeadLag_incr_odd_lead (X : DiscretePath q (N + 1)) (k : ℕ) (hk : k < N)
    (i : Fin q) :
    (hoffLeadLag X).incr ⟨2 * k + 1, by omega⟩ (Fin.natAdd q i) = 0 := by
  have h₁ : (2 * k + 1 + 1) / 2 + 1 + (2 * k + 1 + 1) % 2 = k + 2 := by omega
  have h₂ : (2 * k + 1) / 2 + 1 + (2 * k + 1) % 2 = k + 2 := by omega
  simp only [DiscretePath.incr, Fin.succ_mk, Fin.castSucc_mk, hoffLeadLag_pts,
    Fin.append_right, h₁, h₂, sub_self]

def evenOddEquiv (N : ℕ) : Fin N × Fin 2 ≃ Fin (2 * N) where
  toFun p := ⟨2 * p.1.val + p.2.val, by omega⟩
  invFun m := (⟨m.val / 2, by omega⟩, ⟨m.val % 2, by omega⟩)
  left_inv := by
    rintro ⟨k, p⟩
    ext <;> simp <;> omega
  right_inv := by
    intro m
    ext <;> simp <;> omega

private lemma adjacentCov_eq_fin (X : DiscretePath q (N + 1)) (i j : Fin q) :
    adjacentCov X i j = ∑ k : Fin N, X.incr k.castSucc i * X.incr k.succ j := by
  rw [adjacentCov, Finset.sum_range_succ,
      incrN_of_ge X (le_refl (N + 1)) j, mul_zero, add_zero,
      ← Fin.sum_univ_eq_sum_range (fun k => X.incrN k i * X.incrN (k + 1) j) N]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (k : ℕ) < N := k.isLt
  rw [incrN_of_lt X (by omega : (k : ℕ) < N + 1) i,
      incrN_of_lt X (by omega : (k : ℕ) + 1 < N + 1) j]
  rfl

private lemma hoff_diag_zero (X : DiscretePath q (N + 1)) (i j : Fin q) :
    ∑ p : Fin (2 * N), (1 / 2 : ℝ) *
        ((hoffLeadLag X).incr p (Fin.castAdd q i)
          * (hoffLeadLag X).incr p (Fin.natAdd q j)) = 0 := by
  rw [← Equiv.sum_comp (evenOddEquiv N)
        (fun p : Fin (2 * N) => (1 / 2 : ℝ) *
          ((hoffLeadLag X).incr p (Fin.castAdd q i)
            * (hoffLeadLag X).incr p (Fin.natAdd q j))),
      Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hk : (k : ℕ) < N := k.isLt
  rw [Fin.sum_univ_two]
  simp only [evenOddEquiv, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, add_zero]
  rw [hoffLeadLag_incr_even_lag X (k : ℕ) hk i,
      hoffLeadLag_incr_odd_lead X (k : ℕ) hk j]
  ring

private lemma hoff_cross_eq (X : DiscretePath q (N + 1)) (i j : Fin q) :
    (∑ p : Fin (2 * N), ∑ r : Fin (2 * N),
        if p < r then (hoffLeadLag X).incr p (Fin.castAdd q i)
                        * (hoffLeadLag X).incr r (Fin.natAdd q j) else 0)
      = ∑ k : Fin N, ∑ m : Fin N,
          if k < m then X.incr k.castSucc i * X.incr m.succ j else 0 := by
  rw [← Equiv.sum_comp (evenOddEquiv N)
        (fun p : Fin (2 * N) => ∑ r : Fin (2 * N),
          if p < r then (hoffLeadLag X).incr p (Fin.castAdd q i)
                          * (hoffLeadLag X).incr r (Fin.natAdd q j) else 0),
      Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (k : ℕ) < N := k.isLt
  rw [Fin.sum_univ_two]
  simp only [evenOddEquiv, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, add_zero]
  rw [Finset.sum_eq_zero (fun r _ => by
        rw [hoffLeadLag_incr_even_lag X (k : ℕ) hk i, zero_mul, ite_self]),
      zero_add]
  simp only [hoffLeadLag_incr_odd_lag X (k : ℕ) hk i]
  rw [← Equiv.sum_comp (evenOddEquiv N)
        (fun r : Fin (2 * N) =>
          if (⟨2 * (k : ℕ) + 1, by omega⟩ : Fin (2 * N)) < r
          then X.incr ⟨(k : ℕ), by omega⟩ i
                * (hoffLeadLag X).incr r (Fin.natAdd q j) else 0),
      Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hm : (m : ℕ) < N := m.isLt
  rw [Fin.sum_univ_two]
  simp only [evenOddEquiv, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, add_zero]
  rw [hoffLeadLag_incr_even_lead X (m : ℕ) hm j,
      hoffLeadLag_incr_odd_lead X (m : ℕ) hm j,
      mul_zero, ite_self, add_zero]
  refine if_congr ?_ ?_ rfl
  · rw [Fin.mk_lt_mk, Fin.lt_def]
    omega
  · rfl

private lemma band_identity (X : DiscretePath q (N + 1)) (i j : Fin q) :
    (∑ s : Fin (N + 1), ∑ t : Fin (N + 1),
        if s < t then X.incr s i * X.incr t j else 0)
      = adjacentCov X i j
        + ∑ k : Fin N, ∑ m : Fin N,
            if k < m then X.incr k.castSucc i * X.incr m.succ j else 0 := by
  have hinner : ∀ s : Fin (N + 1),
      (∑ t : Fin (N + 1), if s < t then X.incr s i * X.incr t j else 0)
        = ∑ m : Fin N, if s < m.succ then X.incr s i * X.incr m.succ j else 0 := by
    intro s
    rw [Fin.sum_univ_succ]
    simp only [Fin.not_lt_zero, if_false, zero_add]
  simp only [hinner]
  rw [Fin.sum_univ_castSucc]
  have hlast :
      (∑ m : Fin N,
          if Fin.last N < m.succ then X.incr (Fin.last N) i * X.incr m.succ j else 0) = 0 := by
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [if_neg (by
      rw [Fin.lt_def, Fin.val_last, Fin.val_succ]
      omega : ¬ Fin.last N < m.succ)]
  change (∑ k : Fin N,
      ∑ m : Fin N,
        if k.castSucc < m.succ then X.incr k.castSucc i * X.incr m.succ j else 0) +
      (∑ m : Fin N,
        if Fin.last N < m.succ then X.incr (Fin.last N) i * X.incr m.succ j else 0) = _
  rw [hlast, add_zero]
  have hsplit : ∀ k m : Fin N,
      (if k.castSucc < m.succ then X.incr k.castSucc i * X.incr m.succ j else 0)
        = (if k = m then X.incr k.castSucc i * X.incr m.succ j else 0)
          + (if k < m then X.incr k.castSucc i * X.incr m.succ j else 0) := by
    intro k m
    have hcond : (k.castSucc < m.succ) ↔ (k ≤ m) := by
      rw [Fin.lt_def, Fin.le_def, Fin.coe_castSucc, Fin.val_succ]
      omega
    rcases lt_trichotomy k m with h | rfl | h
    · rw [if_pos (hcond.mpr h.le), if_neg h.ne, if_pos h, zero_add]
    · rw [if_pos (hcond.mpr le_rfl), if_pos rfl, if_neg (lt_irrefl k), add_zero]
    · rw [if_neg (hcond.not.mpr (not_le.mpr h)), if_neg (ne_of_gt h),
        if_neg (not_lt.mpr h.le), add_zero]
  simp only [hsplit, Finset.sum_add_distrib]
  congr 1
  rw [adjacentCov_eq_fin]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ k)]

theorem hoff_secondWord (X : DiscretePath q (N + 1)) (M : ℕ) (hM : 2 ≤ M) (i j : Fin q) :
    sigCoeff (hoffLeadLag X) M
        (FreeMonoid.of (Fin.castAdd q i) * FreeMonoid.of (Fin.natAdd q j))
      = sigCoeff X M (FreeMonoid.of i * FreeMonoid.of j)
        - (1 / 2) * quadCov X i j - adjacentCov X i j := by
  rw [sig_levelTwo (hoffLeadLag X) M hM (Fin.castAdd q i) (Fin.natAdd q j),
      hoff_diag_zero X i j, add_zero, hoff_cross_eq X i j,
      sig_levelTwo X M hM i j, band_identity X i j,
      quadCov, Finset.mul_sum]
  ring

/-- **Hoff (left-point Riemann–Stieltjes) integral** `∫ φ(lag) d(lead)` over the `2N` Hoff
segments. On segment `s` the lag left-endpoint is frozen at `a_{⌊s/2⌋}`, so the left-point
integrand value is `φ ⟨s/2⟩`, paired with the **lead** increment only (`Fin.natAdd`). Because
lag is frozen on even segments and lead on odd ones, this left-point sum is the EXACT R–S
integral of the piecewise-linear Hoff path. `φ k` may depend on the whole prefix `a_0…a_k`
(path-dependence via the free index); continuity of the paper's `ϕ` plays no role at this
discrete level and reappears only in the mesh→0 stochastic axiom. -/
def hoffIntegral (φ : Fin N → Fin q → ℝ) (Y : DiscretePath (q + q) (2 * N)) : ℝ :=
  ∑ s : Fin (2 * N), ∑ m : Fin q, φ ⟨s.val / 2, by omega⟩ m * Y.incr s (Fin.natAdd q m)

/-- **Delayed (Itô–Hoff) sum** `∑_{k=0}^{N−1} φ(a_k) · (a_{k+2} − a_{k+1})` — integrand lags one
full step behind the increment. The RAW (uncentered) discrete Itô integral of Thm 2.10.
Contrast `leftSum` (undelayed) and the *centered* level-2 word of `hoff_secondWord` (T3). -/
def hoffDelayedSum (φ : Fin N → Fin q → ℝ) (X : DiscretePath q (N + 1)) : ℝ :=
  ∑ k : Fin N, ∑ m : Fin q, φ k m * X.incr k.succ m

theorem hoffIntegral_eq_delayedSum (φ : Fin N → Fin q → ℝ) (X : DiscretePath q (N + 1)) :
    hoffIntegral φ (hoffLeadLag X) = hoffDelayedSum φ X := by
  rw [hoffIntegral, hoffDelayedSum,
      ← Equiv.sum_comp (evenOddEquiv N)
        (fun s : Fin (2 * N) => ∑ m : Fin q,
          φ ⟨s.val / 2, by omega⟩ m * (hoffLeadLag X).incr s (Fin.natAdd q m)),
      Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (k : ℕ) < N := k.isLt
  rw [Fin.sum_univ_two]
  simp only [evenOddEquiv, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, add_zero]
  simp_rw [hoffLeadLag_incr_odd_lead X (k : ℕ) hk]
  simp only [mul_zero, Finset.sum_const_zero, add_zero]
  have h₁ : (2 * (k : ℕ)) / 2 = (k : ℕ) := by omega
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hoffLeadLag_incr_even_lead X (k : ℕ) hk m]
  simp only [h₁, Fin.eta]
  rfl

example :
    let X : DiscretePath 1 (2 + 1) := ⟨fun k _ => ![0, 1, 3, 6] k⟩
    let φ : Fin 2 → Fin 1 → ℝ := fun k _ => ![10, 100] k
    hoffIntegral φ (hoffLeadLag X) = 320 ∧ hoffDelayedSum φ X = 320 := by
  refine ⟨?_, ?_⟩
  all_goals
    simp only [hoffIntegral, hoffDelayedSum, hoffLeadLag, DiscretePath.incr,
      Fin.sum_univ_succ, Finset.univ_unique]
    norm_num [Fin.append, Fin.addCases, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Fin.natAdd, Matrix.cons_val_fin_one, Matrix.cons_val,
      Matrix.cons_val_two]

example :
    let X : DiscretePath 1 (2 + 1) :=
      ⟨fun k _ => ![0, 1, 3, 6] k⟩
    quadCov X 0 0 = 14 ∧ adjacentCov X 0 0 = 8 := by
  refine ⟨?_, ?_⟩ <;>
    simp only [quadCov, adjacentCov, DiscretePath.incr, DiscretePath.incrN,
      Fin.sum_univ_succ, Finset.sum_range_succ, Finset.sum_range_zero] <;>
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Fin.succ, Fin.castSucc,
      Fin.castAdd] <;>
    norm_num [Matrix.cons_val_fin_one, Matrix.cons_val, Fin.castAdd, Fin.castLE]

end HoffLeadLag

end LeanCode
