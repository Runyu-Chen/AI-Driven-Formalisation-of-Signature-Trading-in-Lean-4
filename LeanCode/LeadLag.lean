import Mathlib
import LeanCode.WordTensor
import LeanCode.Signature

/-!
# Phase C (path transforms) — time augmentation, Hoff lead-lag, finite sums

**Definition layer of Phase C** (see `PHASE_C.md`). This file lands the *definitions* and their
easy lemmas; the three provable theorems (T1 level-2 signature formula, T2 Hoff-integral =
delayed sum, T3 `S_H = S_X − ½Q − Adj`) and the single stochastic recovery axiom are the next
increment. All statements here were vetted with an independent Codex (gpt-5.6-sol/max) review.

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

end HoffLeadLag

end LeanCode
