import Mathlib

/-!
# Words & Tensor Algebra — Appendix A algebraic layer (Phase A)

Algebraic layer of Appendix A, assembled in the order of `PHASE_A.md`:

* §1 `Word` — words over the alphabet `A_d = {0,…,d-1}` (Def A.2).
* §2 `TensorAlg` — the tensor algebra `T((R^d))` as `MonoidAlgebra ℝ (FreeMonoid (Fin d))`
  (Def A.1 + the identification (A.1)/Def A.2 of the dual with words).
* §3 `pair` — a word acting as a linear functional `⟨w, X⟩` (Def A.2).
* §5 `truncDim` / `truncDim_closed` — dimension of the truncated tensor algebra
  `T^(N)(R^d) = ∑_{k=0}^N d^k = (d^(N+1) - 1)/(d - 1)` (Def A.1).
* §6 `shuffle` — the shuffle product `⧢` (Def A.3), with Example A.2 and commutativity.

All `0 sorry`; standard axioms only. See `PHASE_A.md` for the faithfulness review.
-/

namespace LeanCode

open Finset

/-! ## §1 — Words `W(A_d)` (Def A.2) -/

/-- A word over the alphabet `A_d = {0,…,d-1}` (Def A.2). As a monoid this is
`FreeMonoid (Fin d)`; concatenation is `++`, the empty word is `[]`. -/
abbrev Word (d : ℕ) := List (Fin d)

/-! ## §2 — The Tensor Algebra `T((R^d))` (Def A.1) -/

/-- Model of the (extended) tensor algebra over `R^d`: the free real vector space on words
`W(A_d) = FreeMonoid (Fin d)`. Multiplication is concatenation of words (Def A.1, (A.1)). -/
abbrev TensorAlg (d : ℕ) := MonoidAlgebra ℝ (FreeMonoid (Fin d))

/-! ## §3 — The dual pairing `⟨w, X⟩` (Def A.2) -/

/-- A word `w` acting as a linear functional on the tensor algebra (Def A.2): `⟨w, X⟩` is
the coefficient of `w` in `X`. -/
noncomputable def pair {d : ℕ} (w : FreeMonoid (Fin d)) (X : TensorAlg d) : ℝ := X w

@[simp] lemma pair_single {d : ℕ} (w : FreeMonoid (Fin d)) (c : ℝ) :
    pair w (MonoidAlgebra.single w c) = c := by
  simp [pair]

/-! ## §5 — Dimension of the truncated tensor algebra (Def A.1) -/

/-- Dimension of the truncated tensor algebra `T^(N)(R^d)`: the number of words of length
`≤ N` over a `d`-letter alphabet, `∑_{k=0}^N d^k` (Def A.1). -/
def truncDim (d N : ℕ) : ℕ := ∑ k ∈ range (N + 1), d ^ k

/-- The number of words of length exactly `k` over a `d`-letter alphabet is `d^k`
(so `truncDim` really counts the basis of `T^(N)(R^d)`). -/
theorem card_words_len (d k : ℕ) :
    Fintype.card (List.Vector (Fin d) k) = d ^ k := by
  simp

/-- **Def A.1 (dimension, closed form).** For `d ≥ 2`,
`dim T^(N)(R^d) = ∑_{k=0}^N d^k = (d^(N+1) - 1)/(d - 1)`. -/
theorem truncDim_closed (d N : ℕ) (hd : 2 ≤ d) :
    (truncDim d N : ℝ) = ((d : ℝ) ^ (N + 1) - 1) / ((d : ℝ) - 1) := by
  have hd1 : (d : ℝ) ≠ 1 := by
    have : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    linarith
  unfold truncDim
  push_cast
  rw [geom_sum_eq hd1]

/-! ## §6 — The Shuffle Product `⧢` (Def A.3) -/

/-- The shuffle product of two words (Def A.3): the list of all interleavings, i.e. the
terms of the formal sum `u ⧢ v`. Recursing on the *front* letters yields exactly the same
set of interleavings as the paper's back-recursion. -/
def shuffle {α : Type*} : List α → List α → List (List α)
  | [], w => [w]
  | a :: u, [] => [a :: u]
  | a :: u, b :: v =>
      (shuffle u (b :: v)).map (a :: ·) ++ (shuffle (a :: u) v).map (b :: ·)
  termination_by u v => u.length + v.length

@[simp] lemma shuffle_nil_left {α} (w : List α) : shuffle ([] : List α) w = [w] := by
  simp [shuffle]

@[simp] lemma shuffle_nil_right {α} (w : List α) : shuffle w ([] : List α) = [w] := by
  cases w <;> simp [shuffle]

/-- **Example A.2**: `12 ⧢ 34` has the six interleavings listed in the paper. -/
example : shuffle [1, 2] [3, 4] =
    [[1, 2, 3, 4], [1, 3, 2, 4], [1, 3, 4, 2], [3, 1, 2, 4], [3, 1, 4, 2], [3, 4, 1, 2]] := by
  simp [shuffle]

/-- The shuffle product is **commutative as a formal sum**: `u ⧢ v` and `v ⧢ u` have the
same terms up to reordering (Remark A.2 treats `⧢` as a commutative product). -/
theorem shuffle_perm_comm {α} (u v : List α) : (shuffle u v).Perm (shuffle v u) := by
  induction u, v using shuffle.induct with
  | case1 w => simp
  | case2 a u' => simp
  | case3 a u' b v' ih1 ih2 =>
      simp only [shuffle]
      exact ((ih1.map _).append (ih2.map _)).trans List.perm_append_comm

end LeanCode
