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

/-! ## §2 — The (algebraic) Tensor Algebra `T(R^d)` (Def A.1) -/

/-- Model of the **algebraic** tensor algebra `T(R^d)` (finite direct sum, Def A.1): the free
real vector space on words `W(A_d) = FreeMonoid (Fin d)`, i.e. FINITELY SUPPORTED word
coefficients.  Multiplication is concatenation of words ((A.1)).

⚠ This is NOT the extended algebra `T((R^d))` of all formal series — that larger space is
represented separately by bare coefficient functions `FreeMonoid (Fin d) → ℝ` (where the
full signature `sigFull` lives).  The old docstring's "(extended)" label was the initial
review's BLOCKER #1 (2026-07-14, sol/terra/Fable unanimous); fixed 2026-07-29. -/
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

/-! ## §5b — Bridge to Mathlib's abstract tensor algebra

Our word-coordinate model `TensorAlg d = MonoidAlgebra ℝ (FreeMonoid (Fin d))` is **not** a
non-standard replacement: after choosing the standard basis of `ℝ^d`, it is algebraically
equivalent to Mathlib's abstract `TensorAlgebra ℝ (Fin d → ℝ)`. We record the explicit
equivalence so the faithfulness bridge is machine-checked, not merely assumed. Both models are
the *algebraic* (direct-sum) tensor algebra; the full signature (infinitely many non-zero
levels) is represented separately by a bare `FreeMonoid (Fin d) → ℝ`. -/

/-- **Faithfulness bridge.** `TensorAlgebra ℝ (Fin d → ℝ) ≃ₐ[ℝ] TensorAlg d`: the abstract
Mathlib tensor algebra of `ℝ^d` is the same algebra as our word-coordinate model. Obtained by
composing `TensorAlgebra.equivFreeAlgebra` (with the standard basis) and
`FreeAlgebra.equivMonoidAlgebraFreeMonoid`. -/
noncomputable def tensorToWordAlgebra (d : ℕ) :
    TensorAlgebra ℝ (Fin d → ℝ) ≃ₐ[ℝ] TensorAlg d :=
  (TensorAlgebra.equivFreeAlgebra (Pi.basisFun ℝ (Fin d))).trans
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℝ) (X := Fin d))

/-! ## §6 — The Shuffle Product `⧢` (Def A.3) -/

/-- The shuffle product of two words (Def A.3): the list of all interleavings, i.e. the
terms of the formal sum `u ⧢ v`. Recursing on the *front* letters yields exactly the same
set of interleavings as the paper's back-recursion (machine-checked: `shuffle_concat_concat`). -/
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

private theorem shuffle_singleton_concat {α : Type*} (v : List α) (a b : α) :
    (shuffle [a] (v ++ [b])).Perm
      ([(v ++ [b]) ++ [a]] ++ (shuffle [a] v).map (· ++ [b])) := by
  induction v with
  | nil =>
      simpa [shuffle] using (List.Perm.swap [a, b] [b, a] []).symm
  | cons c v ih =>
      simp only [List.cons_append, shuffle, List.map_singleton]
      have mapped :
          ((shuffle [a] (v ++ [b])).map (c :: ·)).Perm
            ([c :: (v ++ [b]) ++ [a]] ++
              (shuffle [a] v).map (fun x => c :: (x ++ [b]))) := by
        simpa [List.map_append, List.map_map, Function.comp_def, List.cons_append] using
          ih.map (c :: ·)
      simpa [List.append_assoc, List.map_map, Function.comp_def, List.cons_append] using
        ((List.Perm.refl [[a, c] ++ v ++ [b]]).append mapped).trans
          (List.Perm.swap ([a, c] ++ v ++ [b]) (c :: (v ++ [b]) ++ [a])
            ((shuffle [a] v).map fun x => c :: (x ++ [b]))).symm

private theorem perm_append_middle {α : Type*} (l₁ l₂ l₃ l₄ : List α) :
    ((l₁ ++ l₂) ++ (l₃ ++ l₄)).Perm ((l₁ ++ l₃) ++ (l₂ ++ l₄)) := by
  simpa [List.append_assoc] using
    (((List.Perm.refl l₁).append (List.perm_append_comm (l₁ := l₂) (l₂ := l₃))).append
      (List.Perm.refl l₄))

/-- **The paper's back-recursion (Def A.3), machine-checked.** Our front-recursive
`shuffle` satisfies the tail-recursion equation `(ua) ⧢ (vb) = (u ⧢ vb)·a + (ua ⧢ v)·b`
as formal sums (lists up to permutation; `Perm` keeps multiplicities, so repeated letters
are handled correctly).  Together with `shuffle_nil_left/right` this is the full equation
system of Def A.3; that a function satisfying it is unique (hence equals the paper's
back-recursive definition as a multiset) is the standard one-line induction on
`|u| + |v|`, which we do not spell out in Lean — the machine-checked content is
"our shuffle satisfies the paper's recursion".  Previously only numerically verified
(1600 word pairs), now a theorem. -/
theorem shuffle_concat_concat {α : Type*} (u v : List α) (a b : α) :
    (shuffle (u ++ [a]) (v ++ [b])).Perm
      ((shuffle u (v ++ [b])).map (· ++ [a]) ++ (shuffle (u ++ [a]) v).map (· ++ [b])) := by
  induction u, v using shuffle.induct generalizing a b with
  | case1 v =>
      simpa using shuffle_singleton_concat v a b
  | case2 c u =>
      have p := (shuffle_singleton_concat (c :: u) b a).trans
        ((List.Perm.refl [((c :: u) ++ [a]) ++ [b]]).append
          ((shuffle_perm_comm [b] (c :: u)).map (· ++ [a])))
      have q := p.trans
        (List.perm_append_comm
          (l₁ := [((c :: u) ++ [a]) ++ [b]])
          (l₂ := (shuffle (c :: u) [b]).map (· ++ [a])))
      simpa using
        (shuffle_perm_comm (u := (c :: u) ++ [a]) (v := [b])).trans q
  | case3 c u d v ih1 ih2 =>
      simp only [List.cons_append, shuffle]
      have p := (ih1 a b).map (c :: ·) |>.append ((ih2 a b).map (d :: ·))
      simp only [List.map_append, List.map_map, Function.comp_def, List.cons_append] at p ⊢
      exact p.trans (perm_append_middle _ _ _ _)

end LeanCode
