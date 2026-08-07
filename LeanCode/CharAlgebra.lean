import LeanCode.WordTensor

namespace LeanCode

open scoped BigOperators

/-- Every interleaving is a permutation of the concatenation (hence preserves letter multisets,
lengths, and products of mapped letters). -/
theorem shuffle_mem_perm {α : Type*} :
    ∀ (u v : List α), ∀ z ∈ shuffle u v, z.Perm (u ++ v) := by
  intro u v
  induction u, v using shuffle.induct with
  | case1 v =>
      intro z hz
      simp only [shuffle_nil_left, List.mem_singleton] at hz
      subst z
      simp
  | case2 a u =>
      intro z hz
      simp only [shuffle_nil_right, List.mem_singleton] at hz
      subst z
      simp
  | case3 a u b v ih₁ ih₂ =>
      intro z hz
      simp only [shuffle, List.mem_append, List.mem_map] at hz
      rcases hz with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
      · exact (ih₁ z hz).cons a
      · exact ((ih₂ z hz).cons b).trans List.perm_middle.symm

/-- Interleaving count: `|shuffle u v| = C(|u|+|v|, |u|)` (Pascal's rule along the recursion). -/
theorem shuffle_count {α : Type*} :
    ∀ (u v : List α), (shuffle u v).length = (u.length + v.length).choose u.length := by
  intro u v
  induction u, v using shuffle.induct with
  | case1 v =>
      simp
  | case2 a u =>
      simp
  | case3 a u b v ih₁ ih₂ =>
      simp only [shuffle, List.length_append, List.length_map, ih₁, ih₂, List.length_cons]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        (Nat.choose_succ_succ (u.length + v.length + 1) u.length).symm

/-- Splits of a cons: summing `F` over the two-part splits of `a :: z` is the `k = 0` term plus
the splits of `z` with `a` prepended to the first part. -/
theorem sum_splits_cons {α : Type*} (a : α) (z : List α) (F : List α → List α → ℝ) :
    ∑ k ∈ Finset.range ((a :: z).length + 1), F ((a :: z).take k) ((a :: z).drop k)
      = F [] (a :: z)
        + ∑ k ∈ Finset.range (z.length + 1), F (a :: z.take k) (z.drop k) := by
  rw [show (a :: z).length + 1 = (z.length + 1) + 1 by simp]
  rw [Finset.sum_range_succ']
  simp only [List.take_zero, List.drop_zero, List.take_succ_cons, List.drop_succ_cons]
  ac_rfl

private abbrev shuffleEval {α : Type*} (f : List α → ℝ) (u v : List α) : ℝ :=
  ((shuffle u v).map f).sum

private abbrev shuffleDeconcatRHS {α : Type*}
    (f g : List α → ℝ) (u v : List α) : ℝ :=
  ∑ i ∈ Finset.range (u.length + 1), ∑ j ∈ Finset.range (v.length + 1),
    shuffleEval f (u.take i) (v.take j) * shuffleEval g (u.drop i) (v.drop j)

private lemma shuffleEval_cons_cons {α : Type*} (a b : α) (u v : List α)
    (f : List α → ℝ) :
    shuffleEval f (a :: u) (b :: v)
      = shuffleEval (f ∘ (a :: ·)) u (b :: v)
        + shuffleEval (f ∘ (b :: ·)) (a :: u) v := by
  simp [shuffleEval, shuffle, Function.comp_def]

private lemma shuffleDeconcatRHS_cons_cons {α : Type*} (a b : α) (u v : List α)
    (f g : List α → ℝ) :
    shuffleDeconcatRHS f g (a :: u) (b :: v)
      = f [] * shuffleEval g (a :: u) (b :: v)
        + shuffleDeconcatRHS (f ∘ (a :: ·)) g u (b :: v)
        + shuffleDeconcatRHS (f ∘ (b :: ·)) g (a :: u) v := by
  let fa : List α → ℝ := f ∘ (a :: ·)
  let fb : List α → ℝ := f ∘ (b :: ·)
  have htarget :
      shuffleDeconcatRHS f g (a :: u) (b :: v)
        =
          (∑ i ∈ Finset.range (u.length + 1),
            ((∑ j ∈ Finset.range (v.length + 1),
                (shuffleEval fa (u.take i) (b :: v.take j)
                    + shuffleEval fb (a :: u.take i) (v.take j))
                  * shuffleEval g (u.drop i) (v.drop j))
              + f (a :: u.take i) * shuffleEval g (u.drop i) (b :: v)))
          + ((∑ j ∈ Finset.range (v.length + 1),
                f (b :: v.take j) * shuffleEval g (a :: u) (v.drop j))
              + f [] * shuffleEval g (a :: u) (b :: v)) := by
    simp only [shuffleDeconcatRHS, List.length_cons]
    rw [Finset.sum_range_succ']
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_range_succ']
      congr 1
      · apply Finset.sum_congr rfl
        intro j hj
        simp only [List.take_succ_cons, List.drop_succ_cons]
        rw [shuffleEval_cons_cons]
      · simp [shuffleEval]
    · rw [Finset.sum_range_succ']
      congr 1
      · apply Finset.sum_congr rfl
        intro j hj
        simp [shuffleEval]
      · simp [shuffleEval]
  have hfa :
      shuffleDeconcatRHS fa g u (b :: v)
        =
          ∑ i ∈ Finset.range (u.length + 1),
            ((∑ j ∈ Finset.range (v.length + 1),
                shuffleEval fa (u.take i) (b :: v.take j)
                  * shuffleEval g (u.drop i) (v.drop j))
              + f (a :: u.take i) * shuffleEval g (u.drop i) (b :: v)) := by
    simp only [shuffleDeconcatRHS, List.length_cons]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_range_succ']
    simp [fa, shuffleEval, Function.comp_def]
  have hfb :
      shuffleDeconcatRHS fb g (a :: u) v
        =
          (∑ i ∈ Finset.range (u.length + 1),
              ∑ j ∈ Finset.range (v.length + 1),
                shuffleEval fb (a :: u.take i) (v.take j)
                  * shuffleEval g (u.drop i) (v.drop j))
            + ∑ j ∈ Finset.range (v.length + 1),
                f (b :: v.take j) * shuffleEval g (a :: u) (v.drop j) := by
    simp only [shuffleDeconcatRHS, List.length_cons]
    rw [Finset.sum_range_succ']
    simp [fb, shuffleEval, Function.comp_def]
  rw [htarget, hfa, hfb]
  simp_rw [add_mul, Finset.sum_add_distrib]
  ring

private abbrev splitEval {α : Type*} (f g : List α → ℝ) (z : List α) : ℝ :=
  ∑ k ∈ Finset.range (z.length + 1), f (z.take k) * g (z.drop k)

private lemma splitEval_cons {α : Type*} (a : α) (z : List α)
    (f g : List α → ℝ) :
    splitEval f g (a :: z)
      = f [] * g (a :: z) + splitEval (f ∘ (a :: ·)) g z := by
  simpa [splitEval, Function.comp_def] using
    sum_splits_cons a z (fun x y => f x * g y)

private abbrev shuffleDeconcatLHS {α : Type*}
    (f g : List α → ℝ) (u v : List α) : ℝ :=
  ((shuffle u v).map (splitEval f g)).sum

private lemma shuffleDeconcatLHS_cons_cons {α : Type*} (a b : α) (u v : List α)
    (f g : List α → ℝ) :
    shuffleDeconcatLHS f g (a :: u) (b :: v)
      = f [] * shuffleEval g (a :: u) (b :: v)
        + shuffleDeconcatLHS (f ∘ (a :: ·)) g u (b :: v)
        + shuffleDeconcatLHS (f ∘ (b :: ·)) g (a :: u) v := by
  have ha :
      (shuffle u (b :: v)).map (fun z => splitEval f g (a :: z))
        = (shuffle u (b :: v)).map
            (fun z => f [] * g (a :: z) + splitEval (f ∘ (a :: ·)) g z) :=
    List.map_congr_left (fun z hz => splitEval_cons a z f g)
  have hb :
      (shuffle (a :: u) v).map (fun z => splitEval f g (b :: z))
        = (shuffle (a :: u) v).map
            (fun z => f [] * g (b :: z) + splitEval (f ∘ (b :: ·)) g z) :=
    List.map_congr_left (fun z hz => splitEval_cons b z f g)
  simp only [shuffleDeconcatLHS, shuffle, List.map_append, List.sum_append, List.map_map,
    Function.comp_def]
  rw [ha, hb]
  simp only [List.sum_map_add, List.sum_map_mul_left]
  rw [shuffleEval_cons_cons]
  simp only [shuffleEval, Function.comp_def]
  ring

/-- **THE deconcatenation/shuffle bialgebra law** (the compatibility axiom of the shuffle
bialgebra, coefficient form): splitting the interleavings of `u, v` into two parts and weighing
by `f`/`g` equals summing over independent prefix/suffix splits of `u` and `v`, shuffling the
prefixes under `f` and the suffixes under `g`.  This single lemma makes shuffle characters closed
under (deconcatenation-)convolution — the engine of the axiom-free proof of Lemma A.8's
character hypothesis. -/
theorem shuffle_deconcat {α : Type*} :
    ∀ (u v : List α) (f g : List α → ℝ),
      ((shuffle u v).map (fun z =>
          ∑ k ∈ Finset.range (z.length + 1), f (z.take k) * g (z.drop k))).sum
        = ∑ i ∈ Finset.range (u.length + 1), ∑ j ∈ Finset.range (v.length + 1),
            ((shuffle (u.take i) (v.take j)).map f).sum
              * ((shuffle (u.drop i) (v.drop j)).map g).sum := by
  intro u v
  induction u, v using shuffle.induct with
  | case1 v =>
      intro f g
      change shuffleDeconcatLHS f g [] v = shuffleDeconcatRHS f g [] v
      simp [shuffleDeconcatLHS, shuffleDeconcatRHS, splitEval, shuffleEval]
  | case2 a u =>
      intro f g
      change shuffleDeconcatLHS f g (a :: u) [] = shuffleDeconcatRHS f g (a :: u) []
      simp [shuffleDeconcatLHS, shuffleDeconcatRHS, splitEval, shuffleEval]
  | case3 a u b v ih₁ ih₂ =>
      intro f g
      change ∀ f g, shuffleDeconcatLHS f g u (b :: v)
        = shuffleDeconcatRHS f g u (b :: v) at ih₁
      change ∀ f g, shuffleDeconcatLHS f g (a :: u) v
        = shuffleDeconcatRHS f g (a :: u) v at ih₂
      change
        shuffleDeconcatLHS f g (a :: u) (b :: v)
          = shuffleDeconcatRHS f g (a :: u) (b :: v)
      rw [shuffleDeconcatLHS_cons_cons, shuffleDeconcatRHS_cons_cons,
        ih₁ (f ∘ (a :: ·)) g, ih₂ (f ∘ (b :: ·)) g]

/-- Interleavings have length `|u| + |v|` (canonical copy; the hand-rolled SigBridge
duplicate was deleted in the 2026-08-07 dedup). -/
theorem shuffle_length {α : Type*} :
    ∀ (u v : List α), ∀ z ∈ shuffle u v, z.length = u.length + v.length := by
  intro u v z hz
  simpa using (shuffle_mem_perm u v z hz).length_eq

end LeanCode
