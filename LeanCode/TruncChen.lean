import LeanCode.SigBridge

namespace LeanCode

open scoped BigOperators

variable {d : ℕ}

/-- **Truncated product** `a ⋆[N] b := π_N (a * b)`: multiply in the ambient word algebra,
then cut above level `N`.  This is the multiplication of the truncated tensor algebra
`T^(N)` (paper Def A.1) realized inside the ambient model. -/
noncomputable def truncMul (N : ℕ) (a b : TensorAlg d) : TensorAlg d :=
  truncProj N (a * b)

@[inherit_doc] notation:70 a " ⋆[" N "] " b => truncMul N a b

/-- **Chen condition** on a set `s`, at truncation level `N`: the two-parameter
functional is `⋆[N]`-multiplicative over ordered triples of `s`.

Scope note (dual review 2026-07-29, sol minor): this encodes ONLY the Chen/algebraic
half of [LCL07] Def 3.1's "multiplicative functional" — the full notion additionally
carries level-0 normalization, truncated range and continuity, which the A.7 control
machinery (F4) will impose as separate side conditions rather than baking them in here. -/
def IsMultFunctionalOn (N : ℕ) (Φ : ℝ → ℝ → TensorAlg d) (s : Set ℝ) : Prop :=
  ∀ a ∈ s, ∀ u ∈ s, ∀ b ∈ s, a ≤ u → u ≤ b → (Φ a u ⋆[N] Φ u b) = Φ a b

theorem truncMul_coeff (N : ℕ) (a b : TensorAlg d) (w : FreeMonoid (Fin d)) :
    (a ⋆[N] b) w = if (FreeMonoid.toList w).length ≤ N
      then (a * b) w else 0 := by
  exact truncProj_apply (a * b) w

theorem truncMul_mem (N : ℕ) (a b : TensorAlg d) :
    (a ⋆[N] b) ∈ truncSubmodule d N := by
  exact truncProj_mem (a * b)

/-- Truncation does not alter a coefficient within the level budget. -/
theorem truncMul_coeff_of_le (N : ℕ) (a b : TensorAlg d) (w : FreeMonoid (Fin d))
    (hw : (FreeMonoid.toList w).length ≤ N) : (a ⋆[N] b) w = (a * b) w := by
  rw [truncMul_coeff, if_pos hw]

private theorem truncProj_mul_apply_of_le (N : ℕ) (a b : TensorAlg d)
    (w : FreeMonoid (Fin d)) (hw : (FreeMonoid.toList w).length ≤ N) :
    (truncProj N a * b) w = (a * b) w := by
  classical
  rw [coeff_mul_split, coeff_mul_split]
  apply Finset.sum_congr rfl
  intro k _
  have htake :
      (FreeMonoid.toList
        (FreeMonoid.ofList ((FreeMonoid.toList w).take k))).length ≤ N := by
    rw [FreeMonoid.toList_ofList, List.length_take]
    omega
  rw [truncProj_apply, if_pos htake]

private theorem mul_truncProj_apply_of_le (N : ℕ) (a b : TensorAlg d)
    (w : FreeMonoid (Fin d)) (hw : (FreeMonoid.toList w).length ≤ N) :
    (a * truncProj N b) w = (a * b) w := by
  classical
  rw [coeff_mul_split, coeff_mul_split]
  apply Finset.sum_congr rfl
  intro k _
  have hdrop :
      (FreeMonoid.toList
        (FreeMonoid.ofList ((FreeMonoid.toList w).drop k))).length ≤ N := by
    rw [FreeMonoid.toList_ofList, List.length_drop]
    omega
  rw [truncProj_apply, if_pos hdrop]

/-- The truncated product is associative. -/
theorem truncMul_assoc (N : ℕ) (a b c : TensorAlg d) :
    ((a ⋆[N] b) ⋆[N] c) = (a ⋆[N] (b ⋆[N] c)) := by
  ext w
  by_cases hw : (FreeMonoid.toList w).length ≤ N
  · rw [truncMul_coeff_of_le _ _ _ _ hw, truncMul_coeff_of_le _ _ _ _ hw]
    change (truncProj N (a * b) * c) w = (a * truncProj N (b * c)) w
    rw [truncProj_mul_apply_of_le N _ _ w hw, mul_truncProj_apply_of_le N _ _ w hw,
      mul_assoc]
  · rw [truncMul_coeff, truncMul_coeff, if_neg hw, if_neg hw]

@[simp] theorem truncMul_one (N : ℕ) (a : TensorAlg d)
    (ha : a ∈ truncSubmodule d N) :
    (a ⋆[N] 1) = a := by
  rw [truncMul, mul_one, truncProj_of_mem ha]

@[simp] theorem one_truncMul (N : ℕ) (a : TensorAlg d)
    (ha : a ∈ truncSubmodule d N) :
    ((1 : TensorAlg d) ⋆[N] a) = a := by
  rw [truncMul, one_mul, truncProj_of_mem ha]

private theorem DiscretePath.sigInt_chen {q n : ℕ} (X : DiscretePath q n)
    (w : FreeMonoid (Fin q)) (s u t : ℝ) :
    X.sigInt s t w =
      ∑ k ∈ Finset.range ((FreeMonoid.toList w).length + 1),
        X.sigInt s u (FreeMonoid.ofList ((FreeMonoid.toList w).take k)) *
          X.sigInt u t (FreeMonoid.ofList ((FreeMonoid.toList w).drop k)) := by
  let L := FreeMonoid.toList w
  rw [DiscretePath.sigInt, X.sigIntRev_chen L.reverse s u t]
  simp only [List.length_reverse]
  calc
    (∑ k ∈ Finset.range (L.length + 1),
        X.sigIntRev u (L.reverse.take k) t *
          X.sigIntRev s (L.reverse.drop k) u) =
        ∑ k ∈ Finset.range (L.length + 1),
          (X.sigInt s u (FreeMonoid.ofList (L.take (L.length + 1 - 1 - k))) *
            X.sigInt u t (FreeMonoid.ofList (L.drop (L.length + 1 - 1 - k)))) := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [Nat.add_sub_cancel, DiscretePath.sigInt, FreeMonoid.toList_ofList,
        List.take_reverse, List.drop_reverse]
      rw [mul_comm]
    _ = ∑ k ∈ Finset.range (L.length + 1),
          X.sigInt s u (FreeMonoid.ofList (L.take k)) *
            X.sigInt u t (FreeMonoid.ofList (L.drop k)) := by
      exact Finset.sum_range_reflect
        (fun k =>
          X.sigInt s u (FreeMonoid.ofList (L.take k)) *
            X.sigInt u t (FreeMonoid.ofList (L.drop k)))
        (L.length + 1)

/-- **Chen for the truncated PL signature functional** (the paper's multiplicativity,
Def A.6 side-condition / Thm A.7 input): for `a ≤ u ≤ b`,
`sigIntTrunc N a u ⋆[N] sigIntTrunc N u b = sigIntTrunc N a b` — over ALL of ℝ
(constant tails included).  Coefficientwise via `coeff_mul_split` + `sigIntRev_chen`.
The two order hypotheses are UNUSED by the proof (the signed-interval Chen identity is
unconditional); they are kept deliberately so the statement matches the paper's ordered
simplex and stays stable if the proof route changes (review m3, 2026-07-29). -/
theorem DiscretePath.sigIntTrunc_chen {q n : ℕ} (X : DiscretePath q n) (N : ℕ)
    {a u b : ℝ} (_hau : a ≤ u) (_hub : u ≤ b) :
    (X.sigIntTrunc N a u ⋆[N] X.sigIntTrunc N u b) = X.sigIntTrunc N a b := by
  classical
  ext w
  rw [truncMul_coeff, DiscretePath.sigIntTrunc_apply]
  by_cases hw : (FreeMonoid.toList w).length ≤ N
  · rw [if_pos hw, if_pos hw, coeff_mul_split, X.sigInt_chen w a u b]
    apply Finset.sum_congr rfl
    intro k _
    have htake :
        (FreeMonoid.toList
          (FreeMonoid.ofList ((FreeMonoid.toList w).take k))).length ≤ N := by
      rw [FreeMonoid.toList_ofList, List.length_take]
      omega
    have hdrop :
        (FreeMonoid.toList
          (FreeMonoid.ofList ((FreeMonoid.toList w).drop k))).length ≤ N := by
      rw [FreeMonoid.toList_ofList, List.length_drop]
      omega
    rw [DiscretePath.sigIntTrunc_apply, if_pos htake,
      DiscretePath.sigIntTrunc_apply, if_pos hdrop]
  · rw [if_neg hw, if_neg hw]

/-- The truncated PL signature is a multiplicative functional on every subset of `ℝ`. -/
theorem DiscretePath.sigIntTrunc_isMultFunctionalOn {q n : ℕ} (X : DiscretePath q n)
    (N : ℕ) (s : Set ℝ) :
    IsMultFunctionalOn N (fun a b => X.sigIntTrunc N a b) s :=
  fun _ _ _ _ _ _ hau hub => X.sigIntTrunc_chen N hau hub

end LeanCode
