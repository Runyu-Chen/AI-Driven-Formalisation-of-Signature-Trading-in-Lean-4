import LeanCode.SigBridge
import LeanCode.CharAlgebra

namespace LeanCode

open scoped BigOperators

/-- Character property up to a truncation budget `M`: the shuffle-pairing factors for all word
pairs of total length ≤ M.  (Truncated exponentials are NOT global characters — the property
fails beyond the budget — so the whole induction is carried in this bounded form.) -/
def IsSigCharUpTo (M : ℕ) {d : ℕ} (f : FreeMonoid (Fin d) → ℝ) : Prop :=
  ∀ u v : FreeMonoid (Fin d),
    (FreeMonoid.toList u).length + (FreeMonoid.toList v).length ≤ M →
    pairL (shuffleSingle u v) f = f u * f v

/-- **B1: the truncated segment exponential is a character within its budget.** -/
theorem segExp_isSigCharUpTo {d : ℕ} (v : Fin d → ℝ) (M : ℕ) :
    IsSigCharUpTo M (fun w => segExp v M w) := by
  intro u w huw
  let U := FreeMonoid.toList u
  let W := FreeMonoid.toList w
  let A : ℝ := (U.map v).prod
  let B : ℝ := (W.map v).prod
  have hu : U.length ≤ M := by
    dsimp [U]
    omega
  have hw : W.length ≤ M := by
    dsimp [W]
    omega
  have hterm : ∀ z ∈ shuffle U W,
      segExp v M (FreeMonoid.ofList z)
        = A * B / ((U.length + W.length).factorial : ℝ) := by
    intro z hz
    have hzlen : z.length = U.length + W.length := shuffle_length' U W z hz
    have hzM : z.length ≤ M := by
      rw [hzlen]
      simpa [U, W] using huw
    rw [segExp_coeff v M (FreeMonoid.ofList z) (by simpa using hzM)]
    simp only [FreeMonoid.toList_ofList, hzlen]
    have hp := (shuffle_mem_perm U W z hz).map v
    have hprod := hp.prod_eq
    rw [show (z.map v).prod = A * B by
      simpa only [List.map_append, List.prod_append, A, B] using hprod]
  rw [pairL_shuffleSingle]
  change ((shuffle U W).map (fun z => segExp v M (FreeMonoid.ofList z))).sum = _
  rw [List.map_congr_left hterm]
  simp only [List.map_const', List.sum_replicate, nsmul_eq_mul, shuffle_count]
  rw [segExp_coeff v M u (by simpa [U] using hu),
    segExp_coeff v M w (by simpa [W] using hw)]
  change (((U.length + W.length).choose U.length : ℕ) : ℝ)
      * (A * B / ((U.length + W.length).factorial : ℝ))
    = A / (U.length.factorial : ℝ) * (B / (W.length.factorial : ℝ))
  have hfacNat := Nat.add_choose_mul_factorial_mul_factorial W.length U.length
  have hfacNat' :
      (U.length + W.length).choose U.length
          * U.length.factorial * W.length.factorial
        = (U.length + W.length).factorial := by
    simpa [Nat.add_comm, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hfacNat
  have hfac :
      (((U.length + W.length).choose U.length : ℕ) : ℝ)
          * (U.length.factorial : ℝ) * (W.length.factorial : ℝ)
        = ((U.length + W.length).factorial : ℝ) := by
    exact_mod_cast hfacNat'
  have hU : (U.length.factorial : ℝ) ≠ 0 := by positivity
  have hW : (W.length.factorial : ℝ) ≠ 0 := by positivity
  have hUW : ((U.length + W.length).factorial : ℝ) ≠ 0 := by positivity
  field_simp
  calc
    (((U.length + W.length).choose U.length : ℕ) : ℝ) * A * B
          * (U.length.factorial : ℝ) * (W.length.factorial : ℝ)
        = A * B *
            ((((U.length + W.length).choose U.length : ℕ) : ℝ)
              * (U.length.factorial : ℝ) * (W.length.factorial : ℝ)) := by ring
    _ = A * B * ((U.length + W.length).factorial : ℝ) := by rw [hfac]

/-- The unit's coefficient function (δ at the empty word) is a character at every budget. -/
theorem one_isSigCharUpTo {d : ℕ} (M : ℕ) :
    IsSigCharUpTo M (fun w => (1 : TensorAlg d) w) := by
  intro u v huv
  by_cases hu0 : FreeMonoid.toList u = []
  · have hu1 : u = 1 := FreeMonoid.toList.injective (by simpa using hu0)
    subst u
    by_cases hv0 : FreeMonoid.toList v = []
    · have hv1 : v = 1 := FreeMonoid.toList.injective (by simpa using hv0)
      subst v
      simp [pairL_shuffleSingle, MonoidAlgebra.one_def]
    · have hv1 : v ≠ 1 := by
        intro h
        subst v
        simp at hv0
      simp [pairL_shuffleSingle, MonoidAlgebra.one_def, hv1]
  · have hu1 : u ≠ 1 := by
      intro h
      subst u
      simp at hu0
    rw [pairL_shuffleSingle]
    have hzero : ∀ z ∈ shuffle (FreeMonoid.toList u) (FreeMonoid.toList v),
        (1 : TensorAlg d) (FreeMonoid.ofList z) = 0 := by
      intro z hz
      have hzpos : 0 < z.length := by
        rw [shuffle_length' _ _ z hz]
        have : (FreeMonoid.toList u).length ≠ 0 := by simpa using hu0
        omega
      have hz1 : FreeMonoid.ofList z ≠ 1 := by
        intro h
        have hzlist : z = [] := by
          simpa using congrArg FreeMonoid.toList h
        have hzlenzero : z.length = 0 := by simp [hzlist]
        exact (Nat.ne_of_gt hzpos) hzlenzero
      simp [MonoidAlgebra.one_def, hz1]
    rw [List.map_congr_left hzero]
    simp [MonoidAlgebra.one_def, hu1]

/-- Convolution of coefficient functions (the coefficient shadow of the `TensorAlg` product,
matching `coeff_mul_split`). -/
noncomputable def coeffConv {d : ℕ} (f g : FreeMonoid (Fin d) → ℝ) :
    FreeMonoid (Fin d) → ℝ :=
  fun w => ∑ k ∈ Finset.range ((FreeMonoid.toList w).length + 1),
    f (FreeMonoid.ofList ((FreeMonoid.toList w).take k))
      * g (FreeMonoid.ofList ((FreeMonoid.toList w).drop k))

/-- **B3: characters within budget are closed under convolution** (engine: `shuffle_deconcat`). -/
theorem coeffConv_isSigCharUpTo {d : ℕ} {M : ℕ}
    {f g : FreeMonoid (Fin d) → ℝ}
    (hf : IsSigCharUpTo M f) (hg : IsSigCharUpTo M g) :
    IsSigCharUpTo M (coeffConv f g) := by
  intro u v huv
  let U := FreeMonoid.toList u
  let V := FreeMonoid.toList v
  have hUV : U.length + V.length ≤ M := by simpa [U, V] using huv
  have hfshuffle (a b : List (Fin d)) (hab : a.length + b.length ≤ M) :
      ((shuffle a b).map (fun l => f (FreeMonoid.ofList l))).sum
        = f (FreeMonoid.ofList a) * f (FreeMonoid.ofList b) := by
    calc
      ((shuffle a b).map (fun l => f (FreeMonoid.ofList l))).sum
          = pairL (shuffleSingle (FreeMonoid.ofList a) (FreeMonoid.ofList b)) f := by
              simpa using
                (pairL_shuffleSingle (FreeMonoid.ofList a) (FreeMonoid.ofList b) f).symm
      _ = f (FreeMonoid.ofList a) * f (FreeMonoid.ofList b) := by
            exact hf _ _ (by simpa using hab)
  have hgshuffle (a b : List (Fin d)) (hab : a.length + b.length ≤ M) :
      ((shuffle a b).map (fun l => g (FreeMonoid.ofList l))).sum
        = g (FreeMonoid.ofList a) * g (FreeMonoid.ofList b) := by
    calc
      ((shuffle a b).map (fun l => g (FreeMonoid.ofList l))).sum
          = pairL (shuffleSingle (FreeMonoid.ofList a) (FreeMonoid.ofList b)) g := by
              simpa using
                (pairL_shuffleSingle (FreeMonoid.ofList a) (FreeMonoid.ofList b) g).symm
      _ = g (FreeMonoid.ofList a) * g (FreeMonoid.ofList b) := by
            exact hg _ _ (by simpa using hab)
  rw [pairL_shuffleSingle]
  change
    ((shuffle U V).map (fun z =>
      ∑ k ∈ Finset.range (z.length + 1),
        f (FreeMonoid.ofList (z.take k)) * g (FreeMonoid.ofList (z.drop k)))).sum
      =
        (∑ i ∈ Finset.range (U.length + 1),
          f (FreeMonoid.ofList (U.take i)) * g (FreeMonoid.ofList (U.drop i)))
        *
        (∑ j ∈ Finset.range (V.length + 1),
          f (FreeMonoid.ofList (V.take j)) * g (FreeMonoid.ofList (V.drop j)))
  rw [shuffle_deconcat U V
    (fun l => f (FreeMonoid.ofList l)) (fun l => g (FreeMonoid.ofList l))]
  calc
    (∑ i ∈ Finset.range (U.length + 1), ∑ j ∈ Finset.range (V.length + 1),
        ((shuffle (U.take i) (V.take j)).map
          (fun l => f (FreeMonoid.ofList l))).sum
          * ((shuffle (U.drop i) (V.drop j)).map
            (fun l => g (FreeMonoid.ofList l))).sum)
      =
        ∑ i ∈ Finset.range (U.length + 1), ∑ j ∈ Finset.range (V.length + 1),
          (f (FreeMonoid.ofList (U.take i)) * f (FreeMonoid.ofList (V.take j)))
            * (g (FreeMonoid.ofList (U.drop i)) * g (FreeMonoid.ofList (V.drop j))) := by
              apply Finset.sum_congr rfl
              intro i hi
              apply Finset.sum_congr rfl
              intro j hj
              rw [hfshuffle, hgshuffle]
              · simp only [List.length_drop]
                omega
              · simp only [List.length_take]
                omega
    _ =
        (∑ i ∈ Finset.range (U.length + 1),
          f (FreeMonoid.ofList (U.take i)) * g (FreeMonoid.ofList (U.drop i)))
        *
        (∑ j ∈ Finset.range (V.length + 1),
          f (FreeMonoid.ofList (V.take j)) * g (FreeMonoid.ofList (V.drop j))) := by
            rw [Finset.sum_mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro j hj
            ring

private theorem prod_segExp_isSigCharUpTo {d : ℕ}
    (vs : List (Fin d → ℝ)) (M : ℕ) :
    IsSigCharUpTo M
      (fun w => ((vs.map (fun v => segExp v M)).prod : TensorAlg d) w) := by
  induction vs with
  | nil =>
      simpa using one_isSigCharUpTo (d := d) M
  | cons v vs ih =>
      have hfun :
          (fun w => (((v :: vs).map (fun x => segExp x M)).prod : TensorAlg d) w)
            =
          coeffConv (fun w => segExp v M w)
            (fun w => ((vs.map (fun x => segExp x M)).prod : TensorAlg d) w) := by
        funext w
        simp only [List.map_cons, List.prod_cons]
        exact coeff_mul_split _ _ w
      rw [hfun]
      exact coeffConv_isSigCharUpTo
        (segExp_isSigCharUpTo v M) ih

/-- The truncated Chen product is a character within its budget (segment-list induction). -/
theorem sigTrunc_isSigCharUpTo {d N : ℕ} (X : DiscretePath d N) (M : ℕ) :
    IsSigCharUpTo M (fun w => sigTrunc X M w) := by
  rw [sigTrunc]
  simpa only [List.map_map, Function.comp_def] using
    prod_segExp_isSigCharUpTo ((List.finRange N).map X.incr) M

/-- **U1 MAIN THEOREM — the former axiom, now proved** (same name, same statement: every
downstream user upgrades automatically).  The genuine (full-order) PL signature is a character
of the shuffle algebra.  Proof: shuffle-bialgebra route — deconcatenation law + convolution
closure + segment induction on the truncated Chen product, lifted through truncation stability. -/
theorem sig_isSigChar {d N : ℕ} (X : DiscretePath d N) : IsSigChar (sigFull X) := by
  intro u v
  let M := (FreeMonoid.toList u).length + (FreeMonoid.toList v).length
  have hpair :
      pairL (shuffleSingle u v) (sigFull X)
        = pairL (shuffleSingle u v) (fun w => sigTrunc X M w) := by
    rw [pairL_shuffleSingle, pairL_shuffleSingle]
    apply congrArg List.sum
    apply List.map_congr_left
    intro z hz
    exact (X.sigTrunc_stable M (FreeMonoid.ofList z) (by
      simp only [FreeMonoid.toList_ofList]
      rw [shuffle_length' _ _ z hz])).symm
  calc
    pairL (shuffleSingle u v) (sigFull X)
        = pairL (shuffleSingle u v) (fun w => sigTrunc X M w) := hpair
    _ = sigTrunc X M u * sigTrunc X M v :=
      sigTrunc_isSigCharUpTo X M u v (by exact le_rfl)
    _ = sigFull X u * sigFull X v := by
      rw [X.sigTrunc_stable M u (by dsimp [M]; omega),
        X.sigTrunc_stable M v (by dsimp [M]; omega)]

/-- **Lemma A.8 for the genuine signature.** Pairing turns the shuffle product into ordinary
multiplication on the actual (full-order) path signature: `⟨ℓ₁,𝕏⟩·⟨ℓ₂,𝕏⟩ = ⟨ℓ₁⧢ℓ₂,𝕏⟩`.
Immediate from the algebraic skeleton `pairL_shuffleAlg` (proved, 0 axiom) applied to the (now
proved) `sig_isSigChar` theorem (U1). -/
theorem lemA8_sig (X : DiscretePath d N) (l₁ l₂ : SigDual d) :
    pairL l₁ (sigFull X) * pairL l₂ (sigFull X)
      = pairL (shuffleAlg l₁ l₂) (sigFull X) :=
  pairL_shuffleAlg (sig_isSigChar X) l₁ l₂

/-- **The genuine (full-order) signature is group-like** (= a rough-path signature): unital
(`sig_unital_full`, **proved**) together with the character property (`sig_isSigChar`, now a
**theorem, U1**). Thus both unitality and multiplicativity are proved. -/
theorem sig_isGroupLike (X : DiscretePath d N) : IsGroupLike (sigFull X) :=
  ⟨sig_unital_full X, sig_isSigChar X⟩

/-- **DEPRECATED shadow** (kept for compatibility): the genuine Def A.6 space is
`GeomRoughPathOn` (SigBridge.lean, R8); the genuine Remark A.4 is
`sigIntTrunc_mem_geomRoughPathOn` (R11); the rehomed A.8 lives in
`geomRoughPath_shuffle` (R10). This predicate only records the algebraic group-like property. -/
theorem sigFull_isGeomRoughPathSig (X : DiscretePath d N) :
    IsGeomRoughPathSig (sigFull X) := sig_isGroupLike X

/-- **PL instance of the rehomed A.8 (provable).**  For the truncated PL signature functional the
truncated character property holds — via `sigInt_eq_sigFull` all involved coefficients (of `u`,
`v`, and every shuffle interleaving, all of length ≤ M) are `sigFull` coefficients, and `sigFull`
is a character (`sig_isSigChar`, theorem U1).  This witnesses that the
`geomRoughPath_shuffle` axiom is true on the generator set. -/
theorem DiscretePath.sigIntTrunc_truncChar (X : DiscretePath d N) (M : ℕ)
    (u v : FreeMonoid (Fin d))
    (huv : (FreeMonoid.toList u).length + (FreeMonoid.toList v).length ≤ M) :
    pairL (shuffleSingle u v) (fun w => X.sigIntTrunc M 0 ((N : ℕ) : ℝ) w)
      = X.sigIntTrunc M 0 ((N : ℕ) : ℝ) u
          * X.sigIntTrunc M 0 ((N : ℕ) : ℝ) v := by
  have hu : X.sigIntTrunc M 0 ((N : ℕ) : ℝ) u = sigFull X u := by
    rw [DiscretePath.sigIntTrunc_apply, if_pos (by omega),
      DiscretePath.sigInt_eq_sigFull]
  have hv : X.sigIntTrunc M 0 ((N : ℕ) : ℝ) v = sigFull X v := by
    rw [DiscretePath.sigIntTrunc_apply, if_pos (by omega),
      DiscretePath.sigInt_eq_sigFull]
  calc
    pairL (shuffleSingle u v) (fun w => X.sigIntTrunc M 0 ((N : ℕ) : ℝ) w)
        = ((shuffle (FreeMonoid.toList u) (FreeMonoid.toList v)).map
            (fun w => X.sigIntTrunc M 0 ((N : ℕ) : ℝ) (FreeMonoid.ofList w))).sum := by
          rw [pairL_shuffleSingle]
    _ = ((shuffle (FreeMonoid.toList u) (FreeMonoid.toList v)).map
            (fun w => sigFull X (FreeMonoid.ofList w))).sum := by
          apply congrArg List.sum
          apply List.map_congr_left
          intro w hw
          rw [DiscretePath.sigIntTrunc_apply, if_pos, DiscretePath.sigInt_eq_sigFull]
          simpa [shuffle_length _ _ w hw] using huv
    _ = pairL (shuffleSingle u v) (sigFull X) := by
          rw [pairL_shuffleSingle]
    _ = sigFull X u * sigFull X v := sig_isSigChar X u v
    _ = X.sigIntTrunc M 0 ((N : ℕ) : ℝ) u
          * X.sigIntTrunc M 0 ((N : ℕ) : ℝ) v := by rw [hu, hv]

end LeanCode

namespace LeanCode

open scoped BigOperators

private lemma coeff_finsetSum_A12 {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → TensorAlg d) (w : FreeMonoid (Fin d)) :
    (∑ i ∈ s, f i) w = ∑ i ∈ s, f i w :=
  Finsupp.finsetSum_apply s f w

private lemma coeff_smul_A12 {d : ℕ} (c : ℝ) (a : TensorAlg d)
    (w : FreeMonoid (Fin d)) : (c • a) w = c * a w :=
  Finsupp.smul_apply c a w

private lemma list_prod_le_pow_of_nonneg (l : List ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ x ∈ l, 0 ≤ x ∧ x ≤ c) : l.prod ≤ c ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have ha := h a (by simp)
      have hl : ∀ x ∈ l, 0 ≤ x ∧ x ≤ c := by
        intro x hx
        exact h x (by simp [hx])
      rw [List.prod_cons, List.length_cons, pow_succ']
      exact mul_le_mul ha.2 (ih hl) (List.prod_nonneg fun x hx => (hl x hx).1) hc

/-- Above its truncation level the segment exponential has zero coefficients. -/
theorem segExp_coeff_zero_of_lt {d : ℕ} (v : Fin d → ℝ) {M : ℕ} {w : FreeMonoid (Fin d)}
    (h : M < (FreeMonoid.toList w).length) : segExp v M w = 0 := by
  rw [segExp, coeff_finsetSum_A12]
  apply Finset.sum_eq_zero
  intro n hn
  rw [coeff_smul_A12, letterSum_pow_coeff]
  have hnM : n ≤ M := by
    simp only [Finset.mem_range] at hn
    omega
  rw [if_neg (by omega)]
  simp

/-- Per-segment coefficient bound: `|⟨w, exp_{≤M}(v)⟩| ≤ (ℓ¹ v)^{|w|} / |w|!`
(valid at EVERY word — above the truncation the coefficient is zero). -/
theorem abs_segExp_coeff_le {d : ℕ} (v : Fin d → ℝ) (M : ℕ) (w : FreeMonoid (Fin d)) :
    |segExp v M w| ≤ (∑ i, |v i|) ^ (FreeMonoid.toList w).length
      / ((FreeMonoid.toList w).length.factorial : ℝ) := by
  by_cases h : (FreeMonoid.toList w).length ≤ M
  · rw [segExp_coeff v M w h, abs_div]
    have habs :
        |((FreeMonoid.toList w).map v).prod|
          = ((FreeMonoid.toList w).map fun i => |v i|).prod := by
      induction FreeMonoid.toList w with
      | nil => simp
      | cons i l ih => simp [ih, abs_mul]
    rw [habs, abs_of_nonneg (Nat.cast_nonneg _)]
    apply (div_le_div_iff_of_pos_right (by positivity)).2
    have hprod := list_prod_le_pow_of_nonneg
      ((FreeMonoid.toList w).map fun i => |v i|) (∑ i, |v i|)
      (Finset.sum_nonneg fun i _ => abs_nonneg (v i)) (by
        intro x hx
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
        constructor
        · exact abs_nonneg (v i)
        · exact Finset.single_le_sum
            (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i))
    simpa only [List.length_map] using hprod
  · rw [segExp_coeff_zero_of_lt v (by omega), abs_zero]
    positivity

/-- Binomial finisher (PRE-FLIGHT VERIFIED verbatim today — copy as is). -/
theorem sum_div_factorial_binomial (c S : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      c ^ k / (k.factorial : ℝ) * (S ^ (n - k) / ((n - k).factorial : ℝ))
      = (c + S) ^ n / (n.factorial : ℝ) := by
  rw [add_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have key : ((n.choose k : ℝ)) * (k.factorial : ℝ) * ((n - k).factorial : ℝ)
      = (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hnk0 : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp
  linear_combination (-(c ^ k * S ^ (n - k))) * key

/-- Segment-list induction: coefficient of the ordered product of truncated exponentials is
dominated by the 1-D exponential of the total ℓ¹ mass. -/
theorem abs_prod_segExp_coeff_le {d : ℕ} (vs : List (Fin d → ℝ)) (M : ℕ)
    (w : FreeMonoid (Fin d)) :
    |(((vs.map fun v => segExp v M).prod : TensorAlg d)) w|
      ≤ ((vs.map fun v => ∑ i, |v i|).sum) ^ (FreeMonoid.toList w).length
        / ((FreeMonoid.toList w).length.factorial : ℝ) := by
  induction vs generalizing w with
  | nil =>
      simp only [List.map_nil, List.prod_nil, List.sum_nil]
      by_cases hw : w = 1
      · subst w
        simp [MonoidAlgebra.one_def]
      · rw [show (1 : TensorAlg d) w = 0 by simp [MonoidAlgebra.one_def, hw], abs_zero]
        positivity
  | cons v vs ih =>
      let L := FreeMonoid.toList w
      let n := L.length
      let c : ℝ := ∑ i, |v i|
      let S : ℝ := (vs.map fun x => ∑ i, |x i|).sum
      change
        |((segExp v M * (vs.map fun x => segExp x M).prod : TensorAlg d) w)|
          ≤ (c + S) ^ n / (n.factorial : ℝ)
      rw [coeff_mul_split]
      calc
        |∑ k ∈ Finset.range (n + 1),
            segExp v M (FreeMonoid.ofList (L.take k))
              * ((vs.map fun x => segExp x M).prod : TensorAlg d)
                  (FreeMonoid.ofList (L.drop k))|
            ≤ ∑ k ∈ Finset.range (n + 1),
                |segExp v M (FreeMonoid.ofList (L.take k))
                  * ((vs.map fun x => segExp x M).prod : TensorAlg d)
                      (FreeMonoid.ofList (L.drop k))| := by
              exact Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ Finset.range (n + 1),
              |segExp v M (FreeMonoid.ofList (L.take k))|
                * |((vs.map fun x => segExp x M).prod : TensorAlg d)
                    (FreeMonoid.ofList (L.drop k))| := by
              apply Finset.sum_congr rfl
              intro k hk
              rw [abs_mul]
        _ ≤ ∑ k ∈ Finset.range (n + 1),
              c ^ k / (k.factorial : ℝ)
                * (S ^ (n - k) / ((n - k).factorial : ℝ)) := by
              apply Finset.sum_le_sum
              intro k hk
              have hkn : k ≤ n := by
                exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              have hseg :
                  |segExp v M (FreeMonoid.ofList (L.take k))|
                    ≤ c ^ k / (k.factorial : ℝ) := by
                simpa only [FreeMonoid.toList_ofList, List.length_take,
                  n, c, Nat.min_eq_left hkn] using
                    abs_segExp_coeff_le v M (FreeMonoid.ofList (L.take k))
              have hrest :
                  |((vs.map fun x => segExp x M).prod : TensorAlg d)
                      (FreeMonoid.ofList (L.drop k))|
                    ≤ S ^ (n - k) / ((n - k).factorial : ℝ) := by
                simpa only [FreeMonoid.toList_ofList, List.length_drop, n, L, S] using
                  ih (FreeMonoid.ofList (L.drop k))
              exact mul_le_mul hseg hrest (abs_nonneg _) (by positivity)
        _ = (c + S) ^ n / (n.factorial : ℝ) :=
          sum_div_factorial_binomial c S n

theorem sig_factorial_bound {d N : ℕ} (X : DiscretePath d N) (M : ℕ) (w : FreeMonoid (Fin d)) :
    |sigCoeff X M w| ≤ totalVar X ^ (FreeMonoid.toList w).length
      / ((FreeMonoid.toList w).length.factorial : ℝ) := by
  unfold sigCoeff sigTrunc
  have hmass :
      ((List.finRange N).map fun k => ∑ i, |X.incr k i|).sum = totalVar X := by
    rw [← List.ofFn_eq_map, List.sum_ofFn]
    rfl
  simpa [List.map_map, Function.comp_def, hmass] using
    abs_prod_segExp_coeff_le ((List.finRange N).map X.incr) M w

end LeanCode
