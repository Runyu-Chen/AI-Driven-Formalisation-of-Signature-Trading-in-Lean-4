import LeanCode.RoughPath

namespace LeanCode

open scoped BigOperators

variable {d N : ℕ}

attribute [local instance] Classical.propDecidable

/-- Coefficient evaluation commutes with a doubly written finite sum. -/
private lemma coeff_finsetSum {ι : Type*} (s : Finset ι) (f : ι → TensorAlg d)
    (w : FreeMonoid (Fin d)) : (∑ i ∈ s, f i) w = ∑ i ∈ s, f i w :=
  Finsupp.finsetSum_apply s f w

/-- Coefficient evaluation commutes with scalar multiplication. -/
private lemma coeff_smul (c : ℝ) (a : TensorAlg d) (w : FreeMonoid (Fin d)) :
    (c • a) w = c * a w :=
  Finsupp.smul_apply c a w

/-- A `letterSum` coefficient, expressed on the list underlying the free monoid. -/
private lemma letterSum_apply (v : Fin d → ℝ) (w : FreeMonoid (Fin d)) :
    letterSum v w =
      match FreeMonoid.toList w with
      | [i] => v i
      | _ => 0 := by
  classical
  rw [letterSum, coeff_finsetSum]
  rcases h : FreeMonoid.toList w with _ | ⟨i, L⟩
  · have hw : w = 1 := FreeMonoid.toList.injective (by simpa using h)
    subst w
    simp
  · rcases L with _ | ⟨j, L⟩
    · have hw : w = FreeMonoid.of i := FreeMonoid.toList.injective (by simpa using h)
      subst w
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [FreeMonoid.of_injective.eq_iff, hji]
      · simp
    · apply Finset.sum_eq_zero
      intro x _
      rw [MonoidAlgebra.single_apply, if_neg]
      intro hx
      have := congrArg FreeMonoid.toList hx
      simp [h] at this

private lemma letterSum_apply_of_length_ne_one (v : Fin d → ℝ)
    (w : FreeMonoid (Fin d)) (hw : (FreeMonoid.toList w).length ≠ 1) :
    letterSum v w = 0 := by
  rw [letterSum_apply]
  rcases h : FreeMonoid.toList w with _ | ⟨i, L⟩
  · rfl
  · rcases L with _ | ⟨j, L⟩
    · exact (hw (by simpa using congrArg List.length h)).elim
    · rfl

/-- **Deconcatenation formula.** The coefficient of a product in the word algebra is the
convolution over take/drop splits of the word (generalizes the level-0/1/2 private lemmas
`aug_mul`/`delta_mul`/`gamma_mul` of Signature.lean to arbitrary words; this is also the
deconcatenation-coproduct formula that the shuffle-bialgebra route needs). -/
theorem coeff_mul_split (A B : TensorAlg d) (w : FreeMonoid (Fin d)) :
    (A * B) w = ∑ k ∈ Finset.range ((FreeMonoid.toList w).length + 1),
      A (FreeMonoid.ofList ((FreeMonoid.toList w).take k))
        * B (FreeMonoid.ofList ((FreeMonoid.toList w).drop k)) := by
  classical
  let L := FreeMonoid.toList w
  let f : ℕ → FreeMonoid (Fin d) × FreeMonoid (Fin d) := fun k =>
    (FreeMonoid.ofList (L.take k), FreeMonoid.ofList (L.drop k))
  let S := (Finset.range (L.length + 1)).image f
  have hf : ∀ k₁ ∈ Finset.range (L.length + 1), ∀ k₂ ∈ Finset.range (L.length + 1),
      f k₁ = f k₂ → k₁ = k₂ := by
    intro k₁ hk₁ k₂ hk₂ h
    have ht := congrArg (fun p => (FreeMonoid.toList p.1).length) h
    simp only [f, FreeMonoid.toList_ofList, List.length_take] at ht
    simp only [Finset.mem_range] at hk₁ hk₂
    omega
  have hs : ∀ p, p ∈ S ↔ p.1 * p.2 = w := by
    intro p
    constructor
    · intro hp
      rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
      apply FreeMonoid.toList.injective
      simp [f, L, List.take_append_drop]
    · intro hp
      have hlist : FreeMonoid.toList p.1 ++ FreeMonoid.toList p.2 = L := by
        simpa [L, FreeMonoid.toList_mul] using congrArg FreeMonoid.toList hp
      let k := (FreeMonoid.toList p.1).length
      have hk : k ∈ Finset.range (L.length + 1) := by
        simp only [Finset.mem_range, k]
        rw [← hlist, List.length_append]
        omega
      apply Finset.mem_image.mpr
      refine ⟨k, hk, ?_⟩
      apply Prod.ext
      · apply FreeMonoid.toList.injective
        simp only [f, FreeMonoid.toList_ofList, k]
        rw [← hlist, List.take_left]
      · apply FreeMonoid.toList.injective
        simp only [f, FreeMonoid.toList_ofList, k]
        rw [← hlist, List.drop_left]
  rw [MonoidAlgebra.mul_apply_antidiagonal A B w S (fun {_} => hs _)]
  rw [Finset.sum_image hf]

/-- Coefficient of a power of `letterSum`: a word of length `n` gets the product of its
letter-coordinates; all other words get `0`. -/
theorem letterSum_pow_coeff (v : Fin d → ℝ) (n : ℕ) (w : FreeMonoid (Fin d)) :
    ((letterSum v) ^ n) w
      = if (FreeMonoid.toList w).length = n
          then ((FreeMonoid.toList w).map v).prod else 0 := by
  induction n generalizing w with
  | zero =>
      simp only [pow_zero, MonoidAlgebra.one_def, Finsupp.single_apply]
      by_cases hw : FreeMonoid.toList w = []
      · have : w = 1 := FreeMonoid.toList.injective (by simpa using hw)
        subst w
        simp
      · have hlen : (FreeMonoid.toList w).length ≠ 0 := by simpa using hw
        rw [if_neg hlen]
        rw [if_neg]
        intro h
        apply hw
        rw [← h]
        simp
  | succ n ih =>
      rw [pow_succ', coeff_mul_split]
      let L := FreeMonoid.toList w
      rcases hL : L with _ | ⟨i, L'⟩
      · have hw : FreeMonoid.toList w = [] := by simpa [L] using hL
        simp [letterSum_apply, hw]
      · have hlen : 1 ∈ Finset.range ((FreeMonoid.toList w).length + 1) := by
          simp [L, hL]
        rw [Finset.sum_eq_single 1]
        · simp only [L, hL, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
            FreeMonoid.toList_ofList, letterSum_apply]
          rw [ih]
          simp
        · intro k hk hk1
          have hklt : k < (FreeMonoid.toList w).length + 1 := Finset.mem_range.mp hk
          have hk0 : k = 0 ∨ 2 ≤ k := by omega
          rcases hk0 with rfl | hk2
          · simp [letterSum_apply]
          · have htake : (L.take k).length ≠ 1 := by
              simp only [List.length_take]
              simp only [L, hL, List.length_cons] at hklt ⊢
              omega
            rw [letterSum_apply_of_length_ne_one v _]
            · simp
            · simpa [L] using htake
        · exact fun h => (h hlen).elim

/-- **Segment-exponential coefficient, all levels** (closed form; the general-level version of
the private `aug_segExp`/`delta_segExp`/`gamma_segExp`): for `|w| ≤ M`,
`⟨w, exp_{≤M}(v)⟩ = (∏ v over letters of w) / |w|!`. -/
theorem segExp_coeff (v : Fin d → ℝ) (M : ℕ) (w : FreeMonoid (Fin d))
    (hw : (FreeMonoid.toList w).length ≤ M) :
    (segExp v M) w
      = ((FreeMonoid.toList w).map v).prod
          / (((FreeMonoid.toList w).length).factorial : ℝ) := by
  rw [segExp, coeff_finsetSum]
  let m := (FreeMonoid.toList w).length
  have hm : m ∈ Finset.range (M + 1) := by
    simp only [Finset.mem_range, m]
    omega
  rw [Finset.sum_eq_single m]
  · rw [coeff_smul, letterSum_pow_coeff]
    rw [if_pos (by rfl)]
    rw [div_eq_mul_inv, mul_comm]
  · intro n hn hnm
    rw [coeff_smul, letterSum_pow_coeff]
    simp only [m] at hnm
    rw [if_neg (Ne.symm hnm)]
    simp
  · exact fun h => (h hm).elim

/-- Degenerate-interval integral signature: `⟨w, X_{s,s}⟩ = δ_{w,∅}`. -/
@[simp] theorem DiscretePath.sigInt_same (X : DiscretePath d N) (s : ℝ)
    (w : FreeMonoid (Fin d)) :
    X.sigInt s s w = if w = 1 then 1 else 0 := by
  rw [DiscretePath.sigInt]
  rcases h : (FreeMonoid.toList w).reverse with _ | ⟨i, W⟩
  · have hwlist : FreeMonoid.toList w = [] := by
      simpa using congrArg List.reverse h
    have hw : w = 1 := FreeMonoid.toList.injective (by simpa using hwlist)
    simp [hw, DiscretePath.sigIntRev]
  · have hw : w ≠ 1 := by
      intro hw
      subst w
      simp at h
    simp [hw, DiscretePath.sigIntRev]

end LeanCode

namespace LeanCode

open scoped BigOperators

variable {d N : ℕ}

/-- **Chen splitting for the integral signature** (reversed-word form).  Splitting the outer
integration at an arbitrary midpoint `u`: the reversed word `W` (head = outermost letter) splits
as `W.take k` (outer part, integrated on `[u, t]` anchored at `u`) and `W.drop k` (inner part,
on `[s, u]` anchored at `s`).  Valid for ALL real `s u t` (no ordering needed — everything is
signed interval integrals). -/
theorem DiscretePath.sigIntRev_chen (X : DiscretePath d N) :
    ∀ (W : List (Fin d)) (s u t : ℝ),
      X.sigIntRev s W t
        = ∑ k ∈ Finset.range (W.length + 1),
            X.sigIntRev u (W.take k) t * X.sigIntRev s (W.drop k) u := by
  intro W
  induction W with
  | nil =>
      intro s u t
      simp [DiscretePath.sigIntRev]
  | cons i W ih =>
      intro s u t
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (X.sigIntRev_intervalIntegrable s W i s u)
        (X.sigIntRev_intervalIntegrable s W i u t)
      have hcong : ∀ r, X.sigIntRev s W r * X.interpDeriv r i
          = ∑ k ∈ Finset.range (W.length + 1),
              X.sigIntRev s (W.drop k) u *
                (X.sigIntRev u (W.take k) r * X.interpDeriv r i) := by
        intro r
        rw [ih s u r, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring
      have hint : ∀ k ∈ Finset.range (W.length + 1), IntervalIntegrable
          (fun r => X.sigIntRev s (W.drop k) u *
            (X.sigIntRev u (W.take k) r * X.interpDeriv r i))
          MeasureTheory.volume u t :=
        fun k _ => (X.sigIntRev_intervalIntegrable u (W.take k) i u t).const_mul _
      calc
        X.sigIntRev s (i :: W) t =
            (∫ r in s..u, X.sigIntRev s W r * X.interpDeriv r i) +
              ∫ r in u..t, X.sigIntRev s W r * X.interpDeriv r i := by
          show (∫ r in s..t, _) = _
          rw [← hsplit]
        _ = X.sigIntRev s (i :: W) u +
            ∑ k ∈ Finset.range (W.length + 1),
              X.sigIntRev s (W.drop k) u * X.sigIntRev u (i :: W.take k) t := by
          congr 1
          rw [intervalIntegral.integral_congr (fun r _ => hcong r),
            intervalIntegral.integral_finsetSum hint]
          exact Finset.sum_congr rfl fun k _ => by
            rw [intervalIntegral.integral_const_mul]
            rfl
        _ = ∑ k ∈ Finset.range (W.length + 1 + 1),
              X.sigIntRev u ((i :: W).take k) t *
                X.sigIntRev s ((i :: W).drop k) u := by
          conv_rhs => rw [Finset.sum_range_succ']
          simp [List.take_succ_cons, List.drop_succ_cons, mul_comm, add_comm]
          simp [DiscretePath.sigIntRev]

/-- **Single-segment evaluation with endpoint parameter**: on segment `k`, anchored at the left
node, the coefficient is `(∏ letters) · (t − k)^{|W|} / |W|!` — the signature of one straight
segment.  Requires `t` in the closed segment. -/
theorem DiscretePath.sigIntRev_segment (X : DiscretePath d N) (k : Fin N) :
    ∀ (W : List (Fin d)) {t : ℝ},
      t ∈ Set.Icc ((k : ℕ) : ℝ) (((k : ℕ) : ℝ) + 1) →
      X.sigIntRev ((k : ℕ) : ℝ) W t
        = (W.map (X.incr k)).prod * (t - ((k : ℕ) : ℝ)) ^ W.length
            / (W.length.factorial : ℝ) := by
  intro W
  induction W with
  | nil =>
      intro t ht
      simp [DiscretePath.sigIntRev]
  | cons i W ih =>
      intro t ht
      have h_integrand :
          (∫ r in ((k : ℕ) : ℝ)..t,
            X.sigIntRev ((k : ℕ) : ℝ) W r * X.interpDeriv r i) =
          ∫ r in ((k : ℕ) : ℝ)..t,
            ((W.map (X.incr k)).prod *
                (r - ((k : ℕ) : ℝ)) ^ W.length /
                  (W.length.factorial : ℝ)) * X.incr k i := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume
          (((k : ℕ) : ℝ) + 1)] with r hrend
        intro hr
        rw [Set.uIoc_of_le ht.1] at hr
        have hr_closed : r ∈ Set.Icc ((k : ℕ) : ℝ) (((k : ℕ) : ℝ) + 1) :=
          ⟨hr.1.le, le_trans hr.2 ht.2⟩
        have hr_open : r ∈ Set.Ioo ((k : ℕ) : ℝ) (((k : ℕ) : ℝ) + 1) :=
          ⟨hr.1, lt_of_le_of_ne (le_trans hr.2 ht.2) hrend⟩
        rw [ih hr_closed, X.interpDeriv_eq_on_segment k i hr_open]
      calc
        X.sigIntRev ((k : ℕ) : ℝ) (i :: W) t =
            ∫ r in ((k : ℕ) : ℝ)..t,
              X.sigIntRev ((k : ℕ) : ℝ) W r * X.interpDeriv r i := rfl
        _ = ∫ r in ((k : ℕ) : ℝ)..t,
            ((W.map (X.incr k)).prod *
                (r - ((k : ℕ) : ℝ)) ^ W.length /
                  (W.length.factorial : ℝ)) * X.incr k i := h_integrand
        _ = ((W.map (X.incr k)).prod * X.incr k i /
              (W.length.factorial : ℝ)) *
            ∫ r in ((k : ℕ) : ℝ)..t,
              (r - ((k : ℕ) : ℝ)) ^ W.length := by
          rw [← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_congr
          intro r _
          ring
        _ = ((W.map (X.incr k)).prod * X.incr k i /
              (W.length.factorial : ℝ)) *
            ((t - ((k : ℕ) : ℝ)) ^ (W.length + 1) / (W.length + 1)) := by
          congr 1
          rw [intervalIntegral.integral_comp_sub_right
            (fun x : ℝ => x ^ W.length) ((k : ℕ) : ℝ)]
          simp [integral_pow]
        _ = (((i :: W).map (X.incr k)).prod *
              (t - ((k : ℕ) : ℝ)) ^ (i :: W).length) /
                ((i :: W).length.factorial : ℝ) := by
          simp only [List.map_cons, List.prod_cons, List.length_cons]
          rw [Nat.factorial_succ]
          push_cast
          have hfac : (W.length.factorial : ℝ) ≠ 0 := by positivity
          have hsucc : (W.length : ℝ) + 1 ≠ 0 := by positivity
          field_simp

end LeanCode
