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

namespace LeanCode

open scoped BigOperators

variable {d N : ℕ}

/-- Product of the segment exponentials of the FIRST `m` segments (algebraic side of the
segment-induction; `m = N` recovers `sigTrunc`). -/
noncomputable def DiscretePath.partialProd (X : DiscretePath d N) (m M : ℕ) : TensorAlg d :=
  (((List.finRange N).take m).map fun k => segExp (X.incr k) M).prod

private lemma DiscretePath.partialProd_succ (X : DiscretePath d N) (M : ℕ)
    {m : ℕ} (hm : m < N) :
    X.partialProd (m + 1) M =
      X.partialProd m M * segExp (X.incr (⟨m, hm⟩ : Fin N)) M := by
  simp only [DiscretePath.partialProd, List.map_take]
  rw [List.prod_take_succ _ _ (by simpa using hm)]
  congr 1
  simp

/-- **R6 core induction.** For any truncation level `M ≥ |w|` and `m ≤ N` segments, the
integral signature over `[0, m]` equals the coefficient of the partial product. -/
theorem DiscretePath.sigInt_eq_partialProd (X : DiscretePath d N) (M : ℕ) :
    ∀ (m : ℕ), m ≤ N → ∀ (w : FreeMonoid (Fin d)), (FreeMonoid.toList w).length ≤ M →
      X.sigInt 0 ((m : ℕ) : ℝ) w = X.partialProd m M w := by
  classical
  intro m
  induction m with
  | zero =>
      intro hm w hw
      norm_num
      simp only [DiscretePath.partialProd, List.take_zero, List.map_nil, List.prod_nil,
        MonoidAlgebra.one_def, Finsupp.single_apply]
      simp [eq_comm]
  | succ m ih =>
      intro hm w hw
      have hmN : m < N := by omega
      let km : Fin N := ⟨m, hmN⟩
      let V := FreeMonoid.toList w
      let L := V.reverse
      let n := V.length
      have hLlen : L.length = n := by simp [L, n]
      have hnM : n ≤ M := by simpa [n, V] using hw
      have hmle : m ≤ N := by omega
      have hend : (((m + 1 : ℕ) : ℝ)) ∈
          Set.Icc (((km : Fin N) : ℕ) : ℝ) ((((km : Fin N) : ℕ) : ℝ) + 1) := by
        simp [km]
      calc
        X.sigInt 0 (((m + 1 : ℕ) : ℝ)) w =
            X.sigIntRev 0 L (((m + 1 : ℕ) : ℝ)) := by
              rfl
        _ = ∑ k ∈ Finset.range (n + 1),
              X.sigIntRev (m : ℝ) (L.take k) (((m + 1 : ℕ) : ℝ)) *
                X.sigIntRev 0 (L.drop k) (m : ℝ) := by
              simpa [hLlen] using
                (X.sigIntRev_chen L 0 (m : ℝ) (((m + 1 : ℕ) : ℝ)))
        _ = ∑ j ∈ Finset.range (n + 1),
              X.partialProd m M (FreeMonoid.ofList (V.take j)) *
                segExp (X.incr km) M (FreeMonoid.ofList (V.drop j)) := by
              rw [← Finset.sum_flip (n := n) (f := fun j =>
                X.partialProd m M (FreeMonoid.ofList (V.take j)) *
                  segExp (X.incr km) M (FreeMonoid.ofList (V.drop j)))]
              apply Finset.sum_congr rfl
              intro k hk
              have hkn : k ≤ n := by
                simp only [Finset.mem_range] at hk
                omega
              have htlen : (L.take k).length = k := by
                simp [List.length_take, hLlen, Nat.min_eq_left hkn]
              have hseg :
                  X.sigIntRev (m : ℝ) (L.take k) (((m + 1 : ℕ) : ℝ)) =
                    ((L.take k).map (X.incr km)).prod / (k.factorial : ℝ) := by
                rw [X.sigIntRev_segment km (L.take k) hend]
                simp [km, htlen]
              have hdrop :
                  X.sigIntRev 0 (L.drop k) (m : ℝ) =
                    X.partialProd m M (FreeMonoid.ofList ((L.drop k).reverse)) := by
                have hlen :
                    (FreeMonoid.toList (FreeMonoid.ofList ((L.drop k).reverse))).length ≤ M := by
                  simp only [FreeMonoid.toList_ofList, List.length_reverse, List.length_drop]
                  rw [hLlen]
                  exact (Nat.sub_le _ _).trans hnM
                simpa [DiscretePath.sigInt] using
                  (ih hmle (FreeMonoid.ofList ((L.drop k).reverse)) hlen)
              have hsegExp :
                  segExp (X.incr km) M (FreeMonoid.ofList (V.drop (n - k))) =
                    ((V.drop (n - k)).map (X.incr km)).prod / (k.factorial : ℝ) := by
                rw [segExp_coeff]
                · simp only [FreeMonoid.toList_ofList]
                  have hdropLen : (V.drop (n - k)).length = k := by
                    simp only [List.length_drop, n]
                    omega
                  rw [hdropLen]
                · simp only [FreeMonoid.toList_ofList, List.length_drop]
                  change n - (n - k) ≤ M
                  omega
              rw [hseg, hdrop, hsegExp]
              have htake : L.take k = (V.drop (n - k)).reverse := by
                simpa [L, n] using (List.take_reverse (xs := V) (i := k))
              have hdrop' : (L.drop k).reverse = V.take (n - k) := by
                simp [L, n, List.drop_reverse]
              rw [htake, hdrop']
              simp only [List.map_reverse, List.prod_reverse]
              ring
        _ = (X.partialProd m M * segExp (X.incr km) M) w := by
              simpa [V, n] using
                (coeff_mul_split (X.partialProd m M) (segExp (X.incr km) M) w).symm
        _ = X.partialProd (m + 1) M w := by
              rw [X.partialProd_succ M hmN]

private lemma DiscretePath.partialProd_all (X : DiscretePath d N) (M : ℕ) :
    X.partialProd N M = sigTrunc X M := by
  simp only [DiscretePath.partialProd, sigTrunc, List.map_take]
  rw [List.take_of_length_le (by simp)]

/-- **R6 MAIN THEOREM (the bridge): the iterated-integral signature of the PL interpolation
equals the algebraic (Chen-product) signature.**  This welds the analytic Def 2.4 world to the
discrete engine: `sigInt` (paper's iterated integrals, R4) and `sigFull` (segment-exponential
product, Phase B) are the same object. -/
theorem DiscretePath.sigInt_eq_sigFull (X : DiscretePath d N) (w : FreeMonoid (Fin d)) :
    X.sigInt 0 ((N : ℕ) : ℝ) w = sigFull X w := by
  rw [sigFull]
  have h := X.sigInt_eq_partialProd (FreeMonoid.length w) N le_rfl w (by rfl)
  rw [X.partialProd_all] at h
  exact h

/-- **Bonus corollary (truncation stability, closing an old informal claim):** for `|w| ≤ M`
the fixed-`M` truncated product already gives the full-signature coefficient. -/
theorem DiscretePath.sigTrunc_stable (X : DiscretePath d N) (M : ℕ)
    (w : FreeMonoid (Fin d)) (hw : (FreeMonoid.toList w).length ≤ M) :
    sigTrunc X M w = sigFull X w := by
  have hM := X.sigInt_eq_partialProd M N le_rfl w hw
  have hlen := X.sigInt_eq_partialProd (FreeMonoid.length w) N le_rfl w (by rfl)
  rw [X.partialProd_all] at hM hlen
  exact hM.symm.trans (by simpa [sigFull] using hlen)

end LeanCode

namespace LeanCode

open scoped BigOperators

/-- **R7 (Def A.1, the genuine `T^(N)`).** The truncated tensor algebra as an actual subspace of
`T(ℝ^d)`: elements supported on words of length `≤ N`.  (Until R7 the codebase carried only the
dimension count `truncDim`; this is the space itself.) -/
noncomputable def truncSubmodule (d N : ℕ) : Submodule ℝ (TensorAlg d) :=
  Finsupp.supported ℝ ℝ {w : FreeMonoid (Fin d) | (FreeMonoid.toList w).length ≤ N}

theorem mem_truncSubmodule_iff {d N : ℕ} (X : TensorAlg d) :
    X ∈ truncSubmodule d N ↔ ∀ w : FreeMonoid (Fin d), N < (FreeMonoid.toList w).length → X w = 0 := by
  change (↑X.support : Set (FreeMonoid (Fin d))) ⊆
      {w | (FreeMonoid.toList w).length ≤ N} ↔ _
  constructor
  · intro h w hw
    by_contra hX
    have hwmem : w ∈ (X.support : Set (FreeMonoid (Fin d))) := by
      simpa [Finsupp.mem_support_iff] using hX
    have hle : (FreeMonoid.toList w).length ≤ N := h hwmem
    omega
  · intro h w hw
    change (FreeMonoid.toList w).length ≤ N
    by_contra hn
    have hne : X w ≠ 0 := by simpa [Finsupp.mem_support_iff] using hw
    exact hne (h w (by omega))

/-- Truncation projection `π_N` : kill all coefficients above level `N`. -/
noncomputable def truncProj (N : ℕ) {d : ℕ} (X : TensorAlg d) : TensorAlg d :=
  Finsupp.filter (fun w => (FreeMonoid.toList w).length ≤ N) X

@[simp] theorem truncProj_apply {d N : ℕ} (X : TensorAlg d) (w : FreeMonoid (Fin d)) :
    truncProj N X w = if (FreeMonoid.toList w).length ≤ N then X w else 0 := by
  exact Finsupp.filter_apply _ _ _

theorem truncProj_mem {d N : ℕ} (X : TensorAlg d) : truncProj N X ∈ truncSubmodule d N := by
  rw [mem_truncSubmodule_iff]
  intro w hw
  rw [truncProj_apply, if_neg]
  omega

theorem truncProj_of_mem {d N : ℕ} {X : TensorAlg d} (hX : X ∈ truncSubmodule d N) :
    truncProj N X = X := by
  ext w
  rw [truncProj_apply]
  by_cases hw : (FreeMonoid.toList w).length ≤ N
  · rw [if_pos hw]
  · rw [if_neg hw]
    exact ((mem_truncSubmodule_iff X).mp hX w (by omega)).symm

/-- The truncation projection is additive (with `truncProj_smul`: `π_N` is linear, as in the
paper; needed downstream when `π_N` meets sums/expectations). -/
theorem truncProj_add {d N : ℕ} (X Y : TensorAlg d) :
    truncProj N (X + Y) = truncProj N X + truncProj N Y := by
  ext w
  simp only [truncProj_apply, Finsupp.add_apply]
  by_cases hw : (FreeMonoid.toList w).length ≤ N <;> simp [hw]

/-- The truncation projection commutes with scalar multiplication. -/
theorem truncProj_smul {d N : ℕ} (c : ℝ) (X : TensorAlg d) :
    truncProj N (c • X) = c • truncProj N X := by
  ext w
  simp only [truncProj_apply, Finsupp.smul_apply, smul_eq_mul]
  by_cases hw : (FreeMonoid.toList w).length ≤ N <;> simp [hw]

private def wordsLEEquiv (d N : ℕ) :
    {w : FreeMonoid (Fin d) // (FreeMonoid.toList w).length ≤ N} ≃
      (Σ k : Fin (N + 1), List.Vector (Fin d) k) where
  toFun w := ⟨⟨(FreeMonoid.toList w.1).length, Nat.lt_succ_of_le w.2⟩,
    ⟨FreeMonoid.toList w.1, rfl⟩⟩
  invFun p := ⟨p.2.1, by
    change p.2.1.length ≤ N
    have h1 := p.2.2
    have h2 := p.1.isLt
    omega⟩
  left_inv w := rfl
  right_inv := by
    rintro ⟨⟨k, hk⟩, ⟨v, hv⟩⟩
    have hv' : v.length = k := hv
    subst hv'
    rfl

/-- Words of length `≤ N` form a Fintype (length stratification). -/
noncomputable instance wordsLEFintype (d N : ℕ) :
    Fintype {w : FreeMonoid (Fin d) // (FreeMonoid.toList w).length ≤ N} :=
  Fintype.ofEquiv _ (wordsLEEquiv d N).symm

theorem card_words_le (d N : ℕ) :
    Fintype.card {w : FreeMonoid (Fin d) // (FreeMonoid.toList w).length ≤ N} = truncDim d N := by
  classical
  rw [Fintype.card_congr (wordsLEEquiv d N)]
  rw [Fintype.card_sigma]
  simp_rw [card_words_len]
  rw [Fin.sum_univ_eq_sum_range]
  rfl

/-- **R7 dimension theorem (Def A.1's dimension claim, now about the actual space):**
`dim T^(N)(ℝ^d) = ∑_{k=0}^N d^k`. -/
theorem finrank_truncSubmodule (d N : ℕ) :
    Module.finrank ℝ (truncSubmodule d N) = truncDim d N := by
  classical
  calc
    Module.finrank ℝ (truncSubmodule d N) =
        Module.finrank ℝ
          ({w : FreeMonoid (Fin d) // (FreeMonoid.toList w).length ≤ N} →₀ ℝ) :=
      (Finsupp.supportedEquivFinsupp
        {w : FreeMonoid (Fin d) | (FreeMonoid.toList w).length ≤ N}).finrank_eq
    _ = Fintype.card
          {w : FreeMonoid (Fin d) // (FreeMonoid.toList w).length ≤ N} :=
      Module.finrank_finsupp_self ℝ
    _ = truncDim d N := card_words_le d N

/-- **The paper's honest truncated signature `𝕏^{≤M}`** — the re-projected object (recall
`sigTrunc` alone is the UNPROJECTED product of truncated exponentials, with spurious
coefficients above level `M`; review R4 finding #3).  By `sigTrunc_stable` its coefficients
below the cut agree with the full signature. -/
noncomputable def DiscretePath.sigTruncProj (X : DiscretePath d N) (M : ℕ) : TensorAlg d :=
  truncProj M (sigTrunc X M)

theorem DiscretePath.sigTruncProj_mem (X : DiscretePath d N) (M : ℕ) :
    X.sigTruncProj M ∈ truncSubmodule d M := by
  exact truncProj_mem _

@[simp] theorem DiscretePath.sigTruncProj_apply (X : DiscretePath d N) (M : ℕ)
    (w : FreeMonoid (Fin d)) :
    X.sigTruncProj M w
      = if (FreeMonoid.toList w).length ≤ M then sigFull X w else 0 := by
  rw [DiscretePath.sigTruncProj, truncProj_apply]
  split_ifs with h
  · exact X.sigTrunc_stable M w h
  · rfl

end LeanCode
