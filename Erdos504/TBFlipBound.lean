import Erdos504.BooleanProjection

/-!
# One-step flip bounds for `TBConfig N (2 * n - 1)` (Reduction R)

Write `U = 2 ^ (n - 3)`. Fix a step `t`. Each vertex is flat at `t`
(`bWord C v t = bWord C v (t + 1)`), a `T → F` flipper (`flipTF`) or an `F → T` flipper
(`flipFT`); `nonflat` is the union of the two flipper sets.

* `card_flat_le` (R1): at most `2 ^ (n - 1) = 4U` vertices are flat at `t`.
* `card_le_four_mul_add_nonflat` (R2): `N ≤ 4U + |nonflat C t|`.
* `card_flipTF_le`, `card_flipFT_le` (R3): each flipper set has at most `U` vertices.
* `card_le_five_mul_of_nonflat_le` (TB-MIN-NF) and `card_le_five_mul_of_flipFT_empty`
  (TB-EMPTY-B): either hypothesis at one step gives `N ≤ 5U`.

All bounds come from the stride bucket `strideBucket_inj`. The last stride gap at a flat step is
fixed by antipodality, so `n - 2` gap bits and the bit `bWord C v t` identify a flat vertex. For
a flipper the step `t + 1` is flat, the bit is fixed and one more gap bit is fixed by the no-island
rule, so `n - 3` gap bits identify it.
-/

namespace Erdos504.Crossing

section TBFlipBound

variable {N : ℕ}

/-- `T → F` flippers at step `t`. -/
noncomputable def flipTF {M : ℕ} (C : TBConfig N M) (t : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun v => bWord C v t = true ∧ bWord C v (t + 1) = false

/-- `F → T` flippers at step `t`. -/
noncomputable def flipFT {M : ℕ} (C : TBConfig N M) (t : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun v => bWord C v t = false ∧ bWord C v (t + 1) = true

/-- Vertices whose canonical word changes between `t` and `t + 1`. -/
noncomputable def nonflat {M : ℕ} (C : TBConfig N M) (t : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun v => bWord C v t ≠ bWord C v (t + 1)

/-- The first `k` stride-2 gap bits of `bWord C v` after step `s`. -/
noncomputable def lowGaps {M : ℕ} (C : TBConfig N M) (v : Fin N) (s k : ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun j : Fin k => bWord C v (s + 1 + 2 * j.val) ≠ bWord C v (s + 3 + 2 * j.val)

/-- Equal first gap bits and an equal start bit give equal words at `s + 1 + 2 * j`, `j ≤ k`. -/
lemma stride_agree_of_lowGaps {M : ℕ} (C : TBConfig N M) {u v : Fin N} {s k : ℕ}
    (h0 : bWord C u (s + 1) = bWord C v (s + 1)) (hg : lowGaps C u s k = lowGaps C v s k) :
    ∀ j ≤ k, bWord C u (s + 1 + 2 * j) = bWord C v (s + 1 + 2 * j) := by
  intro j hj
  induction j with
  | zero => simpa using h0
  | succ j ih =>
    have hp := ih (by omega)
    have hm : (⟨j, by omega⟩ : Fin k) ∈ lowGaps C u s k ↔
        (⟨j, by omega⟩ : Fin k) ∈ lowGaps C v s k := by rw [hg]
    simp only [lowGaps, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    rw [show s + 1 + 2 * (j + 1) = s + 3 + 2 * j by ring]
    revert hp hm
    generalize bWord C u (s + 1 + 2 * j) = a
    generalize bWord C u (s + 3 + 2 * j) = b
    generalize bWord C v (s + 1 + 2 * j) = c
    generalize bWord C v (s + 3 + 2 * j) = d
    revert a b c d
    decide

/-- Two vertices flat at `s` with the same bit there and the same words at `s + 1 + 2 * j`
(`j ≤ n - 2`) are equal; the last stride gap is fixed by antipodality. -/
lemma eq_of_stride_agree {n : ℕ} (hn : 2 ≤ n) (C : TBConfig N (2 * n - 1)) (s : ℕ) {u v : Fin N}
    (hu : bWord C u s = bWord C u (s + 1)) (hv : bWord C v s = bWord C v (s + 1))
    (hb : bWord C u s = bWord C v s)
    (ha : ∀ j ≤ n - 2, bWord C u (s + 1 + 2 * j) = bWord C v (s + 1 + 2 * j)) : u = v := by
  have hM : 2 ≤ 2 * n - 1 := by omega
  refine strideBucket_inj hn C s hu hv hb (Finset.ext fun j => ?_)
  simp only [strideGaps, Finset.mem_filter, Finset.mem_univ, true_and]
  have h3 : bWord C u (s + 3 + 2 * j.val) = bWord C v (s + 3 + 2 * j.val) := by
    by_cases hj : j.val + 1 ≤ n - 2
    · rw [show s + 3 + 2 * j.val = s + 1 + 2 * (j.val + 1) by ring]; exact ha _ hj
    · rw [show s + 3 + 2 * j.val = s + (2 * n - 1) by omega, bWord_antipodal hM,
        bWord_antipodal hM, hb]
  rw [ha j.val (by omega), h3]

/-- **R1.** At most `2 ^ (n - 1)` vertices are flat at any step `t`. -/
theorem card_flat_le {n : ℕ} (hn : 2 ≤ n) (C : TBConfig N (2 * n - 1)) (t : ℕ) :
    (Finset.univ.filter (fun v : Fin N => bWord C v t = bWord C v (t + 1))).card ≤ 2 ^ (n - 1) := by
  calc _ ≤ (Finset.univ : Finset (Bool × Finset (Fin (n - 2)))).card := by
        refine Finset.card_le_card_of_injOn (fun v => (bWord C v t, lowGaps C v t (n - 2)))
          (fun _ _ => by simp) ?_
        intro u hu v hv huv
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
        simp only [Prod.mk.injEq] at huv
        refine eq_of_stride_agree hn C t hu hv huv.1
          (stride_agree_of_lowGaps C (by rw [← hu, ← hv, huv.1]) huv.2)
    _ = 2 ^ (n - 1) := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_finset,
        Fintype.card_fin, show n - 1 = n - 2 + 1 by omega, pow_succ, mul_comm]

/-- **R2.** `N ≤ 4U + |nonflat C t|` for every step `t`. -/
theorem card_le_four_mul_add_nonflat {n : ℕ} (hn : 3 ≤ n) (C : TBConfig N (2 * n - 1)) (t : ℕ) :
    N ≤ 4 * 2 ^ (n - 3) + (nonflat C t).card := by
  have hsub : (Finset.univ : Finset (Fin N)) ⊆
      Finset.univ.filter (fun v : Fin N => bWord C v t = bWord C v (t + 1)) ∪ nonflat C t := by
    intro v _
    by_cases h : bWord C v t = bWord C v (t + 1) <;> simp [nonflat, h]
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_univ, Fintype.card_fin] at hc
  have hf := card_flat_le (by omega) C t
  rw [show n - 1 = n - 3 + 2 by omega, pow_add] at hf
  omega

/-- **R3, generic side.** At most `U` vertices go from `c` at `t` to `!c` at `t + 1`. -/
lemma card_flip_le {n : ℕ} (hn : 3 ≤ n) (C : TBConfig N (2 * n - 1)) (t : ℕ) (c : Bool) :
    (Finset.univ.filter fun v : Fin N => bWord C v t = c ∧ bWord C v (t + 1) = !c).card ≤
      2 ^ (n - 3) := by
  have hM : 2 ≤ 2 * n - 1 := by omega
  -- A flipper is flat at `t + 1` with value `!c`, and its word is `!c` at `t + 2 * n - 2`.
  have hfacts : ∀ v : Fin N, bWord C v t = c → bWord C v (t + 1) = !c →
      bWord C v (t + 1 + 1) = !c ∧ bWord C v (t + 1 + 1 + 2 * (n - 2)) = !c := by
    intro v h0 h1
    have hper : bWord C v (t + 1 + 2 * (2 * n - 1) - 1) = c := by
      rw [show t + 1 + 2 * (2 * n - 1) - 1 = t + (2 * n - 1) + (2 * n - 1) by omega,
        bWord_antipodal hM, bWord_antipodal hM, Bool.not_not, h0]
    have hlast : bWord C v (t + 2 * (2 * n - 1) - 1) = c := by
      rcases bWord_no_island hM C v t with h | h
      · rw [h0, h1] at h; cases c <;> simp at h
      · rw [← h, h0]
    refine ⟨?_, ?_⟩
    · rcases bWord_no_island hM C v (t + 1) with h | h
      · rw [← h, h1]
      · rw [h1, hper] at h; cases c <;> simp at h
    · rw [show t + 2 * (2 * n - 1) - 1 = t + 1 + 1 + 2 * (n - 2) + (2 * n - 1) by omega,
        bWord_antipodal hM] at hlast
      rw [← hlast, Bool.not_not]
  calc _ ≤ (Finset.univ : Finset (Finset (Fin (n - 3)))).card := by
        refine Finset.card_le_card_of_injOn (fun v => lowGaps C v (t + 1) (n - 3))
          (fun _ _ => by simp) ?_
        intro u hu v hv huv
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
        obtain ⟨hu2, hu3⟩ := hfacts u hu.1 hu.2
        obtain ⟨hv2, hv3⟩ := hfacts v hv.1 hv.2
        have hag := stride_agree_of_lowGaps C (by rw [hu2, hv2]) huv
        refine eq_of_stride_agree (by omega) C (t + 1) (by rw [hu.2, hu2]) (by rw [hv.2, hv2])
          (by rw [hu.2, hv.2]) fun j hj => ?_
        by_cases hj' : j ≤ n - 3
        · exact hag j hj'
        · rw [show j = n - 2 by omega, hu3, hv3]
    _ = 2 ^ (n - 3) := by rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]

/-- **R3, `T → F` side.** -/
theorem card_flipTF_le {n : ℕ} (hn : 3 ≤ n) (C : TBConfig N (2 * n - 1)) (t : ℕ) :
    (flipTF C t).card ≤ 2 ^ (n - 3) :=
  card_flip_le hn C t true

/-- **R3, `F → T` side.** -/
theorem card_flipFT_le {n : ℕ} (hn : 3 ≤ n) (C : TBConfig N (2 * n - 1)) (t : ℕ) :
    (flipFT C t).card ≤ 2 ^ (n - 3) :=
  card_flip_le hn C t false

lemma nonflat_subset_flipTF_union_flipFT {M : ℕ} (C : TBConfig N M) (t : ℕ) :
    nonflat C t ⊆ flipTF C t ∪ flipFT C t := by
  intro v hv
  simp only [nonflat, flipTF, flipFT, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union] at hv ⊢
  revert hv
  cases bWord C v t <;> cases bWord C v (t + 1) <;> simp

/-- **TB-MIN-NF bound.** A step with at most `U` non-flat vertices gives `N ≤ 5U`. -/
theorem card_le_five_mul_of_nonflat_le {n : ℕ} (hn : 3 ≤ n) (C : TBConfig N (2 * n - 1))
    (h : ∃ t, (nonflat C t).card ≤ 2 ^ (n - 3)) : N ≤ 5 * 2 ^ (n - 3) := by
  obtain ⟨t, ht⟩ := h
  have := card_le_four_mul_add_nonflat hn C t
  omega

/-- **TB-EMPTY-B bound.** A step with no `F → T` flipper gives `N ≤ 5U`. -/
theorem card_le_five_mul_of_flipFT_empty {n : ℕ} (hn : 3 ≤ n) (C : TBConfig N (2 * n - 1))
    (h : ∃ t, flipFT C t = ∅) : N ≤ 5 * 2 ^ (n - 3) := by
  obtain ⟨t, ht⟩ := h
  refine card_le_five_mul_of_nonflat_le hn C ⟨t, ?_⟩
  have hc := (Finset.card_le_card (nonflat_subset_flipTF_union_flipFT C t)).trans
    (Finset.card_union_le _ _)
  rw [ht, Finset.card_empty] at hc
  exact hc.trans (by simpa using card_flipTF_le hn C t)

end TBFlipBound

end Erdos504.Crossing
