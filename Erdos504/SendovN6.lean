import Erdos504.Main
import Erdos504.UniformStrideBound
import Erdos504.RotationAndCompression
import Erdos504.SendovN6Data

/-!
# Complete Pure-Kernel Proof of Sendov's Theorem for `n = 6` (`32 < N ≤ 64`)

For `M = 2 * 6 - 1 = 11`, `UniformStrideBound.lean` gives `|V₁| ≤ 11`, `|V₃| ≤ 27`, `|V₅| ≤ 3`,
hence `N ≤ 41`. Here we rule out `|V₃| = 27` in pure-kernel Lean (using only kernel reduction
and standard Lean foundations `[propext, Classical.choice, Quot.sound]`):

1. Every vertex in `V₃ = flipLayer C 3` realizes one of the `154` antipodal no-island
   `3`-flip periodic binary words on `ℤ/22ℤ`.
2. When `|V₃| = 27`, the `216 = 8 * 27` stride-2 flat incidences miss at most `4` of the
   `220 = 11 * 2 * C(5, 3)` buckets (`strideBucket_inj`), so at least `7` cuts `t ∈ Fin 11`
   have `0` holes.
3. By 11-cycle pigeonhole + `TBConfig.rotate`, rotating `C` makes either `{0, 1, 2}` or
   `{0, 1, 3, 4}` zero-hole cuts.
4. The certified pure-kernel trees `tree1` (Case 1, `814` nodes) and `tree2` (Case 2, `669`
   nodes) prove that every such `27`-word packing contains a cyclic shift `sh : Fin 22` of the
   single `5`-word singleton hinge `core0 = [19, 74, 5, 82, 128]`.
5. Rotating back by `22 - sh` yields `core0`, whose three forced short cyclic `(TB)` arcs
   `[21..7]`, `[7..13]`, `[13..21]` on `ℤ/22ℤ` have empty intersection with the domain of
   `(19, 74)`.
6. Hence `|V₃| ≤ 26`, `N ≤ 40`, and `Erdos504.sendov_n6` follows via `sendov_of_tb_bound`.
-/

namespace Erdos504.Crossing

namespace SendovN6

/-! ### Part 1: 11-bit word encoding and `pool(11, 3)` -/

lemma poolCode_complete (c : Fin 2048) (h : isValid3 c.val = true) :
    ∃ i : Fin 154, poolCode i = c.val := by
  have heq : 64 * (c.val / 64) + c.val % 64 = c.val := by omega
  have h1 := poolCode_findPool_split ⟨c.val / 64, by omega⟩ ⟨c.val % 64, by omega⟩
    (by dsimp only; rwa [heq])
  dsimp only at h1
  rw [heq] at h1
  exact ⟨findPool c.val, h1⟩

lemma poolCode_inj {i j : Fin 154} (h : poolCode i = poolCode j) : i = j := by
  have hi := findPool_poolCode i
  have hj := findPool_poolCode j
  rw [h] at hi
  exact hi.symm.trans hj

lemma mem_bucketsOf_iff (i : Fin 154) (b : Fin 220) :
    b ∈ bucketsOf i ↔ hits i b = true := by
  have h := mem_bucketsOf_split ⟨i.val / 11, by omega⟩ ⟨i.val % 11, by omega⟩
    ⟨b.val / 20, by omega⟩ ⟨b.val % 20, by omega⟩
  have hi : (⟨11 * (i.val / 11) + i.val % 11, by omega⟩ : Fin 154) = i := by
    ext; dsimp only; omega
  have hb : (⟨20 * (b.val / 20) + b.val % 20, by omega⟩ : Fin 220) = b := by
    ext; dsimp only; omega
  simpa only [hi, hb] using h

lemma mem_candsOf_iff (b : Fin 220) (i : Fin 154) :
    i ∈ candsOf b ↔ hits i b = true := by
  have h := mem_candsOf_split ⟨b.val / 20, by omega⟩ ⟨b.val % 20, by omega⟩
    ⟨i.val / 11, by omega⟩ ⟨i.val % 11, by omega⟩
  have hi : (⟨11 * (i.val / 11) + i.val % 11, by omega⟩ : Fin 154) = i := by
    ext; dsimp only; omega
  have hb : (⟨20 * (b.val / 20) + b.val % 20, by omega⟩ : Fin 220) = b := by
    ext; dsimp only; omega
  simpa only [hi, hb] using h

lemma hits_card_eight (i : Fin 154) :
    (Finset.univ.filter (fun b : Fin 220 => hits i b = true)).card = 8 := by
  have heq : Finset.univ.filter (fun b : Fin 220 => hits i b = true) = (bucketsOf i).toFinset := by
    ext b; simp [mem_bucketsOf_iff]
  rw [heq, List.toFinset_card_of_nodup (bucketsOf_nodup i), bucketsOf_length i]

/-- 11-bit integer code of a vertex's `bWord` in a `TBConfig N 11`. -/
noncomputable def wordCode (C : TBConfig N 11) (v : Fin N) : ℕ :=
  ∑ t ∈ Finset.range 11, if bWord C v t then 2 ^ t else 0

lemma sum_two_pow_lt (n : ℕ) (f : ℕ → Bool) :
    (∑ t ∈ Finset.range n, if f t then 2 ^ t else 0) < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    cases f n <;> simp <;> omega

lemma wordCode_lt (C : TBConfig N 11) (v : Fin N) : wordCode C v < 2048 := by
  simpa [wordCode] using sum_two_pow_lt 11 (fun t => bWord C v t)

lemma bitAt_sum_range (f : ℕ → Bool) {n k : ℕ} (hk : k < n) :
    bitAt (∑ t ∈ Finset.range n, if f t then 2 ^ t else 0) k = f k := by
  have hsplit :
      (∑ t ∈ Finset.range n, if f t then 2 ^ t else 0) =
      (∑ t ∈ Finset.range k, if f t then 2 ^ t else 0) +
      (if f k then 2 ^ k else 0) +
      (∑ t ∈ Finset.Ico (k + 1) n, if f t then 2 ^ t else 0) := by
    have h1 : Finset.range n = Finset.range (k + 1) ∪ Finset.Ico (k + 1) n := by
      ext t; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (k + 1)) (Finset.Ico (k + 1) n) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [Finset.mem_range, Finset.mem_Ico] at ht1 ht2
      omega
    rw [h1, Finset.sum_union hdisj, Finset.sum_range_succ]
  have hlow : (∑ t ∈ Finset.range k, if f t then 2 ^ t else 0) < 2 ^ k := sum_two_pow_lt k f
  have hhigh_dvd : 2 ^ (k + 1) ∣ (∑ t ∈ Finset.Ico (k + 1) n, if f t then 2 ^ t else 0) := by
    refine Finset.dvd_sum fun t ht => ?_
    simp only [Finset.mem_Ico] at ht
    cases f t
    · simp
    · simpa using Nat.pow_dvd_pow 2 ht.1
  obtain ⟨q, hq⟩ := hhigh_dvd
  rw [hsplit, hq]
  set lo := ∑ t ∈ Finset.range k, if f t then 2 ^ t else 0
  have hpow : 0 < 2 ^ k := Nat.pos_of_ne_zero (by positivity)
  unfold bitAt
  cases hfk : f k
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    have hrewrite : lo + 2 ^ (k + 1) * q = lo + 2 ^ k * (2 * q) := by rw [pow_succ]; ring
    rw [hrewrite, Nat.add_mul_div_left _ _ hpow, Nat.div_eq_of_lt hlow, zero_add]
    simp
  · simp only [↓reduceIte]
    have hrewrite : lo + 2 ^ k + 2 ^ (k + 1) * q = lo + 2 ^ k * (2 * q + 1) := by
      rw [pow_succ]; ring
    rw [hrewrite, Nat.add_mul_div_left _ _ hpow, Nat.div_eq_of_lt hlow, zero_add]
    simp

lemma sum_bitAt_eq {c : ℕ} (hc : c < 2048) :
    (∑ t ∈ Finset.range 11, if bitAt c t then 2 ^ t else 0) = c := by
  suffices h : ∀ n (x : ℕ), x < 2 ^ n →
      (∑ t ∈ Finset.range n, if bitAt x t then 2 ^ t else 0) = x from h 11 c hc
  intro n
  induction n with
  | zero => intro x hx; simp; omega
  | succ n ih =>
    intro x hx
    rw [Finset.sum_range_succ]
    have hlo : x % 2 ^ n < 2 ^ n := Nat.mod_lt x (by positivity)
    have hbit_lo : ∀ t ∈ Finset.range n, bitAt x t = bitAt (x % 2 ^ n) t := by
      intro t ht
      simp only [Finset.mem_range] at ht
      unfold bitAt
      have hdvd : 2 ^ (t + 1) ∣ 2 ^ n := Nat.pow_dvd_pow 2 (by omega)
      obtain ⟨q, hq⟩ := hdvd
      set a := x / 2 ^ n
      set b := x % 2 ^ n
      have h1 : x = b + 2 ^ t * (2 * q * a) := by
        have hdm : 2 ^ n * a + b = x := Nat.div_add_mod x (2 ^ n)
        calc x = 2 ^ n * a + b := hdm.symm
          _ = 2 ^ (t + 1) * q * a + b := by rw [hq]
          _ = b + 2 ^ t * (2 * q * a) := by rw [pow_succ]; ring
      have hpos : 0 < 2 ^ t := by positivity
      have h2 : x / 2 ^ t = b / 2 ^ t + 2 * q * a := by
        rw [h1, Nat.add_mul_div_left _ _ hpos]
      rw [h2, mul_assoc, Nat.add_mul_mod_self_left]
    have hsum_lo :
        (∑ t ∈ Finset.range n, if bitAt x t then 2 ^ t else 0) = x % 2 ^ n := by
      rw [Finset.sum_congr rfl (fun t ht => by rw [hbit_lo t ht])]
      exact ih (x % 2 ^ n) hlo
    rw [hsum_lo]
    have hq_le : x / 2 ^ n < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      simpa [pow_succ, mul_comm] using hx
    have hdiv := Nat.div_add_mod x (2 ^ n)
    unfold bitAt
    by_cases hq0 : x / 2 ^ n = 0
    · rw [hq0, mul_zero, zero_add] at hdiv
      simp [hq0, hdiv]
    · have hq1 : x / 2 ^ n = 1 :=
        Nat.le_antisymm (Nat.le_of_lt_succ hq_le) (Nat.pos_of_ne_zero hq0)
      rw [hq1, mul_one] at hdiv
      simp [hq1]
      omega

lemma halfBit_wordCode (C : TBConfig N 11) (v : Fin N) (t : ℕ) :
    halfBit (wordCode C v) t = bWord C v t := by
  have hM : 2 ≤ 11 := by omega
  have hmod := bWord_mod hM C v t
  rw [← hmod]
  unfold halfBit
  have hlt : t % 22 < 22 := Nat.mod_lt t (by omega)
  split_ifs with h11
  · unfold wordCode; exact bitAt_sum_range (fun s => bWord C v s) h11
  · have hk : t % 22 - 11 < 11 := by omega
    unfold wordCode
    rw [bitAt_sum_range (fun s => bWord C v s) hk]
    have hanti := bWord_antipodal hM C v (t % 22 - 11)
    rw [show t % 22 - 11 + 11 = t % 22 by omega] at hanti
    rw [hanti]

lemma wordCode_isValid3 (C : TBConfig N 11) {v : Fin N} (hv : v ∈ flipLayer C 3) :
    isValid3 (wordCode C v) = true := by
  have hM : 2 ≤ 11 := by omega
  simp only [flipLayer, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  unfold isValid3
  rw [Bool.and_eq_true]
  constructor
  · rw [beq_iff_eq]
    have hcnt :
        (List.range 11).countP (fun t => halfBit (wordCode C v) t != halfBit (wordCode C v) (t + 1)) =
        ((Finset.range 11).filter (fun t => bWord C v t ≠ bWord C v (t + 1))).card := by
      have h1 : ∀ t, (halfBit (wordCode C v) t != halfBit (wordCode C v) (t + 1)) =
          decide (bWord C v t ≠ bWord C v (t + 1)) := by
        intro t
        rw [halfBit_wordCode, halfBit_wordCode]
        cases bWord C v t <;> cases bWord C v (t + 1) <;> rfl
      simp_rw [h1]
      rw [List.countP_eq_length_filter]
      have hnd : (List.range 11).Nodup := List.nodup_range
      rw [← List.toFinset_card_of_nodup (hnd.filter _)]
      congr 1
      ext t
      simp [Finset.mem_filter, Finset.mem_range, List.mem_range]
    rw [hcnt]
    exact hv
  · rw [List.all_eq_true]
    intro t _
    rw [halfBit_wordCode, halfBit_wordCode, halfBit_wordCode]
    by_cases hfl : bWord C v t = bWord C v (t + 1)
    · simp [hfl]
    · have hni := bWord_no_island hM C v (t + 1)
      have hback : bWord C v (t + 1 + 2 * 11 - 1) = bWord C v t := by
        rw [← bWord_mod hM C v (t + 1 + 2 * 11 - 1),
            show (t + 1 + 2 * 11 - 1) % (2 * 11) = t % (2 * 11) by omega,
            bWord_mod hM]
      rw [hback] at hni
      have hnext : bWord C v (t + 1) = bWord C v (t + 2) := by
        rcases hni with h | h
        · exact h
        · exact absurd h.symm hfl
      simp [hnext]

lemma wordCode_mem_pool (C : TBConfig N 11) {v : Fin N} (hv : v ∈ flipLayer C 3) :
    ∃ i : Fin 154, wordCode C v = poolCode i := by
  obtain ⟨i, hi⟩ := poolCode_complete ⟨wordCode C v, wordCode_lt C v⟩ (wordCode_isValid3 C hv)
  exact ⟨i, hi.symm⟩

lemma wordCode_inj (C : TBConfig N 11) {u v : Fin N} (h : wordCode C u = wordCode C v) : u = v := by
  by_contra huv
  obtain ⟨r, _, hcases⟩ := bWord_sep (by omega : 2 ≤ 11) C huv
  have h1 : bWord C u r = bWord C v r := by
    rw [← halfBit_wordCode C u r, ← halfBit_wordCode C v r, h]
  rcases hcases with ⟨hu0, _, hv0, _⟩ | ⟨hu0, _, hv0, _⟩
  · rw [hu0, hv0] at h1; cases h1
  · rw [hu0, hv0] at h1; cases h1

/-! ### Part 2: Stride-2 bucket uniqueness and pairwise compatibility -/

lemma missPair_lt : ∀ p : Fin 10, (missPair p.val).1 < (missPair p.val).2 ∧ (missPair p.val).2 < 5 := by
  decide

/-- Two vertices in `V₃` hitting the same bucket `b : Fin 220` must be equal (`strideBucket_inj`). -/
lemma hits_unique_in_V3 (C : TBConfig N 11) {u v : Fin N}
    (hu : u ∈ flipLayer C 3) (hv : v ∈ flipLayer C 3)
    {i j : Fin 154} (hi : wordCode C u = poolCode i) (hj : wordCode C v = poolCode j)
    {b : Fin 220} (hbu : hits i b = true) (hbv : hits j b = true) : u = v := by
  let hC : TBConfig N (2 * 6 - 1) := C
  set t := b.val / 20
  set bit := ((b.val / 10) % 2 == 1)
  have hmp := missPair_lt ⟨b.val % 10, Nat.mod_lt _ (by omega)⟩
  dsimp only at hmp
  set m1 : Fin (6 - 1) := ⟨(missPair (b.val % 10)).1, by omega⟩
  set m2 : Fin (6 - 1) := ⟨(missPair (b.val % 10)).2, by omega⟩
  have hmne : m1 ≠ m2 := by
    intro heq
    have := congrArg Fin.val heq
    dsimp only [m1, m2] at this
    omega
  have decode_hit : ∀ (w : Fin N) (idx : Fin 154),
      w ∈ flipLayer C 3 → wordCode C w = poolCode idx → hits idx b = true →
      bWord hC w t = bWord hC w (t + 1) ∧ bWord hC w t = bit ∧
      strideGaps hC w t = (Finset.univ.erase m1).erase m2 := by
    intro w idx hw hidx hhb
    simp only [hits, Bool.and_eq_true, beq_iff_eq] at hhb
    obtain ⟨⟨⟨hfl, hbt⟩, hm1⟩, hm2⟩ := hhb
    rw [← hidx, halfBit_wordCode, halfBit_wordCode] at hfl
    rw [← hidx, halfBit_wordCode] at hbt
    rw [← hidx, halfBit_wordCode, halfBit_wordCode] at hm1
    rw [← hidx, halfBit_wordCode, halfBit_wordCode] at hm2
    refine ⟨hfl, hbt, ?_⟩
    have hcard : (strideGaps hC w t).card = 3 := by
      have hsc := strideGaps_card (n := 6) (by omega) hC w t hfl
      simp only [flipLayer, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact hsc.trans hw
    have hnot1 : m1 ∉ strideGaps hC w t := by
      simp only [strideGaps, Finset.mem_filter, Finset.mem_univ, true_and, not_not, m1]
      exact hm1
    have hnot2 : m2 ∉ strideGaps hC w t := by
      simp only [strideGaps, Finset.mem_filter, Finset.mem_univ, true_and, not_not, m2]
      exact hm2
    have hsub : strideGaps hC w t ⊆ (Finset.univ.erase m1).erase m2 := by
      intro x hx
      rw [Finset.mem_erase, Finset.mem_erase]
      exact ⟨fun h => hnot2 (h ▸ hx), fun h => hnot1 (h ▸ hx), Finset.mem_univ x⟩
    have hm2_mem : m2 ∈ (Finset.univ : Finset (Fin (6 - 1))).erase m1 := by
      rw [Finset.mem_erase]; exact ⟨hmne.symm, Finset.mem_univ m2⟩
    have hecard : ((Finset.univ.erase m1).erase m2 : Finset (Fin (6 - 1))).card = 3 := by
      rw [Finset.card_erase_of_mem hm2_mem, Finset.card_erase_of_mem (Finset.mem_univ m1),
          Finset.card_univ, Fintype.card_fin]
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  obtain ⟨hu_fl, hu_bt, hu_sg⟩ := decode_hit u i hu hi hbu
  obtain ⟨hv_fl, hv_bt, hv_sg⟩ := decode_hit v j hv hj hbv
  exact strideBucket_inj (n := 6) (by omega) hC t hu_fl hv_fl (hu_bt.trans hv_bt.symm)
    (hu_sg.trans hv_sg.symm)

lemma compatWord_of_distinct_V3 (C : TBConfig N 11) {u v : Fin N}
    (hu : u ∈ flipLayer C 3) (hv : v ∈ flipLayer C 3)
    {i j : Fin 154} (hi : wordCode C u = poolCode i) (hj : wordCode C v = poolCode j)
    (hij : i ≠ j) : compatWord i j = true := by
  have hM : 2 ≤ 11 := by omega
  have huv : u ≠ v := by
    intro h; subst h; exact hij (poolCode_inj (hi.symm.trans hj))
  unfold compatWord
  simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', List.any_eq_false,
    List.any_eq_true, decide_eq_true_eq]
  refine ⟨⟨hij, ?_⟩, ?_⟩
  · intro b hbi hbj
    have h1 := (mem_bucketsOf_iff i b).mp hbi
    have h2 := (mem_bucketsOf_iff j b).mp hbj
    exact huv (hits_unique_in_V3 C hu hv hi hj h1 h2)
  · obtain ⟨r, hr, hcases⟩ := bWord_sep hM C huv
    rcases hcases with ⟨hu0, hu1, hv0, hv1⟩ | ⟨hv0, hv1, hu0, hu1⟩
    · refine ⟨⟨r, by omega⟩, ?_, ?_⟩
      · rw [mem_flat1Of_iff, ← hi, halfBit_wordCode, halfBit_wordCode]; exact ⟨hu0, hu1⟩
      · rw [mem_flat0Of_iff, ← hj, halfBit_wordCode, halfBit_wordCode]; exact ⟨hv0, hv1⟩
    · refine ⟨⟨r + 11, by omega⟩, ?_, ?_⟩
      · rw [mem_flat1Of_iff, ← hi, halfBit_wordCode, halfBit_wordCode]
        dsimp only
        rw [bWord_antipodal hM C u r, show r + 11 + 1 = (r + 1) + 11 by omega,
            bWord_antipodal hM C u (r + 1), hu0, hu1]
        exact ⟨rfl, rfl⟩
      · rw [mem_flat0Of_iff, ← hj, halfBit_wordCode, halfBit_wordCode]
        dsimp only
        rw [bWord_antipodal hM C v r, show r + 11 + 1 = (r + 1) + 11 by omega,
            bWord_antipodal hM C v (r + 1), hv0, hv1]
        exact ⟨rfl, rfl⟩

/-! ### Part 3: Soundness of `checkTree` (`tree1` and `tree2`) -/

private lemma bucketDead_uncov {S : Finset (Fin 154)}
    (hcompat : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → compatWord i j = true)
    {chosen : List (Fin 154)} (hsub : ∀ c ∈ chosen, c ∈ S)
    {b : Fin 220} (hd : bucketDead chosen b = true) :
    ∀ i ∈ S, hits i b = false := by
  simp only [bucketDead, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
    List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at hd
  obtain ⟨huncov, hkill⟩ := hd
  intro i hiS
  by_contra hne
  have hib : hits i b = true := by cases hh : hits i b <;> simp_all
  have hic : i ∈ candsOf b := (mem_candsOf_iff b i).mpr hib
  obtain ⟨c, hc_mem, hc_bad⟩ := hkill i hic
  by_cases heq : i = c
  · subst heq
    exact huncov i hc_mem ((mem_bucketsOf_iff i b).mpr hib)
  · have hok := hcompat i hiS c (hsub c hc_mem) heq
    rw [hok] at hc_bad
    cases hc_bad

private lemma branchOk_pick {S : Finset (Fin 154)}
    (hcompat : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → compatWord i j = true)
    {chosen : List (Fin 154)} (hsub : ∀ c ∈ chosen, c ∈ S)
    {b : Fin 220} {allowed : List (Fin 154)}
    (hcov_b : ∃ i ∈ S, hits i b = true)
    (hok : branchOk chosen b allowed = true) :
    ∃ i ∈ allowed, i ∈ S := by
  simp only [branchOk, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
    List.all_eq_true, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at hok
  obtain ⟨huncov, hcov⟩ := hok
  obtain ⟨i, hiS, hib⟩ := hcov_b
  have hic : i ∈ candsOf b := (mem_candsOf_iff b i).mpr hib
  rcases hcov i hic with ⟨c, hc_mem, hc_bad⟩ | hmem
  · by_cases heq : i = c
    · subst heq
      exact absurd ((mem_bucketsOf_iff i b).mpr hib) (huncov i hc_mem)
    · have hokc := hcompat i hiS c (hsub c hc_mem) heq
      rw [hokc] at hc_bad
      cases hc_bad
  · exact ⟨i, hmem, hiS⟩

theorem checkTree_sound {S : Finset (Fin 154)} {zcuts : List ℕ}
    (hcompat : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → compatWord i j = true)
    (hholes : (Finset.univ.filter (fun b : Fin 220 => ∀ i ∈ S, hits i b = false)).card ≤ 4)
    (hz : ∀ b : Fin 220, b.val / 20 ∈ zcuts → ∃ i ∈ S, hits i b = true)
    (t : ECTree) :
    ∀ chosen : List (Fin 154), (∀ c ∈ chosen, c ∈ S) →
      checkTree zcuts chosen t = true →
      ∃ sh : Fin 22, ∀ x ∈ hingeShifted sh, x ∈ S := by
  have hcons : ∀ {chosen : List (Fin 154)} {i : Fin 154},
      (∀ c ∈ chosen, c ∈ S) → i ∈ S → ∀ c ∈ i :: chosen, c ∈ S := by
    intro chosen i hsub hi c hc
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact hi
    · exact hsub c hc'
  induction t with
  | hinge sh =>
    intro chosen hsub hchk
    refine ⟨sh, fun x hx => ?_⟩
    simp only [checkTree, List.all_eq_true, decide_eq_true_eq] at hchk
    exact hsub x (hchk x hx)
  | dead b =>
    intro chosen hsub hchk
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨i, hiS, hib⟩ := hz b hchk.1
    have hfalse := bucketDead_uncov hcompat hsub hchk.2 i hiS
    rw [hib] at hfalse; cases hfalse
  | holes5 b1 b2 b3 b4 b5 =>
    intro chosen hsub hchk
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h12, h23⟩, h34⟩, h45⟩, hd1⟩, hd2⟩, hd3⟩, hd4⟩, hd5⟩ := hchk
    let T : Finset (Fin 220) := {b1, b2, b3, b4, b5}
    have hTsub : T ⊆ Finset.univ.filter (fun b : Fin 220 => ∀ i ∈ S, hits i b = false) := by
      intro b hb
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hb with rfl | rfl | rfl | rfl | rfl
      · exact bucketDead_uncov hcompat hsub hd1
      · exact bucketDead_uncov hcompat hsub hd2
      · exact bucketDead_uncov hcompat hsub hd3
      · exact bucketDead_uncov hcompat hsub hd4
      · exact bucketDead_uncov hcompat hsub hd5
    have hTcard : T.card = 5 := by
      have hne : ∀ {x y : Fin 220}, x.val < y.val → x ≠ y := fun h heq => by
        subst heq; omega
      simp only [T]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne h45]
      · simp [hne h34, hne (lt_trans h34 h45)]
      · simp [hne h23, hne (lt_trans h23 h34), hne (lt_trans h23 (lt_trans h34 h45))]
      · simp [hne h12, hne (lt_trans h12 h23), hne (lt_trans h12 (lt_trans h23 h34)),
              hne (lt_trans h12 (lt_trans h23 (lt_trans h34 h45)))]
    have hle := Finset.card_le_card hTsub
    omega
  | br1 b i1 t1 ih1 =>
    intro chosen hsub hchk
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨i, hmem, hiS⟩ := branchOk_pick hcompat hsub (hz b hchk.1.1) hchk.1.2
    simp only [List.mem_singleton] at hmem; subst hmem
    exact ih1 (i :: chosen) (hcons hsub hiS) hchk.2
  | br2 b i1 t1 i2 t2 ih1 ih2 =>
    intro chosen hsub hchk
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨i, hmem, hiS⟩ := branchOk_pick hcompat hsub (hz b hchk.1.1.1) hchk.1.1.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact ih1 (i :: chosen) (hcons hsub hiS) hchk.1.2
    · exact ih2 (i :: chosen) (hcons hsub hiS) hchk.2
  | br3 b i1 t1 i2 t2 i3 t3 ih1 ih2 ih3 =>
    intro chosen hsub hchk
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨i, hmem, hiS⟩ := branchOk_pick hcompat hsub (hz b hchk.1.1.1.1) hchk.1.1.1.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact ih1 (i :: chosen) (hcons hsub hiS) hchk.1.1.2
    · exact ih2 (i :: chosen) (hcons hsub hiS) hchk.1.2
    · exact ih3 (i :: chosen) (hcons hsub hiS) hchk.2
  | br4 b i1 t1 i2 t2 i3 t3 i4 t4 ih1 ih2 ih3 ih4 =>
    intro chosen hsub hchk
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨i, hmem, hiS⟩ := branchOk_pick hcompat hsub (hz b hchk.1.1.1.1.1) hchk.1.1.1.1.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact ih1 (i :: chosen) (hcons hsub hiS) hchk.1.1.1.2
    · exact ih2 (i :: chosen) (hcons hsub hiS) hchk.1.1.2
    · exact ih3 (i :: chosen) (hcons hsub hiS) hchk.1.2
    · exact ih4 (i :: chosen) (hcons hsub hiS) hchk.2

/-! ### Part 4: Directed crossing times and single 5-word singleton-hinge refutation (`M = 11`) -/

def dirTime (C : TBConfig N 11) (x y : Fin N) : Fin 22 :=
  if x < y then ⟨(C.a x y).val, by have := (C.a x y).isLt; omega⟩
  else ⟨(C.a y x).val + 11, by have := (C.a y x).isLt; omega⟩

def edgeCompat (u v : Fin 154) (d : Fin 22) : Bool :=
  halfBit (poolCode u) d.val && halfBit (poolCode u) (d.val + 1) &&
  !halfBit (poolCode v) d.val && !halfBit (poolCode v) (d.val + 1)

def inShortArc (r s d : Fin 22) : Bool :=
  let L := (s.val + 22 - r.val) % 22
  if L == 11 then true
  else if L < 11 then (d.val + 22 - r.val) % 22 ≤ L
  else (d.val + 22 - s.val) % 22 ≤ 22 - L

lemma dirTime_edgeCompat (C : TBConfig N 11) {x y : Fin N} (hxy : x ≠ y)
    {u v : Fin 154} (hu : wordCode C x = poolCode u) (hv : wordCode C y = poolCode v) :
    edgeCompat u v (dirTime C x y) = true := by
  have hM : 2 ≤ 11 := by omega
  have hbits :
      bWord C x (dirTime C x y).val = true ∧ bWord C x ((dirTime C x y).val + 1) = true ∧
      bWord C y (dirTime C x y).val = false ∧ bWord C y ((dirTime C x y).val + 1) = false := by
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · have hd : (dirTime C x y).val = (C.a x y).val := by simp [dirTime, hlt]
      have ha : (C.a x y).val < 11 := (C.a x y).isLt
      have hrise : IsRise C x (C.a x y).val := by
        unfold IsRise
        rw [Nat.mod_eq_of_lt (by omega : (C.a x y).val < 2 * 11)]
        simp only [ha, ↓reduceIte]
        exact ⟨y, hlt, rfl⟩
      have hfall : IsFall C y (C.a x y).val := by
        unfold IsFall
        rw [Nat.mod_eq_of_lt (by omega : (C.a x y).val < 2 * 11)]
        simp only [ha, ↓reduceIte]
        exact ⟨x, hlt, rfl⟩
      obtain ⟨hx0, hx1⟩ := bWord_of_isRise hM C x _ hrise
      obtain ⟨hy0, hy1⟩ := bWord_of_isFall hM C y _ hfall
      rw [hd]; exact ⟨hx0, hx1, hy0, hy1⟩
    · have hnot : ¬ x < y := lt_asymm hgt
      have hd : (dirTime C x y).val = (C.a y x).val + 11 := by simp [dirTime, hnot]
      have ha : (C.a y x).val < 11 := (C.a y x).isLt
      have hrise : IsRise C x ((C.a y x).val + 11) := by
        unfold IsRise
        rw [Nat.mod_eq_of_lt (by omega : (C.a y x).val + 11 < 2 * 11)]
        simp only [show ¬ (C.a y x).val + 11 < 11 by omega, ↓reduceIte, Nat.add_sub_cancel]
        exact ⟨y, hgt, rfl⟩
      have hfall : IsFall C y ((C.a y x).val + 11) := by
        unfold IsFall
        rw [Nat.mod_eq_of_lt (by omega : (C.a y x).val + 11 < 2 * 11)]
        simp only [show ¬ (C.a y x).val + 11 < 11 by omega, ↓reduceIte, Nat.add_sub_cancel]
        exact ⟨x, hgt, rfl⟩
      obtain ⟨hx0, hx1⟩ := bWord_of_isRise hM C x _ hrise
      obtain ⟨hy0, hy1⟩ := bWord_of_isFall hM C y _ hfall
      rw [hd]; exact ⟨hx0, hx1, hy0, hy1⟩
  obtain ⟨hx0, hx1, hy0, hy1⟩ := hbits
  unfold edgeCompat
  rw [← hu, ← hv, halfBit_wordCode, halfBit_wordCode, halfBit_wordCode, halfBit_wordCode,
      hx0, hx1, hy0, hy1]
  rfl

private lemma inShortArc_between_fin11 :
    ∀ a b c : Fin 11, min a.val b.val ≤ c.val → c.val ≤ max a.val b.val →
      inShortArc ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ ⟨c.val, by omega⟩ = true := by
  decide

private lemma inShortArc_mix_lh_fin11 :
    ∀ a b c : Fin 11, min c.val b.val ≤ a.val → a.val ≤ max c.val b.val →
      inShortArc ⟨a.val, by omega⟩ ⟨b.val + 11, by omega⟩ ⟨c.val, by omega⟩ = true := by
  decide

private lemma inShortArc_mix_hl_fin11 :
    ∀ a b c : Fin 11, min a.val c.val ≤ b.val → b.val ≤ max a.val c.val →
      inShortArc ⟨a.val + 11, by omega⟩ ⟨b.val, by omega⟩ ⟨c.val, by omega⟩ = true := by
  decide

private lemma inShortArc_mix_lh_hi_fin11 :
    ∀ a b c : Fin 11, min c.val a.val ≤ b.val → b.val ≤ max c.val a.val →
      inShortArc ⟨a.val, by omega⟩ ⟨b.val + 11, by omega⟩ ⟨c.val + 11, by omega⟩ = true := by
  decide

private lemma inShortArc_mix_hl_hi_fin11 :
    ∀ a b c : Fin 11, min b.val c.val ≤ a.val → a.val ≤ max b.val c.val →
      inShortArc ⟨a.val + 11, by omega⟩ ⟨b.val, by omega⟩ ⟨c.val + 11, by omega⟩ = true := by
  decide

private lemma inShortArc_between_hi_fin11 :
    ∀ a b c : Fin 11, min b.val a.val ≤ c.val → c.val ≤ max b.val a.val →
      inShortArc ⟨a.val + 11, by omega⟩ ⟨b.val + 11, by omega⟩ ⟨c.val + 11, by omega⟩ = true := by
  decide

lemma dirTime_arc (C : TBConfig N 11) {x z y : Fin N}
    (hxz : x ≠ z) (hzy : z ≠ y) (hxy : x ≠ y) :
    inShortArc (dirTime C x z) (dirTime C z y) (dirTime C x y) = true := by
  rcases lt_or_gt_of_ne hxz with h1 | h1 <;>
  rcases lt_or_gt_of_ne hzy with h2 | h2 <;>
  rcases lt_or_gt_of_ne hxy with h3 | h3
  · simp only [dirTime, h1, h2, h3, ↓reduceIte]
    have htb := C.tb x z y h1 h2
    exact inShortArc_between_fin11 (C.a x z) (C.a z y) (C.a x y) htb.1 htb.2
  · exact absurd (lt_trans h1 h2) (lt_asymm h3)
  · simp only [dirTime, h1, lt_asymm h2, h3, ↓reduceIte]
    have htb := C.tb x y z h3 h2
    exact inShortArc_mix_lh_fin11 (C.a x z) (C.a y z) (C.a x y) htb.1 htb.2
  · simp only [dirTime, h1, lt_asymm h2, lt_asymm h3, ↓reduceIte]
    have htb := C.tb y x z h3 h1
    exact inShortArc_mix_lh_hi_fin11 (C.a x z) (C.a y z) (C.a y x) htb.1 htb.2
  · simp only [dirTime, lt_asymm h1, h2, h3, ↓reduceIte]
    have htb := C.tb z x y h1 h3
    exact inShortArc_mix_hl_fin11 (C.a z x) (C.a z y) (C.a x y) htb.1 htb.2
  · simp only [dirTime, lt_asymm h1, h2, lt_asymm h3, ↓reduceIte]
    have htb := C.tb z y x h2 h3
    exact inShortArc_mix_hl_hi_fin11 (C.a z x) (C.a z y) (C.a y x) htb.1 htb.2
  · exact absurd (lt_trans h2 h1) (lt_asymm h3)
  · simp only [dirTime, lt_asymm h1, lt_asymm h2, lt_asymm h3, ↓reduceIte]
    have htb := C.tb y z x h2 h1
    exact inShortArc_between_hi_fin11 (C.a z x) (C.a y z) (C.a y x) htb.1 htb.2

lemma core0_impossible (C : TBConfig N 11)
    (h : ∀ x ∈ core0, ∃ v : Fin N, wordCode C v = poolCode x) : False := by
  obtain ⟨xu, hxu⟩ := h 19 (by decide)
  obtain ⟨xv, hxv⟩ := h 74 (by decide)
  obtain ⟨x1, hx1⟩ := h 5 (by decide)
  obtain ⟨x2, hx2⟩ := h 82 (by decide)
  obtain ⟨x3, hx3⟩ := h 128 (by decide)
  have ne_of_code : ∀ {a b : Fin N} {ia ib : Fin 154},
      wordCode C a = poolCode ia → wordCode C b = poolCode ib → ia ≠ ib → a ≠ b := by
    intro a b ia ib ha hb hne hab
    subst hab
    exact hne (poolCode_inj (ha.symm.trans hb))
  have huv : xu ≠ xv := ne_of_code hxu hxv (by decide)
  have hu1 : xu ≠ x1 := ne_of_code hxu hx1 (by decide)
  have h1v : x1 ≠ xv := ne_of_code hx1 hxv (by decide)
  have hu2 : xu ≠ x2 := ne_of_code hxu hx2 (by decide)
  have h2v : x2 ≠ xv := ne_of_code hx2 hxv (by decide)
  have hu3 : xu ≠ x3 := ne_of_code hxu hx3 (by decide)
  have h3v : x3 ≠ xv := ne_of_code hx3 hxv (by decide)
  have dr1 : dirTime C xu x1 = 7 :=
    (by decide : ∀ d : Fin 22, edgeCompat 19 5 d = true → d = 7) _ (dirTime_edgeCompat C hu1 hxu hx1)
  have ds1 : dirTime C x1 xv = 21 :=
    (by decide : ∀ d : Fin 22, edgeCompat 5 74 d = true → d = 21) _ (dirTime_edgeCompat C h1v hx1 hxv)
  have dr2 : dirTime C xu x2 = 13 :=
    (by decide : ∀ d : Fin 22, edgeCompat 19 82 d = true → d = 13) _ (dirTime_edgeCompat C hu2 hxu hx2)
  have ds2 : dirTime C x2 xv = 7 :=
    (by decide : ∀ d : Fin 22, edgeCompat 82 74 d = true → d = 7) _ (dirTime_edgeCompat C h2v hx2 hxv)
  have dr3 : dirTime C xu x3 = 21 :=
    (by decide : ∀ d : Fin 22, edgeCompat 19 128 d = true → d = 21) _ (dirTime_edgeCompat C hu3 hxu hx3)
  have ds3 : dirTime C x3 xv = 13 :=
    (by decide : ∀ d : Fin 22, edgeCompat 128 74 d = true → d = 13) _ (dirTime_edgeCompat C h3v hx3 hxv)
  have hcompat := dirTime_edgeCompat C huv hxu hxv
  have ha1 := dirTime_arc C hu1 h1v huv
  have ha2 := dirTime_arc C hu2 h2v huv
  have ha3 := dirTime_arc C hu3 h3v huv
  rw [dr1, ds1] at ha1; rw [dr2, ds2] at ha2; rw [dr3, ds3] at ha3
  have hempty : ∀ d : Fin 22,
      !(edgeCompat 19 74 d && inShortArc 7 21 d && inShortArc 13 7 d && inShortArc 21 13 d) = true := by
    decide
  have hbot := hempty (dirTime C xu xv)
  rw [hcompat, ha1, ha2, ha3] at hbot
  cases hbot

lemma poolCode_lt : ∀ i : Fin 154, poolCode i < 2048 := by decide

lemma hingeShifted_impossible (hN : 2 ≤ N) (C : TBConfig N 11) (sh : Fin 22)
    (h : ∀ x ∈ hingeShifted sh, ∃ v : Fin N, wordCode C v = poolCode x) : False := by
  let k := 22 - sh.val
  let C' := C.rotate (by omega : 2 ≤ 11) k
  let eqv := C.rotateEquiv (by omega : 2 ≤ 11) k
  refine core0_impossible C' (fun x0 hx0 => ?_)
  obtain ⟨xsh, hxsh_mem, hrot⟩ := hingeShifted_rot sh x0 hx0
  obtain ⟨v, hv⟩ := h xsh hxsh_mem
  refine ⟨eqv v, ?_⟩
  unfold wordCode
  have hterm : ∀ t ∈ Finset.range 11, bWord C' (eqv v) t = bitAt (poolCode x0) t := by
    intro t ht
    simp only [Finset.mem_range] at ht
    rw [bWord_rotate (by omega : 2 ≤ 11) hN C k v t, ← halfBit_wordCode, hv]
    have hrt := hrot ⟨t, by omega⟩
    dsimp only at hrt
    rw [hrt]
    unfold halfBit
    have hm : t % 22 = t := Nat.mod_eq_of_lt (by omega)
    rw [hm, if_pos ht]
  rw [Finset.sum_congr rfl (fun t ht => by rw [hterm t ht])]
  exact sum_bitAt_eq (poolCode_lt x0)

/-! ### Part 5: Rotation invariance of `flipCount` and zero-hole cut transfer -/

lemma flipCount_rotate (hN : 2 ≤ N) (C : TBConfig N 11) (r : ℕ) (v : Fin N) :
    flipCount (C.rotate (by omega : 2 ≤ 11) r) (C.rotateEquiv (by omega : 2 ≤ 11) r v) =
    flipCount C v := by
  have hM : 2 ≤ 11 := by omega
  have h1 := flipCount_Ico hM C v r
  rw [← h1]
  unfold flipCount
  refine Finset.card_bij (fun t _ => t + r) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at ht ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [bWord_rotate hM hN C r v t, bWord_rotate hM hN C r v (t + 1),
        show t + 1 + r = t + r + 1 by omega] at ht
    exact ht.2
  · intro t1 _ t2 _ heq; omega
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_Ico] at hs
    refine ⟨s - r, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [bWord_rotate hM hN C r v (s - r), bWord_rotate hM hN C r v (s - r + 1),
        show s - r + r = s by omega, show s - r + 1 + r = s + 1 by omega]
    exact hs.2

end SendovN6

/-! ### Part 6: Main Theorems (`|V₃| ≤ 26`, `N ≤ 40`, and `Erdos504.sendov_n6`) -/

/-- **Sharp `M = 11, f = 3` layer bound:** every `TBConfig N 11` has `(flipLayer C 3).card ≤ 26`. -/
theorem flipLayer3_card_le_twentysix (C : TBConfig N 11) :
    (flipLayer C 3).card ≤ 26 := by
  classical
  have hle27 : (flipLayer C 3).card ≤ 27 := by
    have h := flipLayer_stride_bound (n := 6) (by omega) C 3
    have hch : Nat.choose (6 - 1) 3 = 10 := by decide
    rw [hch] at h
    omega
  by_contra hgt
  have hcard27 : (flipLayer C 3).card = 27 := by omega
  have hN : 2 ≤ N := by
    have hle := Finset.card_le_univ (flipLayer C 3)
    rw [Fintype.card_fin] at hle
    omega
  -- Helper: given any `D : TBConfig N 11` with `|V₃| = 27`, construct its `27`-word set `S`
  -- with pairwise `compatWord`, exact `4` uncovered buckets, and zero-hole cut characterization.
  have mk_pack : ∀ (D : TBConfig N 11), (flipLayer D 3).card = 27 →
      ∃ S : Finset (Fin 154),
        S.card = 27 ∧
        (∀ i ∈ S, ∃ v ∈ flipLayer D 3, SendovN6.wordCode D v = SendovN6.poolCode i) ∧
        (∀ v ∈ flipLayer D 3, ∃ i ∈ S, SendovN6.wordCode D v = SendovN6.poolCode i) ∧
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j → SendovN6.compatWord i j = true) ∧
        (Finset.univ.filter (fun b : Fin 220 => ∀ i ∈ S, SendovN6.hits i b = false)).card ≤ 4 := by
    intro D hD27
    let V3 := flipLayer D 3
    let idxOf : Fin N → Fin 154 := fun v =>
      if hv : v ∈ V3 then (SendovN6.wordCode_mem_pool D hv).choose else 0
    have hidx_spec : ∀ {v : Fin N} (hv : v ∈ V3),
        SendovN6.wordCode D v = SendovN6.poolCode (idxOf v) := by
      intro v hv; simp only [idxOf, dif_pos hv]; exact (SendovN6.wordCode_mem_pool D hv).choose_spec
    let S : Finset (Fin 154) := V3.image idxOf
    have hScard : S.card = 27 := by
      rw [Finset.card_image_of_injOn]
      · exact hD27
      · intro u hu v hv heq
        have h1 := hidx_spec hu; have h2 := hidx_spec hv; rw [heq] at h1
        exact SendovN6.wordCode_inj D (h1.trans h2.symm)
    have hmem_v : ∀ i ∈ S, ∃ v ∈ V3, SendovN6.wordCode D v = SendovN6.poolCode i := by
      intro i hi; simp only [S, Finset.mem_image] at hi
      obtain ⟨v, hv, rfl⟩ := hi; exact ⟨v, hv, hidx_spec hv⟩
    have hv_mem : ∀ v ∈ V3, ∃ i ∈ S, SendovN6.wordCode D v = SendovN6.poolCode i := by
      intro v hv; exact ⟨idxOf v, Finset.mem_image_of_mem idxOf hv, hidx_spec hv⟩
    have hcompat : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → SendovN6.compatWord i j = true := by
      intro i hi j hj hij
      obtain ⟨u, hu, hiu⟩ := hmem_v i hi
      obtain ⟨v, hv, hjv⟩ := hmem_v j hj
      exact SendovN6.compatWord_of_distinct_V3 D hu hv hiu hjv hij
    have hle1 : ∀ b : Fin 220, (S.filter (fun i => SendovN6.hits i b = true)).card ≤ 1 := by
      intro b
      refine Finset.card_le_one.mpr fun i hi j hj => ?_
      simp only [Finset.mem_filter] at hi hj
      obtain ⟨u, hu, hiu⟩ := hmem_v i hi.1
      obtain ⟨v, hv, hjv⟩ := hmem_v j hj.1
      have huv := SendovN6.hits_unique_in_V3 D hu hv hiu hjv hi.2 hj.2
      subst huv; exact SendovN6.poolCode_inj (hiu.symm.trans hjv)
    have hsum216 : ∑ b : Fin 220, (S.filter (fun i => SendovN6.hits i b = true)).card = 216 := by
      have hcomm :
          ∑ b : Fin 220, (S.filter (fun i => SendovN6.hits i b = true)).card =
          ∑ i ∈ S, (Finset.univ.filter (fun b : Fin 220 => SendovN6.hits i b = true)).card := by
        simp only [Finset.card_filter]; exact Finset.sum_comm
      rw [hcomm]
      have heach : ∀ i ∈ S,
          (Finset.univ.filter (fun b : Fin 220 => SendovN6.hits i b = true)).card = 8 :=
        fun i _ => SendovN6.hits_card_eight i
      rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, hScard]
    let missed := Finset.univ.filter (fun b : Fin 220 => ∀ i ∈ S, SendovN6.hits i b = false)
    let hitSet := Finset.univ.filter (fun b : Fin 220 => ¬ ∀ i ∈ S, SendovN6.hits i b = false)
    have htot : missed.card + hitSet.card = 220 := by
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin 220)))
        (p := fun b : Fin 220 => ∀ i ∈ S, SendovN6.hits i b = false)
      rw [Finset.card_univ, Fintype.card_fin] at h
      exact h
    have hhit_ge : 216 ≤ hitSet.card := by
      have hsum_le : ∑ b : Fin 220, (S.filter (fun i => SendovN6.hits i b = true)).card ≤
          ∑ b : Fin 220, if b ∈ hitSet then 1 else 0 := by
        refine Finset.sum_le_sum fun b _ => ?_
        by_cases hb : b ∈ hitSet
        · rw [if_pos hb]; exact hle1 b
        · rw [if_neg hb]
          have hall : ∀ i ∈ S, SendovN6.hits i b = false := by
            simp only [hitSet, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hb
            exact hb
          have hemp : S.filter (fun i => SendovN6.hits i b = true) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro i hi; rw [hall i hi]; simp
          rw [hemp, Finset.card_empty]
      rw [hsum216] at hsum_le
      simpa [Finset.sum_boole] using hsum_le
    exact ⟨S, hScard, hmem_v, hv_mem, hcompat, show missed.card ≤ 4 by omega⟩
  -- Build initial packing `S0` on `C` and find a rotation `r : Fin 11` placing `{0,1,2}` or `{0,1,3,4}` at 0-hole cuts!
  obtain ⟨S0, _, hmem0, _, _, hholes0⟩ := mk_pack C hcard27
  let goodCutProp : ℕ → Prop := fun t =>
    ∀ b : Fin 220, b.val / 20 = t % 11 → ∃ i ∈ S0, SendovN6.hits i b = true
  let isGoodCut : ℕ → Bool := fun t =>
    @decide (goodCutProp t) (Classical.propDecidable _)
  let badCuts := (Finset.range 11).filter (fun t => isGoodCut t = false)
  have hbad_le4 : badCuts.card ≤ 4 := by
    let missed0 := Finset.univ.filter (fun b : Fin 220 => ∀ i ∈ S0, SendovN6.hits i b = false)
    have hex_b : ∀ t ∈ badCuts, ∃ b ∈ missed0, b.val / 20 = t := by
      intro t ht
      simp only [badCuts, Finset.mem_filter, Finset.mem_range, isGoodCut, goodCutProp,
        decide_eq_false_iff_not, not_forall, not_exists, not_and] at ht
      obtain ⟨ht11, b, hbt, hno⟩ := ht
      refine ⟨b, ?_, by rwa [Nat.mod_eq_of_lt ht11] at hbt⟩
      simp only [missed0, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i hi; cases hh : SendovN6.hits i b <;> simp_all
    let pick : ℕ → Fin 220 := fun t => if ht : t ∈ badCuts then (hex_b t ht).choose else 0
    have hcard_le : badCuts.card ≤ missed0.card := by
      refine Finset.card_le_card_of_injOn pick ?_ ?_
      · intro t ht
        simp only [Finset.mem_coe] at ht ⊢
        dsimp only [pick]
        rw [dif_pos ht]
        exact (hex_b t ht).choose_spec.1
      · intro t1 ht1 t2 ht2 heq
        simp only [Finset.mem_coe] at ht1 ht2
        have h1 : (pick t1).val / 20 = t1 := by dsimp only [pick]; rw [dif_pos ht1]; exact (hex_b t1 ht1).choose_spec.2
        have h2 : (pick t2).val / 20 = t2 := by dsimp only [pick]; rw [dif_pos ht2]; exact (hex_b t2 ht2).choose_spec.2
        rw [heq] at h1; exact h1.symm.trans h2
    exact le_trans hcard_le hholes0
  let mask := ∑ t ∈ Finset.range 11, if isGoodCut t then 2 ^ t else 0
  have hmask_lt : mask < 2048 := SendovN6.sum_two_pow_lt 11 isGoodCut
  have hbit_mask : ∀ t < 11, SendovN6.bitAt mask t = isGoodCut t := fun t ht =>
    SendovN6.bitAt_sum_range isGoodCut ht
  have hcnt_ge7 : 7 ≤ (List.range 11).countP (fun t => SendovN6.bitAt mask t) := by
    have hcnt_eq :
        (List.range 11).countP (fun t => SendovN6.bitAt mask t) =
        ((Finset.range 11).filter (fun t => isGoodCut t = true)).card := by
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
      congr 1; ext t
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨ht, hb⟩; exact ⟨ht, by rwa [← hbit_mask t ht]⟩
      · rintro ⟨ht, hb⟩; exact ⟨ht, by rwa [hbit_mask t ht]⟩
    rw [hcnt_eq]
    have htot := Finset.card_filter_add_card_filter_not
      (s := Finset.range 11) (p := fun t => isGoodCut t = true)
    rw [Finset.card_range] at htot
    have hbc : badCuts = (Finset.range 11).filter (fun t => ¬ isGoodCut t = true) := by
      ext t; simp [badCuts]
    rw [← hbc] at htot
    omega
  have hpat : SendovN6.hasPattern11 mask = true := by
    have heq : 64 * (mask / 64) + mask % 64 = mask := by omega
    have h := SendovN6.pigeonhole11_split ⟨mask / 64, by omega⟩ ⟨mask % 64, by omega⟩
      (by dsimp only; rwa [heq])
    dsimp only at h; rwa [heq] at h
  simp only [SendovN6.hasPattern11, List.any_eq_true, List.mem_finRange, true_and,
    Bool.or_eq_true, List.all_eq_true] at hpat
  obtain ⟨r, hr_pat⟩ := hpat
  -- Rotate `C` by `r.val`!
  let C' := C.rotate (by omega : 2 ≤ 11) r.val
  let eqv := C.rotateEquiv (by omega : 2 ≤ 11) r.val
  have hcard27' : (flipLayer C' 3).card = 27 := by
    rw [← hcard27]
    refine Finset.card_bij (fun v _ => eqv.symm v) ?_ ?_ ?_
    · intro v hv
      simp only [flipLayer, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      have hfl := SendovN6.flipCount_rotate hN C r.val (eqv.symm v)
      have heq : C.rotateEquiv (by omega : 2 ≤ 11) r.val (eqv.symm v) = v := eqv.apply_symm_apply v
      rw [heq] at hfl
      exact hfl.symm.trans hv
    · intro u _ v _ heq; exact eqv.symm.injective heq
    · intro u hu
      refine ⟨eqv u, ?_, eqv.symm_apply_apply u⟩
      simp only [flipLayer, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact (SendovN6.flipCount_rotate hN C r.val u).trans hu
  obtain ⟨S', _, hmem', hv', hcompat', hholes'⟩ := mk_pack C' hcard27'
  -- Transfer zero-hole cut property from `C` at `(t + r) % 11` to `C'` at `t`!
  have htransfer : ∀ t < 11, isGoodCut ((r.val + t) % 11) = true →
      ∀ b : Fin 220, b.val / 20 = t → ∃ i ∈ S', SendovN6.hits i b = true := by
    intro t ht hgood b hbt
    have hM : 2 ≤ 11 := by omega
    set bit := ((b.val / 10) % 2 == 1)
    set p := b.val % 10
    set t0 := (r.val + t) % 11
    set bit0 : Bool := if t + r.val < 11 then bit else !bit
    have ht0_lt : t0 < 11 := Nat.mod_lt _ (by omega)
    have hp_lt : p < 10 := Nat.mod_lt _ (by omega)
    have hb0_lt : 20 * t0 + (if bit0 then 10 else 0) + p < 220 := by
      cases bit0 <;> simp <;> omega
    let b0 : Fin 220 := ⟨20 * t0 + (if bit0 then 10 else 0) + p, hb0_lt⟩
    have hb0_div20 : b0.val / 20 = t0 := by
      dsimp only [b0]; cases bit0 <;> simp <;> omega
    have hb0_t : b0.val / 20 = t0 % 11 := by
      rw [hb0_div20, Nat.mod_eq_of_lt ht0_lt]
    simp only [isGoodCut, goodCutProp, decide_eq_true_eq] at hgood
    obtain ⟨i0, hi0S, hi0_hit⟩ := hgood b0 hb0_t
    obtain ⟨v, hv, hvc⟩ := hmem0 i0 hi0S
    have hv'mem : eqv v ∈ flipLayer C' 3 := by
      simp only [flipLayer, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact (SendovN6.flipCount_rotate hN C r.val v).trans hv
    obtain ⟨i', hi'S, hi'c⟩ := hv' (eqv v) hv'mem
    refine ⟨i', hi'S, ?_⟩
    simp only [SendovN6.hits, Bool.and_eq_true, beq_iff_eq] at hi0_hit ⊢
    obtain ⟨⟨⟨hfl0, hbt0⟩, hm1_0⟩, hm2_0⟩ := hi0_hit
    rw [← hvc, SendovN6.halfBit_wordCode, SendovN6.halfBit_wordCode] at hfl0
    rw [← hvc, SendovN6.halfBit_wordCode] at hbt0
    rw [← hvc, SendovN6.halfBit_wordCode, SendovN6.halfBit_wordCode] at hm1_0
    rw [← hvc, SendovN6.halfBit_wordCode, SendovN6.halfBit_wordCode] at hm2_0
    have hb0_mod10 : b0.val % 10 = p := by
      dsimp only [b0]; cases bit0 <;> simp <;> omega
    have hb0_bit : ((b0.val / 10) % 2 == 1) = bit0 := by
      dsimp only [b0]; cases bit0 <;> simp <;> omega
    rw [hb0_div20] at hfl0 hbt0 hm1_0 hm2_0
    rw [hb0_bit] at hbt0
    rw [hb0_mod10] at hm1_0 hm2_0
    rw [← hi'c, SendovN6.halfBit_wordCode, SendovN6.halfBit_wordCode,
        SendovN6.halfBit_wordCode, SendovN6.halfBit_wordCode,
        SendovN6.halfBit_wordCode, SendovN6.halfBit_wordCode]
    rw [hbt]
    have hsh : ∀ k, bWord C' (eqv v) (t + k) =
        if t + r.val < 11 then bWord C v (t0 + k) else !bWord C v (t0 + k) := by
      intro k
      rw [bWord_rotate hM hN C r.val v (t + k)]
      split_ifs with hlt11
      · have : t + k + r.val = t0 + k := by omega
        rw [this]
      · have : t + k + r.val = (t0 + k) + 11 := by omega
        rw [this, bWord_antipodal hM]
    have h0 := hsh 0; simp only [add_zero] at h0
    have h1 := hsh 1
    have ha1 := hsh (1 + 2 * (SendovN6.missPair (b.val % 10)).1)
    have ha2 := hsh (3 + 2 * (SendovN6.missPair (b.val % 10)).1)
    have hb1 := hsh (1 + 2 * (SendovN6.missPair (b.val % 10)).2)
    have hb2 := hsh (3 + 2 * (SendovN6.missPair (b.val % 10)).2)
    have h_eq1 : t + 1 + 2 * (SendovN6.missPair (b.val % 10)).1 =
        t + (1 + 2 * (SendovN6.missPair (b.val % 10)).1) := by omega
    have h_eq2 : t + 3 + 2 * (SendovN6.missPair (b.val % 10)).1 =
        t + (3 + 2 * (SendovN6.missPair (b.val % 10)).1) := by omega
    have h_eq3 : t + 1 + 2 * (SendovN6.missPair (b.val % 10)).2 =
        t + (1 + 2 * (SendovN6.missPair (b.val % 10)).2) := by omega
    have h_eq4 : t + 3 + 2 * (SendovN6.missPair (b.val % 10)).2 =
        t + (3 + 2 * (SendovN6.missPair (b.val % 10)).2) := by omega
    rw [h_eq1, h_eq2, h_eq3, h_eq4, h0, h1, ha1, ha2, hb1, hb2]
    dsimp only [bit, bit0, p] at *
    split_ifs at hbt0 ⊢
    · exact ⟨⟨⟨hfl0, hbt0⟩,
        by rw [← add_assoc, ← add_assoc]; exact hm1_0⟩,
        by rw [← add_assoc, ← add_assoc]; exact hm2_0⟩
    · exact ⟨⟨⟨by rw [hfl0], by rw [hbt0, Bool.not_not]⟩,
        by rw [← add_assoc, ← add_assoc, hm1_0]⟩,
        by rw [← add_assoc, ← add_assoc, hm2_0]⟩
  -- Apply Case 1 (`tree1`) or Case 2 (`tree2`) to force a shifted hinge in `S'` -> contradiction!
  rcases hr_pat with hc1 | hc2
  · have hz1 : ∀ b : Fin 220, b.val / 20 ∈ [0, 1, 2] → ∃ i ∈ S', SendovN6.hits i b = true := by
      intro b hb
      have hbt : b.val / 20 < 11 := by omega
      have hgood : isGoodCut ((r.val + b.val / 20) % 11) = true := by
        rw [← hbit_mask _ (Nat.mod_lt _ (by omega))]
        exact hc1 (b.val / 20) hb
      exact htransfer (b.val / 20) hbt hgood b rfl
    obtain ⟨sh, hsh⟩ := SendovN6.checkTree_sound hcompat' hholes' hz1 SendovN6.tree1 []
      (fun _ h => absurd h (List.not_mem_nil)) SendovN6.tree1_valid
    exact SendovN6.hingeShifted_impossible hN C' sh (fun x hx => by
      obtain ⟨v, _, hv⟩ := hmem' x (hsh x hx); exact ⟨v, hv⟩)
  · have hz2 : ∀ b : Fin 220, b.val / 20 ∈ [0, 1, 3, 4] → ∃ i ∈ S', SendovN6.hits i b = true := by
      intro b hb
      have hbt : b.val / 20 < 11 := by omega
      have hgood : isGoodCut ((r.val + b.val / 20) % 11) = true := by
        rw [← hbit_mask _ (Nat.mod_lt _ (by omega))]
        exact hc2 (b.val / 20) hb
      exact htransfer (b.val / 20) hbt hgood b rfl
    obtain ⟨sh, hsh⟩ := SendovN6.checkTree_sound hcompat' hholes' hz2 SendovN6.tree2 []
      (fun _ h => absurd h (List.not_mem_nil)) SendovN6.tree2_valid
    exact SendovN6.hingeShifted_impossible hN C' sh (fun x hx => by
      obtain ⟨v, _, hv⟩ := hmem' x (hsh x hx); exact ⟨v, hv⟩)

/-- **Exact `n = 6` (`M = 11`) `TBConfig` bound:** every `TBConfig N 11` satisfies `N ≤ 40`. -/
theorem tbConfig_card_le_forty (C : TBConfig N 11) : N ≤ 40 := by
  have h1 : (flipLayer C 1).card ≤ 11 := flipLayer_one_card_le (n := 6) (by omega) C
  have h3 : (flipLayer C 3).card ≤ 26 := flipLayer3_card_le_twentysix C
  have h5 : (flipLayer C 5).card ≤ 3 := flipLayer_top_card_le_three (n := 6) (by omega) C
  have hunion : (Finset.univ : Finset (Fin N)) ⊆
      flipLayer C 1 ∪ flipLayer C 3 ∪ flipLayer C 5 := by
    intro v _
    obtain ⟨k, hk⟩ := flipCount_odd (by omega : 2 ≤ 11) C v
    have hle5 : flipCount C v ≤ 5 := by
      let hC : TBConfig N (2 * 6 - 1) := C
      have hsb := flipLayer_stride_bound (n := 6) (by omega) hC (flipCount C v)
      have hv : v ∈ flipLayer hC (flipCount C v) := by simp [flipLayer]; rfl
      have hpos : 1 ≤ (flipLayer hC (flipCount C v)).card := Finset.card_pos.mpr ⟨v, hv⟩
      have hle11 : flipCount C v ≤ 11 := by
        unfold flipCount
        calc ((Finset.range 11).filter _).card ≤ (Finset.range 11).card := Finset.card_filter_le _ _
          _ = 11 := Finset.card_range 11
      have hne11 : flipCount C v ≠ 11 := by
        intro heq11
        have hall : ∀ t ∈ Finset.range 11, bWord C v t ≠ bWord C v (t + 1) := by
          have hsub : (Finset.range 11).filter (fun t => bWord C v t ≠ bWord C v (t + 1)) = Finset.range 11 :=
            Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [Finset.card_range]; exact heq11.ge)
          intro t ht; rw [← hsub, Finset.mem_filter] at ht; exact ht.2
        have hni := bWord_no_island (by omega : 2 ≤ 11) C v 1
        have hback : bWord C v (1 + 2 * 11 - 1) = bWord C v 0 := by
          rw [← bWord_mod (by omega : 2 ≤ 11) C v (1 + 2 * 11 - 1),
              show (1 + 2 * 11 - 1) % (2 * 11) = 0 % (2 * 11) by omega, bWord_mod (by omega)]
        rw [hback] at hni
        rcases hni with h | h
        · exact hall 1 (by simp) h
        · exact hall 0 (by simp) h.symm
      by_contra hgt5
      have hzero : Nat.choose (6 - 1) (flipCount C v) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      rw [hzero, mul_zero] at hsb
      have hmp : 0 < (2 * 6 - 1 - flipCount C v) * (flipLayer hC (flipCount C v)).card :=
        Nat.mul_pos (by omega) (by omega)
      omega
    have hcases : flipCount C v = 1 ∨ flipCount C v = 3 ∨ flipCount C v = 5 := by omega
    simp only [Finset.mem_union, flipLayer, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  calc N = (Finset.univ : Finset (Fin N)).card := (Fintype.card_fin N).symm
    _ ≤ (flipLayer C 1 ∪ flipLayer C 3 ∪ flipLayer C 5).card := Finset.card_le_card hunion
    _ ≤ (flipLayer C 1 ∪ flipLayer C 3).card + (flipLayer C 5).card := Finset.card_union_le _ _
    _ ≤ (flipLayer C 1).card + (flipLayer C 3).card + (flipLayer C 5).card := by
        have := Finset.card_union_le (flipLayer C 1) (flipLayer C 3); omega
    _ ≤ 11 + 26 + 3 := by omega
    _ = 40 := by omega

end Erdos504.Crossing

namespace Erdos504

open Real

/-- **Sendov (1995), complete for `n = 6`** (`32 < N ≤ 64`), including the previously open
Band 2 lower-half threshold `N = 41`, proved in pure-kernel Lean. -/
theorem sendov_n6 {N : ℕ} (h1 : 2 ^ (6 - 1) < N) (h2 : N ≤ 2 ^ 6) :
    minimaxAngle N =
      if 2 ^ (6 - 1) + 2 ^ (6 - 3) < N then (1 - 1 / (6 : ℝ)) * π
      else (1 - 2 / (2 * (6 : ℝ) - 1)) * π :=
  sendov_of_tb_bound (n := 6) (by omega) h1 h2 (fun C => by
    have h := Crossing.tbConfig_card_le_forty C
    omega)

end Erdos504
