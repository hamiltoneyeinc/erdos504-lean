import Erdos504.Main
import Erdos504.UniformStrideBound

/-!
# Complete Pure-Kernel Proof of Sendov's Theorem for `n = 5` (`16 < N ≤ 32`)

For `M = 2 * 5 - 1 = 9`, every `C : TBConfig N 9` has `|V₁| ≤ 9` and `|V₃| ≤ 12`
by `flipLayer_one_card_le` and `flipLayer_stride_bound`, giving `N ≤ 21`.
Here we rule out `|V₃| = 12` in pure-kernel Lean (using only kernel reduction
and the standard axioms `[propext, Classical.choice, Quot.sound]`):

1. Every vertex in `V₃ = flipLayer C 3` realizes one of the `60` antipodal no-island
   `3`-flip periodic binary words on `ℤ/18ℤ`.
2. When `|V₃| = 12`, the `72 = 6 * 12` stride-2 flat incidences saturate all `72 = 9 * 2 * C(4, 3)`
   buckets (`strideBucket_inj`), forming an exact cover of `Fin 72` by a `12`-subset `S ⊆ Fin 60`.
3. A small `113`-node certified exact-cover search tree proves that every exact cover of `Fin 72`
   by `Fin 60` contains either the `5`-word hinge `(11, 30, 52, 38, 1)` or its bitwise complement
   `(31, 48, 58, 7, 21)`.
4. Each `5`-word hinge `(u, v, z₁, z₂, z₃)` forces unique directed crossing times on `(u, zₖ)` and
   `(zₖ, v)` whose three short cyclic `(TB)` arcs on `ℤ/18ℤ` have empty intersection with the
   allowed domain of `(u, v)` (`[11..17] ∩ [5..11] ∩ [17..5] = ∅` and `[12..0] ∩ [6..12] ∩ [0..6] = ∅`).
5. Hence `|V₃| ≤ 11`, `N ≤ 20`, and `Erdos504.sendov_n5` follows via `sendov_of_tb_bound`.
-/

namespace Erdos504.Crossing

namespace SendovN5

/-! ### Part 1: 9-bit binary word encoding and the 60-word `pool(9, 3)` -/

/-- Bit `k` of a natural number `c` using kernel-primitive arithmetic. -/
def bitAt (c k : ℕ) : Bool := (c / 2 ^ k) % 2 == 1

/-- Periodic antipodal extension of a 9-bit code `c < 512` to all `t : ℕ` (period 18). -/
def halfBit (c t : ℕ) : Bool :=
  if t % 18 < 9 then bitAt c (t % 18) else !bitAt c (t % 18 - 9)

/-- The 60 valid 9-bit codes for antipodal no-island 3-flip words at `M = 9`. -/
def poolCode (i : Fin 60) : ℕ :=
  match i.val with
  | 0 => 486
  | 1 => 25
  | 2 => 454
  | 3 => 57
  | 4 => 390
  | 5 => 121
  | 6 => 262
  | 7 => 249
  | 8 => 462
  | 9 => 49
  | 10 => 398
  | 11 => 113
  | 12 => 270
  | 13 => 241
  | 14 => 414
  | 15 => 97
  | 16 => 286
  | 17 => 225
  | 18 => 318
  | 19 => 193
  | 20 => 460
  | 21 => 51
  | 22 => 396
  | 23 => 115
  | 24 => 268
  | 25 => 243
  | 26 => 12
  | 27 => 499
  | 28 => 412
  | 29 => 99
  | 30 => 284
  | 31 => 227
  | 32 => 28
  | 33 => 483
  | 34 => 316
  | 35 => 195
  | 36 => 60
  | 37 => 451
  | 38 => 124
  | 39 => 387
  | 40 => 408
  | 41 => 103
  | 42 => 280
  | 43 => 231
  | 44 => 24
  | 45 => 487
  | 46 => 312
  | 47 => 199
  | 48 => 56
  | 49 => 455
  | 50 => 120
  | 51 => 391
  | 52 => 304
  | 53 => 207
  | 54 => 48
  | 55 => 463
  | 56 => 112
  | 57 => 399
  | 58 => 96
  | 59 => 415
  | _ => 0

/-- Decidable validity test for a 9-bit code `c` to have 3 non-adjacent flips mod 9. -/
def isValid3 (c : ℕ) : Bool :=
  ((List.range 9).countP (fun t => halfBit c t != halfBit c (t + 1)) == 3) &&
  (List.range 9).all (fun t =>
    !(halfBit c t != halfBit c (t + 1)) || (halfBit c (t + 1) == halfBit c (t + 2)))

/-- Inverse lookup from a valid 9-bit code `c` to its index in `Fin 60`. -/
def findPool (c : ℕ) : Fin 60 :=
  match c with
  | 486 => 0 | 25 => 1 | 454 => 2 | 57 => 3 | 390 => 4 | 121 => 5
  | 262 => 6 | 249 => 7 | 462 => 8 | 49 => 9 | 398 => 10 | 113 => 11
  | 270 => 12 | 241 => 13 | 414 => 14 | 97 => 15 | 286 => 16 | 225 => 17
  | 318 => 18 | 193 => 19 | 460 => 20 | 51 => 21 | 396 => 22 | 115 => 23
  | 268 => 24 | 243 => 25 | 12 => 26 | 499 => 27 | 412 => 28 | 99 => 29
  | 284 => 30 | 227 => 31 | 28 => 32 | 483 => 33 | 316 => 34 | 195 => 35
  | 60 => 36 | 451 => 37 | 124 => 38 | 387 => 39 | 408 => 40 | 103 => 41
  | 280 => 42 | 231 => 43 | 24 => 44 | 487 => 45 | 312 => 46 | 199 => 47
  | 56 => 48 | 455 => 49 | 120 => 50 | 391 => 51 | 304 => 52 | 207 => 53
  | 48 => 54 | 463 => 55 | 112 => 56 | 399 => 57 | 96 => 58 | 415 => 59
  | _ => 0

lemma poolCode_findPool_split :
    ∀ (a : Fin 16) (b : Fin 32),
      isValid3 (32 * a.val + b.val) = true →
      poolCode (findPool (32 * a.val + b.val)) = 32 * a.val + b.val := by
  decide

lemma poolCode_complete (c : Fin 512) (h : isValid3 c.val = true) :
    ∃ i : Fin 60, poolCode i = c.val := by
  have heq : 32 * (c.val / 32) + c.val % 32 = c.val := by omega
  have h1 := poolCode_findPool_split ⟨c.val / 32, by omega⟩ ⟨c.val % 32, by omega⟩
    (by dsimp only; rwa [heq])
  dsimp only at h1
  rw [heq] at h1
  exact ⟨findPool c.val, h1⟩

lemma poolCode_inj : ∀ i j : Fin 60, poolCode i = poolCode j → i = j := by
  decide

/-- 9-bit integer code of a vertex's `bWord` in a `TBConfig N 9`. -/
noncomputable def wordCode (C : TBConfig N 9) (v : Fin N) : ℕ :=
  ∑ t ∈ Finset.range 9, if bWord C v t then 2 ^ t else 0

lemma sum_two_pow_lt (n : ℕ) (f : ℕ → Bool) :
    (∑ t ∈ Finset.range n, if f t then 2 ^ t else 0) < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    cases f n <;> simp <;> omega

lemma wordCode_lt (C : TBConfig N 9) (v : Fin N) : wordCode C v < 512 := by
  simpa [wordCode] using sum_two_pow_lt 9 (fun t => bWord C v t)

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
    have hrewrite : lo + 2 ^ (k + 1) * q = lo + 2 ^ k * (2 * q) := by
      rw [pow_succ]; ring
    rw [hrewrite, Nat.add_mul_div_left _ _ hpow, Nat.div_eq_of_lt hlow, zero_add]
    simp
  · simp only [↓reduceIte]
    have hrewrite : lo + 2 ^ k + 2 ^ (k + 1) * q = lo + 2 ^ k * (2 * q + 1) := by
      rw [pow_succ]; ring
    rw [hrewrite, Nat.add_mul_div_left _ _ hpow, Nat.div_eq_of_lt hlow, zero_add]
    simp

lemma halfBit_wordCode (C : TBConfig N 9) (v : Fin N) (t : ℕ) :
    halfBit (wordCode C v) t = bWord C v t := by
  have hM : 2 ≤ 9 := by omega
  have hmod := bWord_mod hM C v t
  rw [← hmod]
  unfold halfBit
  have hlt : t % 18 < 18 := Nat.mod_lt t (by omega)
  split_ifs with h9
  · unfold wordCode; exact bitAt_sum_range (fun s => bWord C v s) h9
  · have hk : t % 18 - 9 < 9 := by omega
    unfold wordCode
    rw [bitAt_sum_range (fun s => bWord C v s) hk]
    have hanti := bWord_antipodal hM C v (t % 18 - 9)
    rw [show t % 18 - 9 + 9 = t % 18 by omega] at hanti
    rw [hanti]

lemma wordCode_isValid3 (C : TBConfig N 9) {v : Fin N} (hv : v ∈ flipLayer C 3) :
    isValid3 (wordCode C v) = true := by
  have hM : 2 ≤ 9 := by omega
  simp only [flipLayer, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  unfold isValid3
  rw [Bool.and_eq_true]
  constructor
  · rw [beq_iff_eq]
    have hcnt :
        (List.range 9).countP (fun t => halfBit (wordCode C v) t != halfBit (wordCode C v) (t + 1)) =
        ((Finset.range 9).filter (fun t => bWord C v t ≠ bWord C v (t + 1))).card := by
      have h1 : ∀ t, (halfBit (wordCode C v) t != halfBit (wordCode C v) (t + 1)) =
          decide (bWord C v t ≠ bWord C v (t + 1)) := by
        intro t
        rw [halfBit_wordCode, halfBit_wordCode]
        cases bWord C v t <;> cases bWord C v (t + 1) <;> rfl
      simp_rw [h1]
      rw [List.countP_eq_length_filter]
      have hnd : (List.range 9).Nodup := List.nodup_range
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
      have hback : bWord C v (t + 1 + 2 * 9 - 1) = bWord C v t := by
        rw [← bWord_mod hM C v (t + 1 + 2 * 9 - 1),
            show (t + 1 + 2 * 9 - 1) % (2 * 9) = t % (2 * 9) by omega,
            bWord_mod hM]
      rw [hback] at hni
      have hnext : bWord C v (t + 1) = bWord C v (t + 2) := by
        rcases hni with h | h
        · exact h
        · exact absurd h.symm hfl
      simp [hnext]

lemma wordCode_mem_pool (C : TBConfig N 9) {v : Fin N} (hv : v ∈ flipLayer C 3) :
    ∃ i : Fin 60, wordCode C v = poolCode i := by
  obtain ⟨i, hi⟩ := poolCode_complete ⟨wordCode C v, wordCode_lt C v⟩ (wordCode_isValid3 C hv)
  exact ⟨i, hi.symm⟩

lemma wordCode_inj (C : TBConfig N 9) {u v : Fin N} (h : wordCode C u = wordCode C v) : u = v := by
  by_contra huv
  obtain ⟨r, _, hcases⟩ := bWord_sep (by omega : 2 ≤ 9) C huv
  have h1 : bWord C u r = bWord C v r := by
    rw [← halfBit_wordCode C u r, ← halfBit_wordCode C v r, h]
  rcases hcases with ⟨hu0, _, hv0, _⟩ | ⟨hu0, _, hv0, _⟩
  · rw [hu0, hv0] at h1; cases h1
  · rw [hu0, hv0] at h1; cases h1

/-! ### Part 2: The 72 stride-2 buckets and exact-cover saturation when `|V₃| = 12` -/

/-- Bucket incidence `hits i b`: word `i` is flat at `t = b/8` with value `(b/4)%2`
and omits stride index `miss = b%4`. -/
def hits (i : Fin 60) (b : Fin 72) : Bool :=
  let c := poolCode i
  let t := b.val / 8
  let bit := (b.val / 4) % 2 == 1
  let miss := b.val % 4
  (halfBit c t == halfBit c (t + 1)) &&
  (halfBit c t == bit) &&
  (halfBit c (t + 1 + 2 * miss) == halfBit c (t + 3 + 2 * miss))

/-- Precomputed 6-element bucket list for each word `i : Fin 60`. -/
def bucketsOf (i : Fin 60) : List (Fin 72) :=
  match i.val with
  | 0 => [14, 25, 44, 52, 63, 71]
  | 1 => [10, 29, 40, 48, 59, 67]
  | 2 => [14, 25, 33, 52, 62, 71]
  | 3 => [10, 29, 37, 48, 58, 67]
  | 4 => [13, 24, 33, 43, 62, 70]
  | 5 => [9, 28, 37, 47, 58, 66]
  | 6 => [13, 24, 32, 43, 51, 70]
  | 7 => [9, 28, 36, 47, 55, 66]
  | 8 => [14, 22, 33, 52, 61, 71]
  | 9 => [10, 18, 37, 48, 57, 67]
  | 10 => [13, 22, 33, 42, 61, 70]
  | 11 => [9, 18, 37, 46, 57, 66]
  | 12 => [13, 21, 32, 42, 51, 70]
  | 13 => [9, 17, 36, 46, 55, 66]
  | 14 => [12, 22, 31, 42, 61, 69]
  | 15 => [8, 18, 27, 46, 57, 65]
  | 16 => [12, 21, 31, 42, 50, 69]
  | 17 => [8, 17, 27, 46, 54, 65]
  | 18 => [12, 20, 31, 39, 50, 69]
  | 19 => [8, 16, 27, 35, 54, 65]
  | 20 => [3, 22, 33, 52, 60, 71]
  | 21 => [7, 18, 37, 48, 56, 67]
  | 22 => [3, 22, 33, 41, 60, 70]
  | 23 => [7, 18, 37, 45, 56, 66]
  | 24 => [2, 21, 32, 41, 51, 70]
  | 25 => [6, 17, 36, 45, 55, 66]
  | 26 => [2, 21, 32, 40, 51, 59]
  | 27 => [6, 17, 36, 44, 55, 63]
  | 28 => [3, 22, 30, 41, 60, 69]
  | 29 => [7, 18, 26, 45, 56, 65]
  | 30 => [2, 21, 30, 41, 50, 69]
  | 31 => [6, 17, 26, 45, 54, 65]
  | 32 => [2, 21, 29, 40, 50, 59]
  | 33 => [6, 17, 25, 44, 54, 63]
  | 34 => [1, 20, 30, 39, 50, 69]
  | 35 => [5, 16, 26, 35, 54, 65]
  | 36 => [1, 20, 29, 39, 50, 58]
  | 37 => [5, 16, 25, 35, 54, 62]
  | 38 => [1, 20, 28, 39, 47, 58]
  | 39 => [5, 16, 24, 35, 43, 62]
  | 40 => [3, 11, 30, 41, 60, 68]
  | 41 => [7, 15, 26, 45, 56, 64]
  | 42 => [2, 11, 30, 41, 49, 68]
  | 43 => [6, 15, 26, 45, 53, 64]
  | 44 => [2, 10, 29, 40, 49, 59]
  | 45 => [6, 14, 25, 44, 53, 63]
  | 46 => [1, 11, 30, 38, 49, 68]
  | 47 => [5, 15, 26, 34, 53, 64]
  | 48 => [1, 10, 29, 38, 49, 58]
  | 49 => [5, 14, 25, 34, 53, 62]
  | 50 => [1, 9, 28, 38, 47, 58]
  | 51 => [5, 13, 24, 34, 43, 62]
  | 52 => [0, 11, 19, 38, 49, 68]
  | 53 => [4, 15, 23, 34, 53, 64]
  | 54 => [0, 10, 19, 38, 49, 57]
  | 55 => [4, 14, 23, 34, 53, 61]
  | 56 => [0, 9, 19, 38, 46, 57]
  | 57 => [4, 13, 23, 34, 42, 61]
  | 58 => [0, 8, 19, 27, 46, 57]
  | 59 => [4, 12, 23, 31, 42, 61]
  | _ => []

/-- Precomputed 4–6 element candidate word list for each bucket `b : Fin 72`. -/
def candsOf (b : Fin 72) : List (Fin 60) :=
  match b.val with
  | 0 => [52, 54, 56, 58]
  | 1 => [34, 36, 38, 46, 48, 50]
  | 2 => [24, 26, 30, 32, 42, 44]
  | 3 => [20, 22, 28, 40]
  | 4 => [53, 55, 57, 59]
  | 5 => [35, 37, 39, 47, 49, 51]
  | 6 => [25, 27, 31, 33, 43, 45]
  | 7 => [21, 23, 29, 41]
  | 8 => [15, 17, 19, 58]
  | 9 => [5, 7, 11, 13, 50, 56]
  | 10 => [1, 3, 9, 44, 48, 54]
  | 11 => [40, 42, 46, 52]
  | 12 => [14, 16, 18, 59]
  | 13 => [4, 6, 10, 12, 51, 57]
  | 14 => [0, 2, 8, 45, 49, 55]
  | 15 => [41, 43, 47, 53]
  | 16 => [19, 35, 37, 39]
  | 17 => [13, 17, 25, 27, 31, 33]
  | 18 => [9, 11, 15, 21, 23, 29]
  | 19 => [52, 54, 56, 58]
  | 20 => [18, 34, 36, 38]
  | 21 => [12, 16, 24, 26, 30, 32]
  | 22 => [8, 10, 14, 20, 22, 28]
  | 23 => [53, 55, 57, 59]
  | 24 => [4, 6, 39, 51]
  | 25 => [0, 2, 33, 37, 45, 49]
  | 26 => [29, 31, 35, 41, 43, 47]
  | 27 => [15, 17, 19, 58]
  | 28 => [5, 7, 38, 50]
  | 29 => [1, 3, 32, 36, 44, 48]
  | 30 => [28, 30, 34, 40, 42, 46]
  | 31 => [14, 16, 18, 59]
  | 32 => [6, 12, 24, 26]
  | 33 => [2, 4, 8, 10, 20, 22]
  | 34 => [47, 49, 51, 53, 55, 57]
  | 35 => [19, 35, 37, 39]
  | 36 => [7, 13, 25, 27]
  | 37 => [3, 5, 9, 11, 21, 23]
  | 38 => [46, 48, 50, 52, 54, 56]
  | 39 => [18, 34, 36, 38]
  | 40 => [1, 26, 32, 44]
  | 41 => [22, 24, 28, 30, 40, 42]
  | 42 => [10, 12, 14, 16, 57, 59]
  | 43 => [4, 6, 39, 51]
  | 44 => [0, 27, 33, 45]
  | 45 => [23, 25, 29, 31, 41, 43]
  | 46 => [11, 13, 15, 17, 56, 58]
  | 47 => [5, 7, 38, 50]
  | 48 => [1, 3, 9, 21]
  | 49 => [42, 44, 46, 48, 52, 54]
  | 50 => [16, 18, 30, 32, 34, 36]
  | 51 => [6, 12, 24, 26]
  | 52 => [0, 2, 8, 20]
  | 53 => [43, 45, 47, 49, 53, 55]
  | 54 => [17, 19, 31, 33, 35, 37]
  | 55 => [7, 13, 25, 27]
  | 56 => [21, 23, 29, 41]
  | 57 => [9, 11, 15, 54, 56, 58]
  | 58 => [3, 5, 36, 38, 48, 50]
  | 59 => [1, 26, 32, 44]
  | 60 => [20, 22, 28, 40]
  | 61 => [8, 10, 14, 55, 57, 59]
  | 62 => [2, 4, 37, 39, 49, 51]
  | 63 => [0, 27, 33, 45]
  | 64 => [41, 43, 47, 53]
  | 65 => [15, 17, 19, 29, 31, 35]
  | 66 => [5, 7, 11, 13, 23, 25]
  | 67 => [1, 3, 9, 21]
  | 68 => [40, 42, 46, 52]
  | 69 => [14, 16, 18, 28, 30, 34]
  | 70 => [4, 6, 10, 12, 22, 24]
  | 71 => [0, 2, 8, 20]
  | _ => []

lemma mem_bucketsOf_iff : ∀ (i : Fin 60) (b : Fin 72), b ∈ bucketsOf i ↔ hits i b = true := by
  decide

lemma bucketsOf_nodup : ∀ i : Fin 60, (bucketsOf i).Nodup := by
  decide

lemma bucketsOf_length : ∀ i : Fin 60, (bucketsOf i).length = 6 := by
  decide

lemma mem_candsOf_iff : ∀ (b : Fin 72) (i : Fin 60), i ∈ candsOf b ↔ hits i b = true := by
  decide

lemma hits_card_six (i : Fin 60) :
    (Finset.univ.filter (fun b : Fin 72 => hits i b = true)).card = 6 := by
  have heq : Finset.univ.filter (fun b : Fin 72 => hits i b = true) = (bucketsOf i).toFinset := by
    ext b
    simp [mem_bucketsOf_iff]
  rw [heq, List.toFinset_card_of_nodup (bucketsOf_nodup i), bucketsOf_length i]

/-- Two vertices in `V₃` hitting the same bucket `b : Fin 72` must be equal (`strideBucket_inj`). -/
lemma hits_unique_in_V3 (C : TBConfig N 9) {u v : Fin N}
    (hu : u ∈ flipLayer C 3) (hv : v ∈ flipLayer C 3)
    {i j : Fin 60} (hi : wordCode C u = poolCode i) (hj : wordCode C v = poolCode j)
    {b : Fin 72} (hbu : hits i b = true) (hbv : hits j b = true) : u = v := by
  let hC : TBConfig N (2 * 5 - 1) := C
  set t := b.val / 8
  set bit := ((b.val / 4) % 2 == 1)
  set miss : Fin (5 - 1) := ⟨b.val % 4, by omega⟩
  have decode_hit : ∀ (w : Fin N) (idx : Fin 60),
      w ∈ flipLayer C 3 → wordCode C w = poolCode idx → hits idx b = true →
      bWord hC w t = bWord hC w (t + 1) ∧ bWord hC w t = bit ∧
      strideGaps hC w t = Finset.univ.erase miss := by
    intro w idx hw hidx hhb
    simp only [hits, Bool.and_eq_true, beq_iff_eq] at hhb
    obtain ⟨⟨hfl, hbt⟩, hms⟩ := hhb
    rw [← hidx, halfBit_wordCode, halfBit_wordCode] at hfl
    rw [← hidx, halfBit_wordCode] at hbt
    rw [← hidx, halfBit_wordCode, halfBit_wordCode] at hms
    refine ⟨hfl, hbt, ?_⟩
    have hcard : (strideGaps hC w t).card = 3 := by
      have hsc := strideGaps_card (n := 5) (by omega) hC w t hfl
      simp only [flipLayer, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact hsc.trans hw
    have hnotmem : miss ∉ strideGaps hC w t := by
      simp only [strideGaps, Finset.mem_filter, Finset.mem_univ, true_and, not_not, miss]
      exact hms
    have hsub : strideGaps hC w t ⊆ Finset.univ.erase miss := by
      intro x hx
      rw [Finset.mem_erase]
      refine ⟨fun hxm => hnotmem (hxm ▸ hx), Finset.mem_univ x⟩
    have hecard : (Finset.univ.erase miss : Finset (Fin (5 - 1))).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ miss), Finset.card_univ, Fintype.card_fin]
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  obtain ⟨hu_fl, hu_bt, hu_sg⟩ := decode_hit u i hu hi hbu
  obtain ⟨hv_fl, hv_bt, hv_sg⟩ := decode_hit v j hv hj hbv
  exact strideBucket_inj (n := 5) (by omega) hC t hu_fl hv_fl (hu_bt.trans hv_bt.symm)
    (hu_sg.trans hv_sg.symm)

/-! ### Part 3: Certified 113-node exact-cover search tree -/

def hinge0 : List (Fin 60) := [11, 30, 52, 38, 1]
def hinge1 : List (Fin 60) := [31, 48, 58, 7, 21]

/-- Two words are bucket-disjoint iff their 6-element bucket lists share no element. -/
def disjWord (i j : Fin 60) : Bool :=
  !(bucketsOf i).any (fun b => b ∈ bucketsOf j)

lemma disjWord_eq_false_iff (i j : Fin 60) :
    disjWord i j = false ↔ ∃ b : Fin 72, hits i b = true ∧ hits j b = true := by
  unfold disjWord
  simp only [Bool.not_eq_false', List.any_eq_true, decide_eq_true_eq, mem_bucketsOf_iff]

/-- Non-nested exact-cover witness tree certifying that every exact cover of `Fin 72` by `Fin 60`
contains `hinge0` or `hinge1`. -/
inductive ECTree
  | sol0
  | sol1
  | dead (b : Fin 72)
  | br1 (b : Fin 72) (i1 : Fin 60) (t1 : ECTree)
  | br2 (b : Fin 72) (i1 : Fin 60) (t1 : ECTree) (i2 : Fin 60) (t2 : ECTree)
  | br3 (b : Fin 72) (i1 : Fin 60) (t1 : ECTree) (i2 : Fin 60) (t2 : ECTree) (i3 : Fin 60) (t3 : ECTree)
  | br4 (b : Fin 72) (i1 : Fin 60) (t1 : ECTree) (i2 : Fin 60) (t2 : ECTree) (i3 : Fin 60) (t3 : ECTree) (i4 : Fin 60) (t4 : ECTree)

def branchOk (chosen : List (Fin 60)) (b : Fin 72) (allowed : List (Fin 60)) : Bool :=
  !(chosen.any (fun c => b ∈ bucketsOf c)) &&
  (candsOf b).all (fun i => !(chosen.all (fun c => disjWord i c)) || i ∈ allowed)

def checkTree (chosen : List (Fin 60)) : ECTree → Bool
  | .sol0 => hinge0.all (fun x => x ∈ chosen)
  | .sol1 => hinge1.all (fun x => x ∈ chosen)
  | .dead b => branchOk chosen b []
  | .br1 b i1 t1 => branchOk chosen b [i1] && checkTree (i1 :: chosen) t1
  | .br2 b i1 t1 i2 t2 =>
      branchOk chosen b [i1, i2] && checkTree (i1 :: chosen) t1 && checkTree (i2 :: chosen) t2
  | .br3 b i1 t1 i2 t2 i3 t3 =>
      branchOk chosen b [i1, i2, i3] &&
      checkTree (i1 :: chosen) t1 && checkTree (i2 :: chosen) t2 && checkTree (i3 :: chosen) t3
  | .br4 b i1 t1 i2 t2 i3 t3 i4 t4 =>
      branchOk chosen b [i1, i2, i3, i4] &&
      checkTree (i1 :: chosen) t1 && checkTree (i2 :: chosen) t2 &&
      checkTree (i3 :: chosen) t3 && checkTree (i4 :: chosen) t4

private lemma branchOk_pick {S : Finset (Fin 60)}
    (hcover : ∀ b : Fin 72, ∃! i, i ∈ S ∧ hits i b = true)
    {chosen : List (Fin 60)} (hsub : ∀ c ∈ chosen, c ∈ S)
    {b : Fin 72} {allowed : List (Fin 60)} (hok : branchOk chosen b allowed = true) :
    ∃ i ∈ allowed, i ∈ S := by
  simp only [branchOk, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
    List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
  obtain ⟨huncov, hcov⟩ := hok
  obtain ⟨i, ⟨hiS, hib⟩, _⟩ := hcover b
  have hic : i ∈ candsOf b := (mem_candsOf_iff b i).mpr hib
  have hcompat : chosen.all (fun c => disjWord i c) = true := by
    rw [List.all_eq_true]
    intro c hc_mem
    by_contra hne
    have hf : disjWord i c = false := by cases hd : disjWord i c <;> simp_all
    obtain ⟨b', hbi, hbc⟩ := (disjWord_eq_false_iff i c).mp hf
    obtain ⟨w, _, hw_uniq⟩ := hcover b'
    have hic_eq : i = c := (hw_uniq i ⟨hiS, hbi⟩).trans (hw_uniq c ⟨hsub c hc_mem, hbc⟩).symm
    subst hic_eq
    exact absurd ((mem_bucketsOf_iff i b).mpr hib) (by simpa using huncov i hc_mem)
  rcases hcov i hic with hfalse | hmem
  · rw [hcompat] at hfalse; cases hfalse
  · exact ⟨i, hmem, hiS⟩

/-- Soundness of `checkTree`: for any exact cover `S` of `Fin 72` extending `chosen`,
a verified `ECTree` forces `hinge0 ⊆ S` or `hinge1 ⊆ S`. -/
theorem checkTree_sound {S : Finset (Fin 60)}
    (hcover : ∀ b : Fin 72, ∃! i, i ∈ S ∧ hits i b = true)
    (t : ECTree) :
    ∀ chosen : List (Fin 60), (∀ c ∈ chosen, c ∈ S) →
      checkTree chosen t = true →
      (∀ x ∈ hinge0, x ∈ S) ∨ (∀ x ∈ hinge1, x ∈ S) := by
  have hcons : ∀ {chosen : List (Fin 60)} {i : Fin 60},
      (∀ c ∈ chosen, c ∈ S) → i ∈ S → ∀ c ∈ i :: chosen, c ∈ S := by
    intro chosen i hsub hi c hc
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact hi
    · exact hsub c hc'
  induction t with
  | sol0 =>
    intro chosen hsub hchk
    left; intro x hx
    simp only [checkTree, List.all_eq_true, decide_eq_true_eq] at hchk
    exact hsub x (hchk x hx)
  | sol1 =>
    intro chosen hsub hchk
    right; intro x hx
    simp only [checkTree, List.all_eq_true, decide_eq_true_eq] at hchk
    exact hsub x (hchk x hx)
  | dead b =>
    intro chosen hsub hchk
    obtain ⟨_, hmem, _⟩ := branchOk_pick hcover hsub hchk
    cases hmem
  | br1 b i1 t1 ih1 =>
    intro chosen hsub hchk
    simp only [checkTree, Bool.and_eq_true] at hchk
    obtain ⟨i, hmem, hiS⟩ := branchOk_pick hcover hsub hchk.1
    simp only [List.mem_singleton] at hmem
    subst hmem
    exact ih1 (i :: chosen) (hcons hsub hiS) hchk.2
  | br2 b i1 t1 i2 t2 ih1 ih2 =>
    intro chosen hsub hchk
    simp only [checkTree, Bool.and_eq_true] at hchk
    obtain ⟨i, hmem, hiS⟩ := branchOk_pick hcover hsub hchk.1.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact ih1 (i :: chosen) (hcons hsub hiS) hchk.1.2
    · exact ih2 (i :: chosen) (hcons hsub hiS) hchk.2
  | br3 b i1 t1 i2 t2 i3 t3 ih1 ih2 ih3 =>
    intro chosen hsub hchk
    simp only [checkTree, Bool.and_eq_true] at hchk
    obtain ⟨i, hmem, hiS⟩ := branchOk_pick hcover hsub hchk.1.1.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact ih1 (i :: chosen) (hcons hsub hiS) hchk.1.1.2
    · exact ih2 (i :: chosen) (hcons hsub hiS) hchk.1.2
    · exact ih3 (i :: chosen) (hcons hsub hiS) hchk.2
  | br4 b i1 t1 i2 t2 i3 t3 i4 t4 ih1 ih2 ih3 ih4 =>
    intro chosen hsub hchk
    simp only [checkTree, Bool.and_eq_true] at hchk
    obtain ⟨i, hmem, hiS⟩ := branchOk_pick hcover hsub hchk.1.1.1.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact ih1 (i :: chosen) (hcons hsub hiS) hchk.1.1.1.2
    · exact ih2 (i :: chosen) (hcons hsub hiS) hchk.1.1.2
    · exact ih3 (i :: chosen) (hcons hsub hiS) hchk.1.2
    · exact ih4 (i :: chosen) (hcons hsub hiS) hchk.2

/-- The exact 113-node witness tree for `Fin 72` exact covers by `Fin 60`. -/
def ecTree : ECTree :=
  .br4 0
    52 (
      .br3 1
      34 (
        .br1 12 59 (.br2 2
        24 (
          .br1 3 20 (.br1 13 51 (.br1 14 45 (.br1 15 41 (.br1 16 19 (.br1 40 1 (.br1 17 13 (.dead 37))))))))
        26 (
          .br1 29 3 (.br1 28 7 (.br1 41 22 (.br1 13 51 (.br1 71 0 (.br1 35 19 (.dead 46)))))))))
      36 (
        .br1 10 9 (.br1 7 41 (.br1 28 7 (.br1 30 28 (.br1 2 26 (.br1 12 59 (.br1 70 4 (.dead 34))))))))
      38 (
        .br2 9
        11 (
          .br1 7 41 (.br1 8 19 (.br1 10 1 (.br1 17 27 (.br2 2
          24 (
            .dead 30)
          30 (
            .sol0))))))
        13 (
          .br1 8 19 (.br1 57 9 (.br1 7 41 (.br1 6 45 (.br1 5 51 (.br1 4 59 (.br1 71 20 (.br1 69 30 (.dead 32)))))))))))
    54 (
      .br1 11 40 (.br1 48 21 (.br2 1
      36 (
        .br1 2 26 (.br1 28 7 (.br1 46 17 (.br1 16 39 (.br1 69 14 (.dead 33))))))
      38 (
        .br1 9 13 (.br1 8 19 (.br1 29 32 (.br1 32 6 (.br1 69 14 (.br1 33 2 (.dead 44))))))))))
    56 (
      .br1 8 19 (.br1 28 38 (.br2 10
      1 (
        .br1 18 23 (.br1 17 27 (.br1 26 47 (.br1 4 59 (.br1 14 2 (.br1 43 6 (.br1 49 42 (.dead 3))))))))
      44 (
        .br1 11 40 (.br1 48 21 (.br1 50 16 (.br1 22 8 (.dead 25))))))))
    58 (
      .br3 9
      5 (
        .br1 18 29 (.br1 15 53 (.br1 36 27 (.br1 38 46 (.br1 10 1 (.br1 2 24 (.dead 13)))))))
      7 (
        .br2 17
        31 (
          .br1 7 21 (.br1 15 53 (.br1 5 39 (.br1 25 0 (.br2 10
          44 (
            .dead 38)
          48 (
            .sol1))))))
        33 (
          .br1 16 39 (.br1 65 29 (.br1 15 53 (.br1 14 8 (.br1 3 40 (.br1 70 12 (.br1 2 44 (.dead 1)))))))))
      50 (
        .br1 20 18 (.br2 10
        1 (
          .br1 37 23 (.br1 36 27 (.br1 49 42 (.br1 3 20 (.br1 65 35 (.dead 25))))))
        44 (
          .br1 11 40 (.br1 21 12 (.br1 22 8 (.br1 4 53 (.br1 67 21 (.br1 66 25 (.dead 44))))))))))

lemma ecTree_valid : checkTree [] ecTree = true := by
  decide

theorem exact_cover_contains_hinge {S : Finset (Fin 60)}
    (hcover : ∀ b : Fin 72, ∃! i, i ∈ S ∧ hits i b = true) :
    (∀ x ∈ hinge0, x ∈ S) ∨ (∀ x ∈ hinge1, x ∈ S) :=
  checkTree_sound hcover ecTree [] (fun _ h => absurd h (List.not_mem_nil)) ecTree_valid

/-! ### Part 4: Directed crossing times and 5-word singleton-hinge `(TB)` contradiction -/

/-- Directed crossing time `dirTime C x y ∈ Fin 18` of distinct vertices `x, y` at `M = 9`. -/
def dirTime (C : TBConfig N 9) (x y : Fin N) : Fin 18 :=
  if x < y then ⟨(C.a x y).val, by have := (C.a x y).isLt; omega⟩
  else ⟨(C.a y x).val + 9, by have := (C.a y x).isLt; omega⟩

/-- Allowed directed crossing time between words `u, v : Fin 60`:
`u` is flat-`true` and `v` is flat-`false` on `[d, d+1]`. -/
def edgeCompat (u v : Fin 60) (d : Fin 18) : Bool :=
  halfBit (poolCode u) d.val && halfBit (poolCode u) (d.val + 1) &&
  !halfBit (poolCode v) d.val && !halfBit (poolCode v) (d.val + 1)

/-- Short cyclic arc on `ℤ/18ℤ` between directed times `r` and `s`. -/
def inShortArc (r s d : Fin 18) : Bool :=
  let L := (s.val + 18 - r.val) % 18
  if L == 9 then true
  else if L < 9 then (d.val + 18 - r.val) % 18 ≤ L
  else (d.val + 18 - s.val) % 18 ≤ 18 - L

lemma dirTime_edgeCompat (C : TBConfig N 9) {x y : Fin N} (hxy : x ≠ y)
    {u v : Fin 60} (hu : wordCode C x = poolCode u) (hv : wordCode C y = poolCode v) :
    edgeCompat u v (dirTime C x y) = true := by
  have hM : 2 ≤ 9 := by omega
  have hbits :
      bWord C x (dirTime C x y).val = true ∧ bWord C x ((dirTime C x y).val + 1) = true ∧
      bWord C y (dirTime C x y).val = false ∧ bWord C y ((dirTime C x y).val + 1) = false := by
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · have hd : (dirTime C x y).val = (C.a x y).val := by simp [dirTime, hlt]
      have ha : (C.a x y).val < 9 := (C.a x y).isLt
      have hrise : IsRise C x (C.a x y).val := by
        unfold IsRise
        rw [Nat.mod_eq_of_lt (by omega : (C.a x y).val < 2 * 9)]
        simp only [ha, ↓reduceIte]
        exact ⟨y, hlt, rfl⟩
      have hfall : IsFall C y (C.a x y).val := by
        unfold IsFall
        rw [Nat.mod_eq_of_lt (by omega : (C.a x y).val < 2 * 9)]
        simp only [ha, ↓reduceIte]
        exact ⟨x, hlt, rfl⟩
      obtain ⟨hx0, hx1⟩ := bWord_of_isRise hM C x _ hrise
      obtain ⟨hy0, hy1⟩ := bWord_of_isFall hM C y _ hfall
      rw [hd]; exact ⟨hx0, hx1, hy0, hy1⟩
    · have hnot : ¬ x < y := lt_asymm hgt
      have hd : (dirTime C x y).val = (C.a y x).val + 9 := by simp [dirTime, hnot]
      have ha : (C.a y x).val < 9 := (C.a y x).isLt
      have hrise : IsRise C x ((C.a y x).val + 9) := by
        unfold IsRise
        rw [Nat.mod_eq_of_lt (by omega : (C.a y x).val + 9 < 2 * 9)]
        simp only [show ¬ (C.a y x).val + 9 < 9 by omega, ↓reduceIte, Nat.add_sub_cancel]
        exact ⟨y, hgt, rfl⟩
      have hfall : IsFall C y ((C.a y x).val + 9) := by
        unfold IsFall
        rw [Nat.mod_eq_of_lt (by omega : (C.a y x).val + 9 < 2 * 9)]
        simp only [show ¬ (C.a y x).val + 9 < 9 by omega, ↓reduceIte, Nat.add_sub_cancel]
        exact ⟨x, hgt, rfl⟩
      obtain ⟨hx0, hx1⟩ := bWord_of_isRise hM C x _ hrise
      obtain ⟨hy0, hy1⟩ := bWord_of_isFall hM C y _ hfall
      rw [hd]; exact ⟨hx0, hx1, hy0, hy1⟩
  obtain ⟨hx0, hx1, hy0, hy1⟩ := hbits
  unfold edgeCompat
  rw [← hu, ← hv, halfBit_wordCode, halfBit_wordCode, halfBit_wordCode, halfBit_wordCode,
      hx0, hx1, hy0, hy1]
  rfl

private lemma inShortArc_between_fin9 :
    ∀ a b c : Fin 9, min a.val b.val ≤ c.val → c.val ≤ max a.val b.val →
      inShortArc ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ ⟨c.val, by omega⟩ = true := by
  decide

private lemma inShortArc_mix_lh_fin9 :
    ∀ a b c : Fin 9, min c.val b.val ≤ a.val → a.val ≤ max c.val b.val →
      inShortArc ⟨a.val, by omega⟩ ⟨b.val + 9, by omega⟩ ⟨c.val, by omega⟩ = true := by
  decide

private lemma inShortArc_mix_hl_fin9 :
    ∀ a b c : Fin 9, min a.val c.val ≤ b.val → b.val ≤ max a.val c.val →
      inShortArc ⟨a.val + 9, by omega⟩ ⟨b.val, by omega⟩ ⟨c.val, by omega⟩ = true := by
  decide

private lemma inShortArc_mix_lh_hi_fin9 :
    ∀ a b c : Fin 9, min c.val a.val ≤ b.val → b.val ≤ max c.val a.val →
      inShortArc ⟨a.val, by omega⟩ ⟨b.val + 9, by omega⟩ ⟨c.val + 9, by omega⟩ = true := by
  decide

private lemma inShortArc_mix_hl_hi_fin9 :
    ∀ a b c : Fin 9, min b.val c.val ≤ a.val → a.val ≤ max b.val c.val →
      inShortArc ⟨a.val + 9, by omega⟩ ⟨b.val, by omega⟩ ⟨c.val + 9, by omega⟩ = true := by
  decide

private lemma inShortArc_between_hi_fin9 :
    ∀ a b c : Fin 9, min b.val a.val ≤ c.val → c.val ≤ max b.val a.val →
      inShortArc ⟨a.val + 9, by omega⟩ ⟨b.val + 9, by omega⟩ ⟨c.val + 9, by omega⟩ = true := by
  decide

/-- **Triangle Short-Arc Law (`M = 9`):** for any three distinct vertices `x, z, y`,
`dirTime C x y` lies in the short cyclic arc between `dirTime C x z` and `dirTime C z y`. -/
lemma dirTime_arc (C : TBConfig N 9) {x z y : Fin N}
    (hxz : x ≠ z) (hzy : z ≠ y) (hxy : x ≠ y) :
    inShortArc (dirTime C x z) (dirTime C z y) (dirTime C x y) = true := by
  rcases lt_or_gt_of_ne hxz with h1 | h1 <;>
  rcases lt_or_gt_of_ne hzy with h2 | h2 <;>
  rcases lt_or_gt_of_ne hxy with h3 | h3
  · -- x < z < y: tb x z y gives a(x,y) between a(x,z) and a(z,y)
    simp only [dirTime, h1, h2, h3, ↓reduceIte]
    have htb := C.tb x z y h1 h2
    exact inShortArc_between_fin9 (C.a x z) (C.a z y) (C.a x y) htb.1 htb.2
  · exact absurd (lt_trans h1 h2) (lt_asymm h3)
  · -- x < y < z: tb x y z gives a(x,z) between a(x,y) and a(y,z)
    simp only [dirTime, h1, lt_asymm h2, h3, ↓reduceIte]
    have htb := C.tb x y z h3 h2
    exact inShortArc_mix_lh_fin9 (C.a x z) (C.a y z) (C.a x y) htb.1 htb.2
  · -- y < x < z: tb y x z gives a(y,z) between a(y,x) and a(x,z)
    simp only [dirTime, h1, lt_asymm h2, lt_asymm h3, ↓reduceIte]
    have htb := C.tb y x z h3 h1
    exact inShortArc_mix_lh_hi_fin9 (C.a x z) (C.a y z) (C.a y x) htb.1 htb.2
  · -- z < x < y: tb z x y gives a(z,y) between a(z,x) and a(x,y)
    simp only [dirTime, lt_asymm h1, h2, h3, ↓reduceIte]
    have htb := C.tb z x y h1 h3
    exact inShortArc_mix_hl_fin9 (C.a z x) (C.a z y) (C.a x y) htb.1 htb.2
  · -- z < y < x: tb z y x gives a(z,x) between a(z,y) and a(y,x)
    simp only [dirTime, lt_asymm h1, h2, lt_asymm h3, ↓reduceIte]
    have htb := C.tb z y x h2 h3
    exact inShortArc_mix_hl_hi_fin9 (C.a z x) (C.a z y) (C.a y x) htb.1 htb.2
  · exact absurd (lt_trans h2 h1) (lt_asymm h3)
  · -- y < z < x: tb y z x gives a(y,x) between a(y,z) and a(z,x)
    simp only [dirTime, lt_asymm h1, lt_asymm h2, lt_asymm h3, ↓reduceIte]
    have htb := C.tb y z x h2 h1
    exact inShortArc_between_hi_fin9 (C.a z x) (C.a y z) (C.a y x) htb.1 htb.2

/-- Generic 5-word singleton-hinge refutation. -/
lemma singleton_hinge_contra (C : TBConfig N 9)
    {u v z1 z2 z3 : Fin 60} {r1 s1 r2 s2 r3 s3 : Fin 18}
    (hdist : u ≠ v ∧ u ≠ z1 ∧ z1 ≠ v ∧ u ≠ z2 ∧ z2 ≠ v ∧ u ≠ z3 ∧ z3 ≠ v)
    (hu1 : ∀ d : Fin 18, edgeCompat u z1 d = true → d = r1)
    (hv1 : ∀ d : Fin 18, edgeCompat z1 v d = true → d = s1)
    (hu2 : ∀ d : Fin 18, edgeCompat u z2 d = true → d = r2)
    (hv2 : ∀ d : Fin 18, edgeCompat z2 v d = true → d = s2)
    (hu3 : ∀ d : Fin 18, edgeCompat u z3 d = true → d = r3)
    (hv3 : ∀ d : Fin 18, edgeCompat z3 v d = true → d = s3)
    (hempty : ∀ d : Fin 18,
      !(edgeCompat u v d && inShortArc r1 s1 d && inShortArc r2 s2 d && inShortArc r3 s3 d) = true)
    (ex_u : ∃ x : Fin N, wordCode C x = poolCode u)
    (ex_v : ∃ x : Fin N, wordCode C x = poolCode v)
    (ex_z1 : ∃ x : Fin N, wordCode C x = poolCode z1)
    (ex_z2 : ∃ x : Fin N, wordCode C x = poolCode z2)
    (ex_z3 : ∃ x : Fin N, wordCode C x = poolCode z3) : False := by
  obtain ⟨xu, hxu⟩ := ex_u
  obtain ⟨xv, hxv⟩ := ex_v
  obtain ⟨x1, hx1⟩ := ex_z1
  obtain ⟨x2, hx2⟩ := ex_z2
  obtain ⟨x3, hx3⟩ := ex_z3
  have ne_of_code : ∀ {a b : Fin N} {ia ib : Fin 60},
      wordCode C a = poolCode ia → wordCode C b = poolCode ib → ia ≠ ib → a ≠ b := by
    intro a b ia ib ha hb hne hab
    subst hab
    exact hne (poolCode_inj ia ib (ha.symm.trans hb))
  have huv : xu ≠ xv := ne_of_code hxu hxv hdist.1
  have hu1_ne : xu ≠ x1 := ne_of_code hxu hx1 hdist.2.1
  have h1v_ne : x1 ≠ xv := ne_of_code hx1 hxv hdist.2.2.1
  have hu2_ne : xu ≠ x2 := ne_of_code hxu hx2 hdist.2.2.2.1
  have h2v_ne : x2 ≠ xv := ne_of_code hx2 hxv hdist.2.2.2.2.1
  have hu3_ne : xu ≠ x3 := ne_of_code hxu hx3 hdist.2.2.2.2.2.1
  have h3v_ne : x3 ≠ xv := ne_of_code hx3 hxv hdist.2.2.2.2.2.2
  have dr1 : dirTime C xu x1 = r1 := hu1 _ (dirTime_edgeCompat C hu1_ne hxu hx1)
  have ds1 : dirTime C x1 xv = s1 := hv1 _ (dirTime_edgeCompat C h1v_ne hx1 hxv)
  have dr2 : dirTime C xu x2 = r2 := hu2 _ (dirTime_edgeCompat C hu2_ne hxu hx2)
  have ds2 : dirTime C x2 xv = s2 := hv2 _ (dirTime_edgeCompat C h2v_ne hx2 hxv)
  have dr3 : dirTime C xu x3 = r3 := hu3 _ (dirTime_edgeCompat C hu3_ne hxu hx3)
  have ds3 : dirTime C x3 xv = s3 := hv3 _ (dirTime_edgeCompat C h3v_ne hx3 hxv)
  have hcompat := dirTime_edgeCompat C huv hxu hxv
  have ha1 := dirTime_arc C hu1_ne h1v_ne huv
  have ha2 := dirTime_arc C hu2_ne h2v_ne huv
  have ha3 := dirTime_arc C hu3_ne h3v_ne huv
  rw [dr1, ds1] at ha1
  rw [dr2, ds2] at ha2
  rw [dr3, ds3] at ha3
  have hbot := hempty (dirTime C xu xv)
  rw [hcompat, ha1, ha2, ha3] at hbot
  cases hbot

lemma hinge0_impossible (C : TBConfig N 9)
    (h : ∀ x ∈ hinge0, ∃ v : Fin N, wordCode C v = poolCode x) : False := by
  refine singleton_hinge_contra C
    (u := 11) (v := 30) (z1 := 52) (z2 := 38) (z3 := 1)
    (r1 := 17) (s1 := 11) (r2 := 11) (s2 := 5) (r3 := 5) (s3 := 17)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (h 11 (by decide)) (h 30 (by decide)) (h 52 (by decide)) (h 38 (by decide)) (h 1 (by decide))

lemma hinge1_impossible (C : TBConfig N 9)
    (h : ∀ x ∈ hinge1, ∃ v : Fin N, wordCode C v = poolCode x) : False := by
  refine singleton_hinge_contra C
    (u := 31) (v := 48) (z1 := 58) (z2 := 7) (z3 := 21)
    (r1 := 0) (s1 := 12) (r2 := 12) (s2 := 6) (r3 := 6) (s3 := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (h 31 (by decide)) (h 48 (by decide)) (h 58 (by decide)) (h 7 (by decide)) (h 21 (by decide))

end SendovN5

/-! ### Part 5: Main Theorems (`|V₃| ≤ 11`, `N ≤ 20`, and `Erdos504.sendov_n5`) -/

/-- **Sharp `M = 9, f = 3` layer bound:** every `TBConfig N 9` has `(flipLayer C 3).card ≤ 11`. -/
theorem flipLayer3_card_le_eleven (C : TBConfig N 9) :
    (flipLayer C 3).card ≤ 11 := by
  classical
  have hle12 : (flipLayer C 3).card ≤ 12 := by
    have h := flipLayer_stride_bound (n := 5) (by omega) C 3
    have hch : Nat.choose (5 - 1) 3 = 4 := by decide
    rw [hch] at h
    omega
  by_contra hgt
  have hcard12 : (flipLayer C 3).card = 12 := by omega
  let V3 := flipLayer C 3
  -- Map each `v ∈ V3` to its canonical word index in `Fin 60`.
  let idxOf : Fin N → Fin 60 := fun v =>
    if hv : v ∈ V3 then (SendovN5.wordCode_mem_pool C hv).choose else 0
  have hidx_spec : ∀ {v : Fin N} (hv : v ∈ V3),
      SendovN5.wordCode C v = SendovN5.poolCode (idxOf v) := by
    intro v hv
    simp only [idxOf, dif_pos hv]
    exact (SendovN5.wordCode_mem_pool C hv).choose_spec
  let S : Finset (Fin 60) := V3.image idxOf
  have hScard : S.card = 12 := by
    rw [Finset.card_image_of_injOn]
    · exact hcard12
    · intro u hu v hv heq
      have h1 := hidx_spec hu
      have h2 := hidx_spec hv
      rw [heq] at h1
      exact SendovN5.wordCode_inj C (h1.trans h2.symm)
  -- Each bucket `b : Fin 72` is hit by at most 1 word in `S`.
  have hle1 : ∀ b : Fin 72, (S.filter (fun i => SendovN5.hits i b = true)).card ≤ 1 := by
    intro b
    refine Finset.card_le_one.mpr ?_
    intro i hi j hj
    simp only [Finset.mem_filter, S, Finset.mem_image] at hi hj
    obtain ⟨⟨u, hu, rfl⟩, hbi⟩ := hi
    obtain ⟨⟨v, hv, rfl⟩, hbj⟩ := hj
    have huv := SendovN5.hits_unique_in_V3 C hu hv (hidx_spec hu) (hidx_spec hv) hbi hbj
    subst huv; rfl
  -- Total incidences across `Fin 72` equal `6 * 12 = 72`.
  have hsum72 : ∑ b : Fin 72, (S.filter (fun i => SendovN5.hits i b = true)).card = 72 := by
    have hcomm :
        ∑ b : Fin 72, (S.filter (fun i => SendovN5.hits i b = true)).card =
        ∑ i ∈ S, (Finset.univ.filter (fun b : Fin 72 => SendovN5.hits i b = true)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hcomm]
    have heach : ∀ i ∈ S,
        (Finset.univ.filter (fun b : Fin 72 => SendovN5.hits i b = true)).card = 6 :=
      fun i _ => SendovN5.hits_card_six i
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, hScard]
  -- Saturation: every bucket `b : Fin 72` is covered by a unique word in `S`.
  have heq1 : ∀ b : Fin 72, (S.filter (fun i => SendovN5.hits i b = true)).card = 1 := by
    intro b
    by_contra hne
    have h0 : (S.filter (fun i => SendovN5.hits i b = true)).card = 0 := by
      have := hle1 b; omega
    have hlt :
        ∑ x : Fin 72, (S.filter (fun i => SendovN5.hits i x = true)).card <
        ∑ _x : Fin 72, (1 : ℕ) := by
      refine Finset.sum_lt_sum (fun x _ => hle1 x) ⟨b, Finset.mem_univ b, by omega⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hlt
    omega
  have hcover : ∀ b : Fin 72, ∃! i, i ∈ S ∧ SendovN5.hits i b = true := by
    intro b
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (heq1 b)
    refine ⟨i, ?_, ?_⟩
    · have hmem : i ∈ S.filter (fun x => SendovN5.hits x b = true) := by rw [hi]; simp
      exact (Finset.mem_filter.mp hmem)
    · intro j hj
      have hmem : j ∈ S.filter (fun x => SendovN5.hits x b = true) := Finset.mem_filter.mpr hj
      rw [hi, Finset.mem_singleton] at hmem
      exact hmem
  have hex_of_mem : ∀ {x : Fin 60}, x ∈ S → ∃ v : Fin N, SendovN5.wordCode C v = SendovN5.poolCode x := by
    intro x hx
    simp only [S, Finset.mem_image] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    exact ⟨v, hidx_spec hv⟩
  rcases SendovN5.exact_cover_contains_hinge hcover with h0 | h1
  · exact SendovN5.hinge0_impossible C (fun x hx => hex_of_mem (h0 x hx))
  · exact SendovN5.hinge1_impossible C (fun x hx => hex_of_mem (h1 x hx))

/-- **Exact `n = 5` (`M = 9`) `TBConfig` bound:** every `TBConfig N 9` satisfies `N ≤ 20`. -/
theorem tbConfig_card_le_twenty (C : TBConfig N 9) : N ≤ 20 := by
  have h1 : (flipLayer C 1).card ≤ 9 := flipLayer_one_card_le (n := 5) (by omega) C
  have h3 : (flipLayer C 3).card ≤ 11 := flipLayer3_card_le_eleven C
  have hunion : (Finset.univ : Finset (Fin N)) ⊆ flipLayer C 1 ∪ flipLayer C 3 := by
    intro v _
    obtain ⟨k, hk⟩ := flipCount_odd (by omega : 2 ≤ 9) C v
    have hle4 : flipCount C v ≤ 4 := by
      let hC : TBConfig N (2 * 5 - 1) := C
      have hsb := flipLayer_stride_bound (n := 5) (by omega) hC (flipCount C v)
      have hv : v ∈ flipLayer hC (flipCount C v) := by simp [flipLayer]; rfl
      have hpos : 1 ≤ (flipLayer hC (flipCount C v)).card := Finset.card_pos.mpr ⟨v, hv⟩
      have hle9 : flipCount C v ≤ 9 := by
        unfold flipCount
        calc ((Finset.range 9).filter _).card ≤ (Finset.range 9).card := Finset.card_filter_le _ _
          _ = 9 := Finset.card_range 9
      have hne9 : flipCount C v ≠ 9 := by
        intro heq9
        have hall : ∀ t ∈ Finset.range 9, bWord C v t ≠ bWord C v (t + 1) := by
          have hsub : (Finset.range 9).filter (fun t => bWord C v t ≠ bWord C v (t + 1)) = Finset.range 9 :=
            Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [Finset.card_range]; exact heq9.ge)
          intro t ht
          rw [← hsub, Finset.mem_filter] at ht
          exact ht.2
        have h01 := hall 0 (by simp)
        have h12 := hall 1 (by simp)
        have hni := bWord_no_island (by omega : 2 ≤ 9) C v 1
        have hback : bWord C v (1 + 2 * 9 - 1) = bWord C v 0 := by
          rw [← bWord_mod (by omega : 2 ≤ 9) C v (1 + 2 * 9 - 1),
              show (1 + 2 * 9 - 1) % (2 * 9) = 0 % (2 * 9) by omega, bWord_mod (by omega)]
        rw [hback] at hni
        rcases hni with h | h
        · exact h12 h
        · exact h01 h.symm
      by_contra hgt4
      have hzero : Nat.choose (5 - 1) (flipCount C v) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      rw [hzero, mul_zero] at hsb
      have hmul_pos : 0 < (2 * 5 - 1 - flipCount C v) * (flipLayer hC (flipCount C v)).card :=
        Nat.mul_pos (by omega) (by omega)
      omega
    have hcases : flipCount C v = 1 ∨ flipCount C v = 3 := by omega
    rw [Finset.mem_union]
    rcases hcases with hc | hc
    · left; simp [flipLayer, hc]
    · right; simp [flipLayer, hc]
  calc N = (Finset.univ : Finset (Fin N)).card := (Fintype.card_fin N).symm
    _ ≤ (flipLayer C 1 ∪ flipLayer C 3).card := Finset.card_le_card hunion
    _ ≤ (flipLayer C 1).card + (flipLayer C 3).card := Finset.card_union_le _ _
    _ ≤ 9 + 11 := by omega
    _ = 20 := by omega

end Erdos504.Crossing

namespace Erdos504

open Real

/-- **Sendov (1995), complete for `n = 5`** (`16 < N ≤ 32`), including the previously open
Band 2 lower-half threshold `N = 21`, proved in pure-kernel Lean. -/
theorem sendov_n5 {N : ℕ} (h1 : 2 ^ (5 - 1) < N) (h2 : N ≤ 2 ^ 5) :
    minimaxAngle N =
      if 2 ^ (5 - 1) + 2 ^ (5 - 3) < N then (1 - 1 / (5 : ℝ)) * π
      else (1 - 2 / (2 * (5 : ℝ) - 1)) * π :=
  sendov_of_tb_bound (n := 5) (by omega) h1 h2 (fun C => by
    have h := Crossing.tbConfig_card_le_twenty C
    omega)

end Erdos504
