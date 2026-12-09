import Erdos504.BooleanProjection
import Erdos504.Main

/-!
# Uniform Stride-2 TBConfig Cardinality Bound (`B1`)

Summing `Erdos504.Crossing.flipLayer_stride_bound` (`BooleanProjection.lean:970`) over all odd
flip counts `f < n` gives an exact computable all-`n` upper bound on every `TBConfig N (2 * n - 1)`:

* `uniformStrideCap n := ∑ f ∈ (Finset.range n).filter (· % 2 = 1), (2 * (2 * n - 1) * (n - 1).choose f) / ((2 * n - 1) - f)`
* `tbConfig_card_le_uniformStrideCap`: for every `n ≥ 2` and `C : TBConfig N (2 * n - 1)`,
  `N ≤ uniformStrideCap n`.
* `three_mul_uniformStrideCap_lt_two_pow`: for every `n ≥ 3`,
  `3 * uniformStrideCap n < 2 ^ (n + 1)`, hence every `TBConfig N (2 * n - 1)` satisfies
  `3 * N < 2 ^ (n + 1)` (`N < (16 / 3) * 2 ^ (n - 3)`), strictly improving the
  `3 * 2 ^ (n - 2)` upper-half bound for all `n ≥ 3`.
* Concrete exact evaluations:
  - `uniformStrideCap 5 = 21` (gap 1 above `20`), closing `minimaxAngle N = (1 - 1 / 5) * π`
    for `N ∈ {22, 23, 24}` (`sendov_n5_ge_22`);
  - `uniformStrideCap 6 = 41` (gap 1 above `40`), closing `minimaxAngle N = (1 - 1 / 6) * π`
    for `N ∈ {42, ..., 48}` (`sendov_n6_ge_42`);
  - `uniformStrideCap 7 = 84` (gap 4 above `80`), `uniformStrideCap 8 = 168` (gap 8 above `160`).
* `sendov_band_two_of_uniform_stride`: for all `n ≥ 3` and `uniformStrideCap n < N ≤ 2 ^ n`,
  `minimaxAngle N = (1 - 1 / n) * π`.

All proofs are elementary pure-kernel Lean using only standard axioms
`{propext, Classical.choice, Quot.sound}`.
-/

namespace Erdos504.Crossing

open scoped BigOperators

/-- Computable uniform stride-2 upper bound obtained by summing `flipLayer_stride_bound`
over all odd flip counts `f < n`. -/
def uniformStrideCap (n : ℕ) : ℕ :=
  ∑ f ∈ (Finset.range n).filter (fun f => f % 2 = 1),
    (2 * (2 * n - 1) * Nat.choose (n - 1) f) / ((2 * n - 1) - f)

/-- **Uniform Stride-2 TBConfig Bound (all `n ≥ 2`):**
every `TBConfig N (2 * n - 1)` has `N ≤ uniformStrideCap n`. -/
theorem tbConfig_card_le_uniformStrideCap {N n : ℕ} (hn : 2 ≤ n)
    (C : TBConfig N (2 * n - 1)) :
    N ≤ uniformStrideCap n := by
  classical
  have hM : 2 ≤ 2 * n - 1 := by omega
  let oddF : Finset ℕ := (Finset.range n).filter (fun f => f % 2 = 1)
  have hcov : (Finset.univ : Finset (Fin N)) = oddF.biUnion (fun f => flipLayer C f) := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_biUnion, oddF, Finset.mem_filter, Finset.mem_range,
      flipLayer, true_and, true_iff]
    refine ⟨flipCount C v, ⟨?_, ?_⟩, rfl⟩
    · have hle := two_mul_flipCount_le hM C v
      omega
    · obtain ⟨k, hk⟩ := flipCount_odd hM C v
      omega
  have hdisj : Set.PairwiseDisjoint (oddF : Set ℕ) (fun f => flipLayer C f) := by
    intro f₁ _ f₂ _ hne
    change Disjoint (flipLayer C f₁) (flipLayer C f₂)
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [flipLayer, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
    exact hne (hv₁.symm.trans hv₂)
  have hcard : N = ∑ f ∈ oddF, (flipLayer C f).card := by
    have h1 := congrArg Finset.card hcov
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_biUnion hdisj] at h1
    exact h1
  rw [hcard]
  refine Finset.sum_le_sum ?_
  intro f hf
  simp only [oddF, Finset.mem_filter, Finset.mem_range] at hf
  have hpos : 0 < (2 * n - 1) - f := by omega
  have hbd := flipLayer_stride_bound hn C f
  rw [Nat.le_div_iff_mul_le hpos, mul_comm]
  exact hbd

/-- Rational odd-binomial sum `D m = 2 * ∑_{f odd ≤ m} C(m, f) / (2m + 1 - f)`. -/
private def oddBinomSum (m : ℕ) : ℚ :=
  2 * ∑ f ∈ (Finset.range (m + 1)).filter (fun f => f % 2 = 1),
    (Nat.choose m f : ℚ) / ((2 * m + 1 - f : ℕ) : ℚ)

/-- Elementary termwise identity for all `m ≥ 1` and `f : ℕ`:
`(2m + 1 - f) * (2 * C(m, f) + C(m, f - 1)) = (4m + 2) * C(m, f) + m * C(m - 1, f - 2)`
(with `C(m, -1) = 0`, `C(m - 1, -2) = 0`). -/
private lemma choose_poly_identity (m f : ℕ) (hm : 1 ≤ m) (hf : f ≤ m + 1) :
    ((2 * m + 1 - f : ℕ) : ℚ) *
      (2 * (Nat.choose m f : ℚ) + if 1 ≤ f then (Nat.choose m (f - 1) : ℚ) else 0) =
    (4 * (m : ℚ) + 2) * (Nat.choose m f : ℚ) +
      if 2 ≤ f then (m : ℚ) * (Nat.choose (m - 1) (f - 2) : ℚ) else 0 := by
  have hcast : ((2 * m + 1 - f : ℕ) : ℚ) = 2 * (m : ℚ) + 1 - (f : ℚ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hcast]
  rcases f with _ | _ | k
  · simp; ring
  · simp only [show (0 : ℕ) + 1 = 1 from rfl, le_refl, ↓reduceIte, tsub_self,
      Nat.choose_zero_right, Nat.choose_one_right, Nat.reduceLeDiff, add_zero]
    push_cast
    ring
  · have h1 : 1 ≤ k + 1 + 1 := by omega
    have h2 : 2 ≤ k + 1 + 1 := by omega
    have h_sub1 : k + 1 + 1 - 1 = k + 1 := by omega
    have h_sub2 : k + 1 + 1 - 2 = k := by omega
    simp only [h1, h2, h_sub1, h_sub2, ↓reduceIte]
    -- Use `f * C(m, f) = m * C(m - 1, f - 1)` for `f = k + 2` and `f = k + 1`,
    -- plus Pascal's identity `C(m, k + 1) = C(m - 1, k) + C(m - 1, k + 1)`.
    have hab1 : (k + 2) * Nat.choose m (k + 2) = m * Nat.choose (m - 1) (k + 1) := by
      have h := Nat.add_one_mul_choose_eq (m - 1) (k + 1)
      have hm1 : m - 1 + 1 = m := by omega
      rw [hm1] at h
      linarith
    have hab2 : (k + 1) * Nat.choose m (k + 1) = m * Nat.choose (m - 1) k := by
      have h := Nat.add_one_mul_choose_eq (m - 1) k
      have hm1 : m - 1 + 1 = m := by omega
      rw [hm1] at h
      linarith
    have hpas : Nat.choose m (k + 1) = Nat.choose (m - 1) k + Nat.choose (m - 1) (k + 1) := by
      have hm1 : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm1]
      rw [Nat.choose_succ_succ]
    have hab1q : ((k : ℚ) + 2) * (Nat.choose m (k + 1 + 1) : ℚ) =
        (m : ℚ) * (Nat.choose (m - 1) (k + 1) : ℚ) := by exact_mod_cast hab1
    have hab2q : ((k : ℚ) + 1) * (Nat.choose m (k + 1) : ℚ) =
        (m : ℚ) * (Nat.choose (m - 1) k : ℚ) := by exact_mod_cast hab2
    have hpasq : (Nat.choose m (k + 1) : ℚ) =
        (Nat.choose (m - 1) k : ℚ) + (Nat.choose (m - 1) (k + 1) : ℚ) := by exact_mod_cast hpas
    push_cast
    linear_combination -2 * hab1q - hab2q + 2 * (m : ℚ) * hpasq

/-- Exact sum of odd-index and even-index binomial coefficients on `Finset.range (m + 1)`. -/
private lemma sum_choose_odd_even (m : ℕ) (hm : 1 ≤ m) :
    (∑ f ∈ (Finset.range (m + 1)).filter (fun f => f % 2 = 1), (Nat.choose m f : ℚ)) =
      2 ^ (m - 1) ∧
    (∑ f ∈ (Finset.range (m + 1)).filter (fun f => f % 2 = 0), (Nat.choose m f : ℚ)) =
      2 ^ (m - 1) := by
  have hadd :
      (∑ f ∈ (Finset.range (m + 1)).filter (fun f => f % 2 = 1), (Nat.choose m f : ℚ)) +
      (∑ f ∈ (Finset.range (m + 1)).filter (fun f => f % 2 = 0), (Nat.choose m f : ℚ)) =
      2 ^ m := by
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1))
      (fun f => f % 2 = 1) (fun f => (Nat.choose m f : ℚ))
    have hneg : (Finset.range (m + 1)).filter (fun f => ¬ f % 2 = 1) =
        (Finset.range (m + 1)).filter (fun f => f % 2 = 0) := by
      ext f; simp only [Finset.mem_filter, Finset.mem_range]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    rw [hneg] at hpart
    rw [hpart]
    have htot : ∑ f ∈ Finset.range (m + 1), Nat.choose m f = 2 ^ m := Nat.sum_range_choose m
    exact_mod_cast htot
  have hsub :
      (∑ f ∈ (Finset.range (m + 1)).filter (fun f => f % 2 = 0), (Nat.choose m f : ℚ)) -
      (∑ f ∈ (Finset.range (m + 1)).filter (fun f => f % 2 = 1), (Nat.choose m f : ℚ)) = 0 := by
    have halt : ∑ f ∈ Finset.range (m + 1), (-1 : ℚ) ^ f * (Nat.choose m f : ℚ) = 0 := by
      have h := Int.alternating_sum_range_choose_of_ne (n := m) (by omega)
      have hq : (∑ f ∈ Finset.range (m + 1), ((-1 : ℤ) ^ f * (Nat.choose m f : ℤ) : ℚ)) = 0 := by
        exact_mod_cast h
      simpa using hq
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1))
      (fun f => f % 2 = 0) (fun f => (-1 : ℚ) ^ f * (Nat.choose m f : ℚ))
    have hneg : (Finset.range (m + 1)).filter (fun f => ¬ f % 2 = 0) =
        (Finset.range (m + 1)).filter (fun f => f % 2 = 1) := by
      ext f; simp only [Finset.mem_filter, Finset.mem_range]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    rw [hneg, halt] at hpart
    have hev : ∑ f ∈ (Finset.range (m + 1)).filter (fun f => f % 2 = 0),
        (-1 : ℚ) ^ f * (Nat.choose m f : ℚ) =
        ∑ f ∈ (Finset.range (m + 1)).filter (fun f => f % 2 = 0), (Nat.choose m f : ℚ) := by
      refine Finset.sum_congr rfl fun f hf => ?_
      simp only [Finset.mem_filter] at hf
      have he : Even f := Nat.even_iff.mpr hf.2
      rw [he.neg_one_pow, one_mul]
    have hod : ∑ f ∈ (Finset.range (m + 1)).filter (fun f => f % 2 = 1),
        (-1 : ℚ) ^ f * (Nat.choose m f : ℚ) =
        -(∑ f ∈ (Finset.range (m + 1)).filter (fun f => f % 2 = 1), (Nat.choose m f : ℚ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun f hf => ?_
      simp only [Finset.mem_filter] at hf
      have ho : Odd f := Nat.odd_iff.mpr hf.2
      rw [ho.neg_one_pow]
      ring
    rw [hev, hod] at hpart
    linarith
  have hpow : (2 : ℚ) ^ m = 2 * (2 : ℚ) ^ (m - 1) := by
    have hm1 : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm1]
    rw [pow_succ]; ring
  constructor <;> linarith

/-- Exact two-term recurrence for `oddBinomSum`:
`(4 * m + 2) * oddBinomSum m + m * oddBinomSum (m - 1) = 3 * 2 ^ m` for all `m ≥ 1`. -/
private lemma oddBinomSum_rec (m : ℕ) (hm : 1 ≤ m) :
    (4 * (m : ℚ) + 2) * oddBinomSum m + (m : ℚ) * oddBinomSum (m - 1) = 3 * (2 : ℚ) ^ m := by
  let S := (Finset.range (m + 2)).filter (fun f => f % 2 = 1)
  have hterm : ∀ f ∈ S,
      2 * (Nat.choose m f : ℚ) + (if 1 ≤ f then (Nat.choose m (f - 1) : ℚ) else 0) =
      (4 * (m : ℚ) + 2) * ((Nat.choose m f : ℚ) / ((2 * m + 1 - f : ℕ) : ℚ)) +
      (if 2 ≤ f then (m : ℚ) * ((Nat.choose (m - 1) (f - 2) : ℚ) / ((2 * m + 1 - f : ℕ) : ℚ))
        else 0) := by
    intro f hf
    simp only [S, Finset.mem_filter, Finset.mem_range] at hf
    have hden_pos : 0 < 2 * m + 1 - f := by omega
    have hden_ne : ((2 * m + 1 - f : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hid := choose_poly_identity m f hm (by omega)
    have hdiv := congrArg (fun x : ℚ => x / ((2 * m + 1 - f : ℕ) : ℚ)) hid
    rw [mul_div_cancel_left₀ _ hden_ne] at hdiv
    rw [hdiv, add_div, mul_div_assoc]
    congr 1
    split_ifs <;> simp [mul_div_assoc]
  have hsum := Finset.sum_congr rfl hterm
  -- Compute LHS of `hsum`:
  have hlhs1 : ∑ f ∈ S, (Nat.choose m f : ℚ) = (2 : ℚ) ^ (m - 1) := by
    have hsub : ∑ f ∈ S, (Nat.choose m f : ℚ) =
        ∑ f ∈ (Finset.range (m + 1)).filter (fun f => f % 2 = 1), (Nat.choose m f : ℚ) := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro f hf
        simp only [S, Finset.mem_filter, Finset.mem_range] at hf ⊢
        exact ⟨by omega, hf.2⟩
      · intro f hf hnot
        simp only [S, Finset.mem_filter, Finset.mem_range] at hf hnot
        have hfm : f = m + 1 := by omega
        subst hfm
        simp
    rw [hsub]
    exact (sum_choose_odd_even m hm).1
  have hlhs2 : ∑ f ∈ S, (if 1 ≤ f then (Nat.choose m (f - 1) : ℚ) else 0) =
      (2 : ℚ) ^ (m - 1) := by
    have hbij : ∑ f ∈ S, (if 1 ≤ f then (Nat.choose m (f - 1) : ℚ) else 0) =
        ∑ g ∈ (Finset.range (m + 1)).filter (fun g => g % 2 = 0), (Nat.choose m g : ℚ) := by
      refine Finset.sum_nbij (fun f => f - 1) ?_ ?_ ?_ ?_
      · intro f hf
        simp only [S, Finset.mem_filter, Finset.mem_range] at hf ⊢
        omega
      · intro f₁ hf₁ f₂ hf₂ heq
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hf₁ hf₂
        dsimp only at heq
        omega
      · intro g hg
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hg
        refine ⟨g + 1, ?_, ?_⟩
        · simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]; omega
        · dsimp only; omega
      · intro f hf
        simp only [S, Finset.mem_filter, Finset.mem_range] at hf
        have hge : 1 ≤ f := by omega
        simp [hge]
    rw [hbij]
    exact (sum_choose_odd_even m hm).2
  have hrhs1 :
      ∑ f ∈ S, (Nat.choose m f : ℚ) / ((2 * m + 1 - f : ℕ) : ℚ) = oddBinomSum m / 2 := by
    unfold oddBinomSum
    rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℚ) ≠ 0)]
    symm
    refine Finset.sum_subset ?_ ?_
    · intro f hf
      simp only [S, Finset.mem_filter, Finset.mem_range] at hf ⊢
      exact ⟨by omega, hf.2⟩
    · intro f hf hnot
      simp only [S, Finset.mem_filter, Finset.mem_range] at hf hnot
      have hfm : f = m + 1 := by omega
      subst hfm
      simp
  have hrhs2 :
      ∑ f ∈ S, (if 2 ≤ f then (m : ℚ) * ((Nat.choose (m - 1) (f - 2) : ℚ) /
        ((2 * m + 1 - f : ℕ) : ℚ)) else 0) =
      (m : ℚ) * (oddBinomSum (m - 1) / 2) := by
    unfold oddBinomSum
    rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℚ) ≠ 0), Finset.mul_sum]
    have hsplit : S = (S.filter (fun f => 2 ≤ f)) ∪ (S.filter (fun f => ¬ 2 ≤ f)) := by
      ext f; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint (S.filter (fun f => 2 ≤ f)) (S.filter (fun f => ¬ 2 ≤ f)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    rw [hsplit, Finset.sum_union hdisj]
    have hzero : ∑ f ∈ S.filter (fun f => ¬ 2 ≤ f),
        (if 2 ≤ f then (m : ℚ) * ((Nat.choose (m - 1) (f - 2) : ℚ) /
          ((2 * m + 1 - f : ℕ) : ℚ)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun f hf => ?_
      simp only [Finset.mem_filter] at hf
      simp [hf.2]
    rw [hzero, add_zero]
    refine Finset.sum_nbij (fun f => f - 2) ?_ ?_ ?_ ?_
    · intro f hf
      simp only [S, Finset.mem_filter, Finset.mem_range] at hf ⊢
      omega
    · intro f₁ hf₁ f₂ hf₂ heq
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hf₁ hf₂
      dsimp only at heq
      omega
    · intro g hg
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hg
      refine ⟨g + 2, ?_, ?_⟩
      · simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]; omega
      · dsimp only; omega
    · intro f hf
      simp only [S, Finset.mem_filter, Finset.mem_range] at hf
      have hge : 2 ≤ f := hf.2
      simp only [hge, ↓reduceIte]
      have hden : 2 * m + 1 - f = 2 * (m - 1) + 1 - (f - 2) := by omega
      rw [hden]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hlhs1, hlhs2,
      Finset.sum_add_distrib, ← Finset.mul_sum, hrhs1, hrhs2] at hsum
  have hpow : (2 : ℚ) ^ m = 2 * (2 : ℚ) ^ (m - 1) := by
    have hm1 : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm1]
    rw [pow_succ]; ring
  linarith

/-- Joint sharp upper and lower bounds on `oddBinomSum m` for all `m ≥ 2`:
`2 * 2 ^ m < 3 * (m + 1) * oddBinomSum m` and `3 * (2 * m + 1) * oddBinomSum m < 4 * 2 ^ m`. -/
private lemma oddBinomSum_bounds (m : ℕ) (hm : 2 ≤ m) :
    2 * (2 : ℚ) ^ m < 3 * ((m : ℚ) + 1) * oddBinomSum m ∧
    3 * (2 * (m : ℚ) + 1) * oddBinomSum m < 4 * (2 : ℚ) ^ m := by
  induction m, hm using Nat.le_induction with
  | base =>
    have hd2 : oddBinomSum 2 = 1 := by
      unfold oddBinomSum
      norm_num [Finset.sum_filter, Finset.sum_range_succ]
    rw [hd2]
    norm_num
  | succ k hk ih =>
    obtain ⟨hlo, hhi⟩ := ih
    have hrec := oddBinomSum_rec (k + 1) (by omega)
    have hrec' : (4 * ((k : ℚ) + 1) + 2) * oddBinomSum (k + 1) +
        ((k : ℚ) + 1) * oddBinomSum k = 3 * (2 : ℚ) ^ (k + 1) := by
      simpa [Nat.cast_add, Nat.cast_one] using hrec
    have hpow : (2 : ℚ) ^ (k + 1) = 2 * (2 : ℚ) ^ k := by rw [pow_succ]; ring
    have hupper : 3 * (2 * ((k : ℚ) + 1) + 1) * oddBinomSum (k + 1) < 4 * (2 : ℚ) ^ (k + 1) := by
      linarith
    have hlower : 2 * (2 : ℚ) ^ (k + 1) < 3 * (((k : ℚ) + 1) + 1) * oddBinomSum (k + 1) := by
      have hpos1 : (0 : ℚ) < 2 * (k : ℚ) + 1 := by positivity
      have hpos2 : (0 : ℚ) < 4 * (k : ℚ) + 6 := by positivity
      have h1 : 3 * (4 * (k : ℚ) + 6) * oddBinomSum (k + 1) =
          9 * (2 : ℚ) ^ (k + 1) - 3 * ((k : ℚ) + 1) * oddBinomSum k := by linarith
      have hmul : 3 * (2 * (k : ℚ) + 1) * ((k : ℚ) + 1) * oddBinomSum k <
          4 * ((k : ℚ) + 1) * (2 : ℚ) ^ k := by
        have hk1 : (0 : ℚ) < (k : ℚ) + 1 := by positivity
        nlinarith
      have hstep : (2 * (k : ℚ) + 1) * (3 * (4 * (k : ℚ) + 6) * oddBinomSum (k + 1)) >
          (16 * (k : ℚ) + 7) * (2 : ℚ) ^ (k + 1) := by
        nlinarith
      have hneed : (16 * (k : ℚ) + 7) * ((k : ℚ) + 2) > 2 * (4 * (k : ℚ) + 6) * (2 * (k : ℚ) + 1) := by
        nlinarith
      have h2pos : (0 : ℚ) < (2 : ℚ) ^ (k + 1) := by positivity
      have hfinal : (2 * (k : ℚ) + 1) * (4 * (k : ℚ) + 6) *
          (3 * (((k : ℚ) + 1) + 1) * oddBinomSum (k + 1)) >
          (2 * (k : ℚ) + 1) * (4 * (k : ℚ) + 6) * (2 * (2 : ℚ) ^ (k + 1)) := by
        nlinarith
      nlinarith
    exact ⟨by simpa [Nat.cast_add, Nat.cast_one] using hlower,
           by simpa [Nat.cast_add, Nat.cast_one] using hupper⟩

/-- **All-`n` Closed-Form Uniform Stride Bound (`n ≥ 3`):**
`3 * uniformStrideCap n < 2 ^ (n + 1)` (i.e. `uniformStrideCap n < (16 / 3) * 2 ^ (n - 3)`). -/
theorem three_mul_uniformStrideCap_lt_two_pow {n : ℕ} (hn : 3 ≤ n) :
    3 * uniformStrideCap n < 2 ^ (n + 1) := by
  have hm : 2 ≤ n - 1 := by omega
  have hupper := (oddBinomSum_bounds (n - 1) hm).2
  have hcast_le : (uniformStrideCap n : ℚ) ≤ (2 * ((n - 1 : ℕ) : ℚ) + 1) * oddBinomSum (n - 1) := by
    unfold uniformStrideCap oddBinomSum
    have hM_eq : 2 * (n - 1) + 1 = 2 * n - 1 := by omega
    have hrange : (n - 1) + 1 = n := by omega
    rw [hrange, Finset.mul_sum, Finset.mul_sum]
    push_cast
    refine Finset.sum_le_sum fun f hf => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hf
    have hden_pos : (0 : ℚ) < ((2 * n - 1 - f : ℕ) : ℚ) := by
      exact_mod_cast (show 0 < 2 * n - 1 - f by omega)
    have hnat_div : ((2 * (2 * n - 1) * Nat.choose (n - 1) f / ((2 * n - 1) - f) : ℕ) : ℚ) ≤
        ((2 * (2 * n - 1) * Nat.choose (n - 1) f : ℕ) : ℚ) / (((2 * n - 1) - f : ℕ) : ℚ) := by
      rw [le_div_iff₀ hden_pos]
      have hmul : (2 * (2 * n - 1) * Nat.choose (n - 1) f / ((2 * n - 1) - f)) *
          ((2 * n - 1) - f) ≤ 2 * (2 * n - 1) * Nat.choose (n - 1) f :=
        Nat.div_mul_le_self _ _
      exact_mod_cast hmul
    refine hnat_div.trans (le_of_eq ?_)
    have hM_q : ((2 * n - 1 : ℕ) : ℚ) = 2 * ((n - 1 : ℕ) : ℚ) + 1 := by exact_mod_cast hM_eq.symm
    have hden_q : (((2 * n - 1) - f : ℕ) : ℚ) = ((2 * (n - 1) + 1 - f : ℕ) : ℚ) := by
      congr 1; omega
    rw [hden_q]
    push_cast
    rw [hM_q]
    ring
  have hpow : 4 * (2 : ℚ) ^ (n - 1) = (2 : ℚ) ^ (n + 1) := by
    have hsplit : n + 1 = (n - 1) + 2 := by omega
    rw [hsplit, pow_add]; ring
  have hq : 3 * (uniformStrideCap n : ℚ) < (2 : ℚ) ^ (n + 1) := by linarith
  exact_mod_cast hq

/-- **All-`n` Uniform `TBConfig` Bound (`n ≥ 3`):**
every `TBConfig N (2 * n - 1)` satisfies `3 * N < 2 ^ (n + 1)`. -/
theorem tbConfig_three_mul_card_lt_two_pow {N n : ℕ} (hn : 3 ≤ n)
    (C : TBConfig N (2 * n - 1)) :
    3 * N < 2 ^ (n + 1) := by
  have h1 := tbConfig_card_le_uniformStrideCap (by omega) C
  have h2 := three_mul_uniformStrideCap_lt_two_pow hn
  omega

-- Exact evaluations of `uniformStrideCap` for `n = 5, 6, 7, 8`.
lemma uniformStrideCap_five : uniformStrideCap 5 = 21 := by decide
lemma uniformStrideCap_six : uniformStrideCap 6 = 41 := by decide
lemma uniformStrideCap_seven : uniformStrideCap 7 = 84 := by decide
lemma uniformStrideCap_eight : uniformStrideCap 8 = 168 := by decide

/-- Exact `n = 5` uniform stride bound: every `TBConfig N 9` satisfies `N ≤ 21`. -/
theorem tbConfig_card_le_twentyOne {N : ℕ} (C : TBConfig N 9) : N ≤ 21 := by
  simpa [uniformStrideCap_five] using tbConfig_card_le_uniformStrideCap (n := 5) (by omega) C

/-- Exact `n = 6` uniform stride bound: every `TBConfig N 11` satisfies `N ≤ 41`. -/
theorem tbConfig_card_le_fortyOne {N : ℕ} (C : TBConfig N 11) : N ≤ 41 := by
  simpa [uniformStrideCap_six] using tbConfig_card_le_uniformStrideCap (n := 6) (by omega) C

end Erdos504.Crossing

namespace Erdos504

open scoped Real EuclideanGeometry

/-- **Uniform Stride Band-2 Corollary (all `n ≥ 3`):**
for every `n ≥ 3` and every `N` with `Crossing.uniformStrideCap n < N ≤ 2 ^ n`,
`minimaxAngle N = (1 - 1 / n) * π`. -/
theorem sendov_band_two_of_uniform_stride {n N : ℕ} (hn : 3 ≤ n)
    (h1 : Crossing.uniformStrideCap n < N) (h2 : N ≤ 2 ^ n) :
    minimaxAngle N = (1 - 1 / (n : ℝ)) * π := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hinv_pos : 0 < 1 / (n : ℝ) := by positivity
  have hinv_le : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hv0 : 0 ≤ (1 - 1 / (n : ℝ)) * π := mul_nonneg (by linarith) Real.pi_pos.le
  have hvπ : (1 - 1 / (n : ℝ)) * π ≤ π := by nlinarith [Real.pi_pos]
  apply minimaxAngle_eq_of_bounds hv0 hvπ
  · intro S hcard
    by_contra h
    push Not at h
    obtain ⟨C⟩ := Crossing.second_band_to_tb n (by omega) S h
    have hle := Crossing.tbConfig_card_le_uniformStrideCap (by omega) C
    omega
  · intro ε hε
    obtain ⟨S, hcard, hS⟩ := szekeres_upper (by omega : 0 < n) hε
    exact ⟨S, by omega, fun x hx z hz y hy hxz hyz _ => hS x hx z hz y hy hxz hyz⟩

/-- **All-`n` `< (16/3) * 2^(n-3)` Band-2 Corollary (`n ≥ 3`):**
whenever `2 ^ (n + 1) ≤ 3 * N` and `N ≤ 2 ^ n`, `minimaxAngle N = (1 - 1 / n) * π`. -/
theorem sendov_band_two_of_two_pow_div_three {n N : ℕ} (hn : 3 ≤ n)
    (h1 : 2 ^ (n + 1) ≤ 3 * N) (h2 : N ≤ 2 ^ n) :
    minimaxAngle N = (1 - 1 / (n : ℝ)) * π := by
  have hcap := Crossing.three_mul_uniformStrideCap_lt_two_pow hn
  exact sendov_band_two_of_uniform_stride hn (by omega) h2

/-- **Sendov `n = 5` Band 2 for `22 ≤ N ≤ 32`** (closing `N = 22, 23, 24`, leaving only `N = 21`
in the entire `n = 5` interval `16 < N ≤ 32`). -/
theorem sendov_n5_ge_22 {N : ℕ} (h1 : 22 ≤ N) (h2 : N ≤ 32) :
    minimaxAngle N = (1 - 1 / (5 : ℝ)) * π := by
  apply sendov_band_two_of_uniform_stride (n := 5) (by omega)
  · rw [Crossing.uniformStrideCap_five]; omega
  · omega

/-- **Sendov `n = 6` Band 2 for `42 ≤ N ≤ 64`** (closing `N = 42, 43, 44, 45, 46, 47, 48`,
leaving only `N = 41` in the entire `n = 6` interval `32 < N ≤ 64`). -/
theorem sendov_n6_ge_42 {N : ℕ} (h1 : 42 ≤ N) (h2 : N ≤ 64) :
    minimaxAngle N = (1 - 1 / (6 : ℝ)) * π := by
  apply sendov_band_two_of_uniform_stride (n := 6) (by omega)
  · rw [Crossing.uniformStrideCap_six]; omega
  · omega

end Erdos504
