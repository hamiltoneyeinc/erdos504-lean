import Erdos504.Defs
import Erdos504.SmallCases
import Erdos504.Upper
import Erdos504.CrossingPotential
import Erdos504.TransversalReduction
import Erdos504.ErdosSzekeresStrict
import Erdos504.BooleanProjection
import Erdos504.SemanticBridge

/-!
# Erdős Problem #504 (Blumenthal's Minimax Angle Problem) — Main Theorems

This module exports verbatim pure-kernel Lean 4 proofs for `FormalConjectures/ErdosProblems/504.lean`:

* `Erdos504.erdos_504` (`α_{2^n} = (1 - 1 / n) * π` for `n ≥ 3`),
* `Erdos504.erdos_504.variants.endpoint` (`α_{2^n - 1} = (1 - 1 / n) * π` for `n ≥ 3`),
* `Erdos504.erdos_504.variants.erdos_szekeres_1960`,
* `Erdos504.erdos_504.variants.szekeres_lower`,
* `Erdos504.erdos_504.variants.szekeres_upper`,

together with the word-free odd-circumference bound
`Crossing.TBConfig.card_le_three_mul_two_pow : N ≤ 3 * 2 ^ (n - 2)`,
which proves Sendov's Band 1 for all `n ≥ 3`, Sendov's Band 2 for all `n ≥ 3` with
`3 * 2 ^ (n - 2) < N ≤ 2 ^ n`, and the complete `erdos_504.variants.sendov` theorem for
`n = 3` and `n = 4`, plus the exact reduction `sendov_of_tb_bound` isolating the sole
remaining open band `2 ^ (n - 1) + 2 ^ (n - 3) < N ≤ 3 * 2 ^ (n - 2)` (`n ≥ 5`).
-/

open scoped Real EuclideanGeometry

namespace Erdos504

namespace Crossing

/-- **Word-free odd-circumference bound:** for every `n ≥ 2` and every `TBConfig N (2 * n - 1)`,
`N ≤ 3 * 2 ^ (n - 2)`. Uses only `(NZ)` and `(WAR)` via the top-phase split `S_top` / `S_rest`. -/
theorem TBConfig.card_le_three_mul_two_pow {N n : ℕ} (hn : 2 ≤ n)
    (C : TBConfig N (2 * n - 1)) :
    N ≤ 3 * 2 ^ (n - 2) := by
  classical
  let m : ℕ := n - 1
  have hm1 : 1 ≤ m := by omega
  have hM : 2 * n - 1 = 2 * m + 1 := by omega
  have hm_sub : m - 1 = n - 2 := by omega
  let S_top : Finset (Fin N) :=
    Finset.univ.filter (fun i => ∃ j : Fin N, i < j ∧ (C.a i j).val = 2 * m)
  let S_rest : Finset (Fin N) :=
    Finset.univ.filter (fun i => ¬ ∃ j : Fin N, i < j ∧ (C.a i j).val = 2 * m)
  have hsplit : S_top.card + S_rest.card = N := by
    have hdisj : Disjoint S_top S_rest := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2; exact h2 h1
    have hunion : S_top ∪ S_rest = Finset.univ := by
      ext i; simp only [S_top, S_rest, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; exact em _
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  -- 1. Bound `S_rest.card ≤ 2 ^ m` using the `m` pairs `{0,1}, ..., {2m-2, 2m-1}`.
  let codeRest : Fin N → (Fin m → Bool) := fun i s =>
    decide (∃ j : Fin N, i < j ∧ (C.a i j).val < 2 * m ∧ (C.a i j).val / 2 = s.val)
  have hrest_inj : Set.InjOn codeRest (S_rest : Set (Fin N)) := by
    intro i hi j hj hcode
    by_contra hne
    have hcontra : ∀ u v : Fin N, u ∈ S_rest → v ∈ S_rest → u < v →
        codeRest u = codeRest v → False := by
      intro u v hu _ huv heq
      have hu_not : ¬ ∃ w : Fin N, u < w ∧ (C.a u w).val = 2 * m :=
        (Finset.mem_filter.mp hu).2
      have hlt_top : (C.a u v).val < 2 * m := by
        have hlt := (C.a u v).isLt
        have hne_top : (C.a u v).val ≠ 2 * m := fun h => hu_not ⟨v, huv, h⟩
        omega
      let s : Fin m := ⟨(C.a u v).val / 2, by omega⟩
      have hu_s : codeRest u s = true := by
        simp only [codeRest, decide_eq_true_eq]
        exact ⟨v, huv, hlt_top, rfl⟩
      have hv_s : codeRest v s = true := by rw [← heq]; exact hu_s
      simp only [codeRest, decide_eq_true_eq] at hv_s
      obtain ⟨w, hvw, _, hdiv⟩ := hv_s
      have hnz := C.nz u v w huv hvw
      have hs : s.val = (C.a u v).val / 2 := rfl
      omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hcontra i j (Finset.mem_coe.mp hi) (Finset.mem_coe.mp hj) hlt hcode
    · exact hcontra j i (Finset.mem_coe.mp hj) (Finset.mem_coe.mp hi) hgt hcode.symm
  have hrest_card : S_rest.card ≤ 2 ^ m := by
    have h := Finset.card_le_card_of_injOn codeRest
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hrest_inj
    simpa [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using h
  -- 2. Bound `S_top.card ≤ 2 ^ (m - 1)` using the `m - 1` pairs `{1,2}, ..., {2m-3, 2m-2}`.
  let codeTop : Fin N → (Fin (m - 1) → Bool) := fun i s =>
    decide (∃ j : Fin N, i < j ∧ 1 ≤ (C.a i j).val ∧ (C.a i j).val ≤ 2 * m - 2 ∧
      ((C.a i j).val - 1) / 2 = s.val)
  have htop_inj : Set.InjOn codeTop (S_top : Set (Fin N)) := by
    intro i hi j hj hcode
    by_contra hne
    have hcontra : ∀ u v : Fin N, u ∈ S_top → v ∈ S_top → u < v →
        codeTop u = codeTop v → False := by
      intro u v hu hv huv heq
      obtain ⟨ju, huju, haju⟩ := (Finset.mem_filter.mp hu).2
      obtain ⟨jv, hvjv, hajv⟩ := (Finset.mem_filter.mp hv).2
      have hne0 : (C.a u v).val ≠ 0 := by
        intro h0
        exact C.war u v ju huv huju ⟨h0, by omega⟩
      have hle_hi : (C.a u v).val ≤ 2 * m - 2 := by
        have hnz := C.nz u v jv huv hvjv
        have hlt := (C.a u v).isLt
        omega
      have hge1 : 1 ≤ (C.a u v).val := by omega
      let s : Fin (m - 1) := ⟨((C.a u v).val - 1) / 2, by omega⟩
      have hu_s : codeTop u s = true := by
        simp only [codeTop, decide_eq_true_eq]
        exact ⟨v, huv, hge1, hle_hi, rfl⟩
      have hv_s : codeTop v s = true := by rw [← heq]; exact hu_s
      simp only [codeTop, decide_eq_true_eq] at hv_s
      obtain ⟨w, hvw, hw1, _, hdiv⟩ := hv_s
      have hnz := C.nz u v w huv hvw
      have hs : s.val = ((C.a u v).val - 1) / 2 := rfl
      omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hcontra i j (Finset.mem_coe.mp hi) (Finset.mem_coe.mp hj) hlt hcode
    · exact hcontra j i (Finset.mem_coe.mp hj) (Finset.mem_coe.mp hi) hgt hcode.symm
  have htop_card : S_top.card ≤ 2 ^ (m - 1) := by
    have h := Finset.card_le_card_of_injOn codeTop
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) htop_inj
    simpa [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using h
  have hpow : 2 ^ m = 2 * 2 ^ (n - 2) := by
    have : m = (n - 2) + 1 := by omega
    rw [this, pow_succ']
  rw [hm_sub] at htop_card
  omega

end Crossing

private lemma ne_of_angle_pos {x z y : ℂ} (hxz : x ≠ z)
    (hpos : 0 < EuclideanGeometry.angle x z y) : x ≠ y := by
  intro heq
  subst heq
  have h0 : EuclideanGeometry.angle x z x = 0 := by
    unfold EuclideanGeometry.angle
    exact InnerProductGeometry.angle_self (sub_ne_zero.mpr hxz)
  linarith

private lemma one_sub_inv_bounds {n : ℕ} (hn : 3 ≤ n) :
    0 ≤ (1 - 1 / (n : ℝ)) * π ∧ (1 - 1 / (n : ℝ)) * π ≤ π := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hinv_pos : 0 < 1 / (n : ℝ) := by positivity
  have hinv_le : 1 / (n : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  constructor
  · exact mul_nonneg (by linarith) Real.pi_pos.le
  · nlinarith [Real.pi_pos]

private lemma one_sub_two_div_bounds {n : ℕ} (hn : 3 ≤ n) :
    0 ≤ (1 - 2 / (2 * (n : ℝ) - 1)) * π ∧ (1 - 2 / (2 * (n : ℝ) - 1)) * π ≤ π := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < 2 * (n : ℝ) - 1 := by linarith
  have hfrac_pos : 0 < 2 / (2 * (n : ℝ) - 1) := by positivity
  have hfrac_le : 2 / (2 * (n : ℝ) - 1) ≤ 1 := by
    rw [div_le_one hden]; linarith
  constructor
  · exact mul_nonneg (by linarith) Real.pi_pos.le
  · nlinarith [Real.pi_pos]

/--
The lower-bound half of `erdos_504` in existential form (Theorem 1 of [ErSz60]):
any `2^n` points of the plane (`n ≥ 3`) contain three points determining an angle
strictly greater than `π * (1 - 1 / n)`.
-/
theorem erdos_504.variants.erdos_szekeres_1960 {n : ℕ} (hn : 3 ≤ n)
    (S : Finset ℂ) (hcard : S.card = 2 ^ n) :
    ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, p ≠ q ∧ r ≠ q ∧
      (1 - 1 / (n : ℝ)) * π < EuclideanGeometry.angle p q r :=
  erdos_szekeres_strict hn S hcard

/--
**Szekeres (1941), lower bound.** More than `2^n` points of the plane (`n ≥ 1`)
contain three points determining an angle strictly greater than `π * (1 - 1 / n)`.
-/
theorem erdos_504.variants.szekeres_lower {n : ℕ} (hn : 0 < n) (S : Finset ℂ)
    (hcard : 2 ^ n < S.card) :
    ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, p ≠ q ∧ r ≠ q ∧
      (1 - 1 / (n : ℝ)) * π < EuclideanGeometry.angle p q r :=
  szekeres_lower_strict hn S hcard

/--
**Szekeres (1941), upper-bound construction.** For every `t ≥ 1` and `ε > 0`,
there is a set of `2^t` points of the plane all of whose angles are less than
`(1 - 1 / t) * π + ε`.
-/
theorem erdos_504.variants.szekeres_upper {t : ℕ} (ht : 0 < t) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ S : Finset ℂ, S.card = 2 ^ t ∧
      ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → r ≠ q →
        EuclideanGeometry.angle p q r < (1 - 1 / (t : ℝ)) * π + ε :=
  _root_.Erdos504.szekeres_upper ht hε

/--
**Erdős–Szekeres (1960).** For `n ≥ 3`, `minimaxAngle (2 ^ n) = (1 - 1 / n) * π`.
-/
theorem erdos_504 {n : ℕ} (hn : 3 ≤ n) :
    minimaxAngle (2 ^ n) = (1 - 1 / (n : ℝ)) * π := by
  obtain ⟨hv0, hvπ⟩ := one_sub_inv_bounds hn
  have hv_pos : 0 < (1 - 1 / (n : ℝ)) * π := by
    have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlt : 1 / (n : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    exact mul_pos (by linarith) Real.pi_pos
  apply minimaxAngle_eq_of_bounds hv0 hvπ
  · intro S hcard
    obtain ⟨p, hp, q, hq, r, hr, hpq, hrq, hang⟩ := erdos_szekeres_strict hn S hcard
    refine ⟨p, hp, q, hq, r, hr, hpq, hrq, ne_of_angle_pos hpq (lt_trans hv_pos hang), hang.le⟩
  · intro ε hε
    obtain ⟨S, hcard, hS⟩ := szekeres_upper (by omega : 0 < n) hε
    exact ⟨S, le_of_eq hcard.symm, fun x hx z hz y hy hxz hyz _ => hS x hx z hz y hy hxz hyz⟩

/--
**Sendov (1995), Band 1 (all `n ≥ 3`):** whenever `2 ^ (n - 1) < N ≤ 2 ^ (n - 1) + 2 ^ (n - 3)`,
`minimaxAngle N = (1 - 2 / (2 * n - 1)) * π`.
-/
theorem sendov_band_one {n N : ℕ} (hn : 3 ≤ n)
    (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ (n - 1) + 2 ^ (n - 3)) :
    minimaxAngle N = (1 - 2 / (2 * (n : ℝ) - 1)) * π := by
  obtain ⟨hv0, hvπ⟩ := one_sub_two_div_bounds hn
  apply minimaxAngle_eq_of_bounds hv0 hvπ
  · intro S hcard
    exact Crossing.first_band_lower n (by omega) S (by omega)
  · intro ε hε
    obtain ⟨S, hcard, hS⟩ := sendov_lower_band_upper hn hε
    exact ⟨S, by omega, fun x hx z hz y hy hxz hyz _ => hS x hx z hz y hy hxz hyz⟩

/--
**Sendov (1995), Band 2 upper half (all `n ≥ 3`):** whenever `3 * 2 ^ (n - 2) < N ≤ 2 ^ n`,
`minimaxAngle N = (1 - 1 / n) * π`.
-/
theorem sendov_band_two_upper_half {n N : ℕ} (hn : 3 ≤ n)
    (h1 : 3 * 2 ^ (n - 2) < N) (h2 : N ≤ 2 ^ n) :
    minimaxAngle N = (1 - 1 / (n : ℝ)) * π := by
  obtain ⟨hv0, hvπ⟩ := one_sub_inv_bounds hn
  apply minimaxAngle_eq_of_bounds hv0 hvπ
  · intro S hcard
    by_contra h
    push Not at h
    obtain ⟨C⟩ := Crossing.second_band_to_tb n (by omega) S h
    have hle : S.card ≤ 3 * 2 ^ (n - 2) := C.card_le_three_mul_two_pow (by omega)
    omega
  · intro ε hε
    obtain ⟨S, hcard, hS⟩ := szekeres_upper (by omega : 0 < n) hε
    exact ⟨S, by omega, fun x hx z hz y hy hxz hyz _ => hS x hx z hz y hy hxz hyz⟩

/--
**Erdős–Szekeres (1960), endpoint.** For `n ≥ 3`,
`minimaxAngle (2 ^ n - 1) = (1 - 1 / n) * π`.
-/
theorem erdos_504.variants.endpoint {n : ℕ} (hn : 3 ≤ n) :
    minimaxAngle (2 ^ n - 1) = (1 - 1 / (n : ℝ)) * π := by
  have hpow : 2 ^ n = 4 * 2 ^ (n - 2) := by
    have hsplit : n = (n - 2) + 2 := by omega
    conv_lhs => rw [hsplit]
    rw [pow_add]; ring
  have h2 : 2 ≤ 2 ^ (n - 2) := by
    have : 1 ≤ n - 2 := by omega
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by norm_num) this
  apply sendov_band_two_upper_half hn
  · omega
  · omega

/--
Exact reduction of Sendov's complete Band 1 + Band 2 determination to the single
combinatorial bound `TBConfig K (2 * n - 1) → K ≤ 2 ^ (n - 1) + 2 ^ (n - 3)`.
-/
theorem sendov_of_tb_bound {n N : ℕ} (hn : 3 ≤ n)
    (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n)
    (hTB : ∀ {K : ℕ}, Crossing.TBConfig K (2 * n - 1) →
      K ≤ 2 ^ (n - 1) + 2 ^ (n - 3)) :
    minimaxAngle N =
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π := by
  split_ifs with hgt
  · obtain ⟨hv0, hvπ⟩ := one_sub_inv_bounds hn
    apply minimaxAngle_eq_of_bounds hv0 hvπ
    · intro S hcard
      by_contra h
      push Not at h
      obtain ⟨C⟩ := Crossing.second_band_to_tb n (by omega) S h
      have hle := hTB C
      omega
    · intro ε hε
      obtain ⟨S, hcard, hS⟩ := szekeres_upper (by omega : 0 < n) hε
      exact ⟨S, by omega, fun x hx z hz y hy hxz hyz _ => hS x hx z hz y hy hxz hyz⟩
  · exact sendov_band_one hn h1 (by omega)

/-- **Sendov (1995), complete for `n = 3`** (`4 < N ≤ 8`). -/
theorem sendov_n3 {N : ℕ} (h1 : 2 ^ (3 - 1) < N) (h2 : N ≤ 2 ^ 3) :
    minimaxAngle N =
      if 2 ^ (3 - 1) + 2 ^ (3 - 3) < N then (1 - 1 / (3 : ℝ)) * π
      else (1 - 2 / (2 * (3 : ℝ) - 1)) * π := by
  refine sendov_of_tb_bound (n := 3) (by omega) h1 h2 ?_
  intro K C
  have h5 := Crossing.tbConfig_card_le_five C
  omega

/-- **Sendov (1995), complete for `n = 4`** (`8 < N ≤ 16`). -/
theorem sendov_n4 {N : ℕ} (h1 : 2 ^ (4 - 1) < N) (h2 : N ≤ 2 ^ 4) :
    minimaxAngle N =
      if 2 ^ (4 - 1) + 2 ^ (4 - 3) < N then (1 - 1 / (4 : ℝ)) * π
      else (1 - 2 / (2 * (4 : ℝ) - 1)) * π := by
  refine sendov_of_tb_bound (n := 4) (by omega) h1 h2 ?_
  intro K C
  have h10 := Crossing.tbConfig_card_le_ten C
  omega

end Erdos504
