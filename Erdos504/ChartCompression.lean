import Erdos504.Main
import Erdos504.RotationAndCompression
import Erdos504.SendovN5

/-!
# Exact `C2` Polarity-Relabeling Equivalence and Conditional All-`n` Reduction (`H → Sendov`)

For any odd `M = 2n - 1 ≥ 5` (so `U = M - 3 = 2(n - 2)` is even) and any `C : TBConfig N M`,
this module formalizes:

1. **`CompressionPotentials C`**: even-valued forward/reverse longest-path potentials
   `L, R : Fin N → Fin N → ℕ` obeying the triangle DAG constraints, `L + R ≤ M - 3`,
   and no same-side `R = M - 3` / `L = M - 3` wrap conflict.
2. **`C2` Equivalence (`tbConfig_of_potentials` and `potentials_of_orderPreserving`)**:
   `C` admits an order-preserving compression `y : TBConfig N (M - 2)` if and only if
   `CompressionPotentials C` is nonempty.
3. **Induced Subconfiguration (`TBConfig.restrict`)** and complementary window
   `aWindow C s = {v | bWord C v s = bWord C v (s + 2)}`.
4. **Master Conditional Reduction (`tbConfig_card_le_of_rotatedHalving` and
   `sendov_all_n_of_rotatedHalving`)**: combining `C1` (`tbConfig_bWindow_compress`),
   `C2` (`tbConfig_of_potentials`), and the pure-kernel `n = 5` base (`tbConfig_card_le_twenty`),
   proving rotated all-chart `A_s`-halving (`H`) for all `n ≥ 6` yields
   `∀ {K}, TBConfig K (2n - 1) → K ≤ 2^(n-1) + 2^(n-3)` and Sendov's complete
   Band 1 + Band 2 theorem for all `n ≥ 3`.
-/

namespace Erdos504.Crossing

/-! ### Part 1: `C2` Exact Potential Equivalence -/

/-- Even-valued longest-path potentials witnessing `C2` chart compression of `C : TBConfig N M`
into `TBConfig N (M - 2)` (for odd `M ≥ 5`, where `U = M - 3` is even). -/
structure CompressionPotentials {N M : ℕ} (C : TBConfig N M) where
  L : Fin N → Fin N → ℕ
  R : Fin N → Fin N → ℕ
  even_L : ∀ i j, i < j → 2 ∣ L i j
  even_R : ∀ i j, i < j → 2 ∣ R i j
  sum_le : ∀ i j, i < j → L i j + R i j ≤ M - 3
  dag_L_lt : ∀ i j k, i < j → j < k → (C.a i j).val < (C.a j k).val →
    L i j ≤ L i k ∧ L i k ≤ L j k ∧ L i j + 2 ≤ L j k
  dag_L_gt : ∀ i j k, i < j → j < k → (C.a j k).val < (C.a i j).val →
    L j k ≤ L i k ∧ L i k ≤ L i j ∧ L j k + 2 ≤ L i j
  dag_R_lt : ∀ i j k, i < j → j < k → (C.a i j).val < (C.a j k).val →
    R j k ≤ R i k ∧ R i k ≤ R i j ∧ R j k + 2 ≤ R i j
  dag_R_gt : ∀ i j k, i < j → j < k → (C.a j k).val < (C.a i j).val →
    R i j ≤ R i k ∧ R i k ≤ R j k ∧ R i j + 2 ≤ R j k
  no_war : ∀ j k₁ k₂, j < k₁ → j < k₂ → ¬ (R j k₁ = M - 3 ∧ L j k₂ = M - 3)
  no_wal : ∀ i₁ i₂ j, i₁ < j → i₂ < j → ¬ (R i₁ j = M - 3 ∧ L i₂ j = M - 3)

private lemma yval_le_U {l r U : ℕ} (hsum : l + r ≤ U) :
    l + (if l + r < U then 1 else 0) ≤ U := by
  split_ifs <;> omega

private lemma yval_step2 {lp rp lq rq U : ℕ}
    (hsumq : lq + rq ≤ U)
    (hl : lp + 2 ≤ lq) (hr : rq + 2 ≤ rp) :
    (lp + if lp + rp < U then 1 else 0) + 2 ≤ lq + if lq + rq < U then 1 else 0 := by
  split_ifs <;> omega

private lemma yval_mono {lp rp lb rb lq rq U : ℕ}
    (hl1 : lp ≤ lb) (hl2 : lb ≤ lq) (hr1 : rq ≤ rb) (hr2 : rb ≤ rp) :
    (lp + if lp + rp < U then 1 else 0) ≤ (lb + if lb + rb < U then 1 else 0) ∧
    (lb + if lb + rb < U then 1 else 0) ≤ (lq + if lq + rq < U then 1 else 0) := by
  split_ifs <;> omega

/-- **`C2` (`⇐`, Soundness):** for odd `M ≥ 5`, any `CompressionPotentials C` produces an
order-preserving `TBConfig N (M - 2)` via `y(e) = L(e) + [L(e) + R(e) < M - 3]`. -/
def tbConfig_of_potentials {N M : ℕ} (hM : 5 ≤ M) (hodd : Odd M)
    (C : TBConfig N M) (P : CompressionPotentials C) : TBConfig N (M - 2) where
  a i j :=
    if hij : i < j then
      ⟨P.L i j + if P.L i j + P.R i j < M - 3 then 1 else 0, by
        have hle := yval_le_U (P.sum_le i j hij)
        omega⟩
    else ⟨0, by omega⟩
  tb := by
    intro i j k hij hjk
    have hik : i < k := lt_trans hij hjk
    have hnz := C.nz i j k hij hjk
    simp only [hij, hjk, hik, ↓reduceDIte]
    rcases hnz with hlt | hgt
    · have hl := P.dag_L_lt i j k hij hjk (by omega)
      have hr := P.dag_R_lt i j k hij hjk (by omega)
      have hm := yval_mono (U := M - 3) hl.1 hl.2.1 hr.1 hr.2.1
      omega
    · have hl := P.dag_L_gt i j k hij hjk (by omega)
      have hr := P.dag_R_gt i j k hij hjk (by omega)
      have hm := yval_mono (U := M - 3) hl.1 hl.2.1 hr.1 hr.2.1
      omega
  nz := by
    intro i j k hij hjk
    have hnz := C.nz i j k hij hjk
    simp only [hij, hjk, ↓reduceDIte]
    rcases hnz with hlt | hgt
    · have hl := P.dag_L_lt i j k hij hjk (by omega)
      have hr := P.dag_R_lt i j k hij hjk (by omega)
      left
      exact yval_step2 (P.sum_le j k hjk) hl.2.2 hr.2.2
    · have hl := P.dag_L_gt i j k hij hjk (by omega)
      have hr := P.dag_R_gt i j k hij hjk (by omega)
      right
      exact yval_step2 (P.sum_le i j hij) hl.2.2 hr.2.2
  war := by
    intro j k₁ k₂ h1 h2
    rintro ⟨h0, htop⟩
    simp only [h1, h2, ↓reduceDIte] at h0 htop
    have hs1 := P.sum_le j k₁ h1
    have hs2 := P.sum_le j k₂ h2
    obtain ⟨m, hm⟩ := hodd
    obtain ⟨a, ha⟩ := P.even_L j k₂ h2
    have hR : P.R j k₁ = M - 3 := by split_ifs at h0; all_goals omega
    have hL : P.L j k₂ = M - 3 := by split_ifs at htop; all_goals omega
    exact P.no_war j k₁ k₂ h1 h2 ⟨hR, hL⟩
  wal := by
    intro i₁ i₂ j h1 h2
    rintro ⟨h0, htop⟩
    simp only [h1, h2, ↓reduceDIte] at h0 htop
    have hs1 := P.sum_le i₁ j h1
    have hs2 := P.sum_le i₂ j h2
    obtain ⟨m, hm⟩ := hodd
    obtain ⟨a, ha⟩ := P.even_L i₂ j h2
    have hR : P.R i₁ j = M - 3 := by split_ifs at h0; all_goals omega
    have hL : P.L i₂ j = M - 3 := by split_ifs at htop; all_goals omega
    exact P.no_wal i₁ i₂ j h1 h2 ⟨hR, hL⟩

/-- Order-preservation property of `tbConfig_of_potentials`:
every adjacent triple `(i, j, k)` preserves the strict comparison direction `a(i,j) < a(j,k)`. -/
theorem tbConfig_of_potentials_orderPreserving {N M : ℕ} (hM : 5 ≤ M) (hodd : Odd M)
    (C : TBConfig N M) (P : CompressionPotentials C)
    {i j k : Fin N} (hij : i < j) (hjk : j < k) :
    ((tbConfig_of_potentials hM hodd C P).a i j).val <
      ((tbConfig_of_potentials hM hodd C P).a j k).val ↔
    (C.a i j).val < (C.a j k).val := by
  have hnz := C.nz i j k hij hjk
  simp only [tbConfig_of_potentials, hij, hjk, ↓reduceDIte]
  rcases hnz with hlt | hgt
  · have hl := P.dag_L_lt i j k hij hjk (by omega)
    have hr := P.dag_R_lt i j k hij hjk (by omega)
    have hs := yval_step2 (P.sum_le j k hjk) hl.2.2 hr.2.2
    constructor <;> (intro _; omega)
  · have hl := P.dag_L_gt i j k hij hjk (by omega)
    have hr := P.dag_R_gt i j k hij hjk (by omega)
    have hs := yval_step2 (P.sum_le i j hij) hl.2.2 hr.2.2
    constructor <;> (intro _; omega)

/-- **`C2` (`⇒`, Completeness):** for odd `M ≥ 5`, any order-preserving compression
`Y : TBConfig N (M - 2)` induces `CompressionPotentials C` via rounding `y` and `U - y`
down to even integers. -/
def potentials_of_orderPreserving {N M : ℕ} (hM : 5 ≤ M) (hodd : Odd M)
    (C : TBConfig N M) (Y : TBConfig N (M - 2))
    (hord : ∀ i j k, i < j → j < k →
      ((Y.a i j).val < (Y.a j k).val ↔ (C.a i j).val < (C.a j k).val)) :
    CompressionPotentials C where
  L i j := 2 * ((Y.a i j).val / 2)
  R i j := 2 * (((M - 3) - (Y.a i j).val) / 2)
  even_L _ _ _ := dvd_mul_right 2 _
  even_R _ _ _ := dvd_mul_right 2 _
  sum_le i j _ := by
    have hlt := (Y.a i j).isLt
    omega
  dag_L_lt i j k hij hjk hlt := by
    have hylt : (Y.a i j).val < (Y.a j k).val := (hord i j k hij hjk).mpr hlt
    have htb := Y.tb i j k hij hjk
    have hnz := Y.nz i j k hij hjk
    omega
  dag_L_gt i j k hij hjk hgt := by
    have hnz := C.nz i j k hij hjk
    have hylt : ¬ (Y.a i j).val < (Y.a j k).val := by
      rw [hord i j k hij hjk]; omega
    have htb := Y.tb i j k hij hjk
    have hynz := Y.nz i j k hij hjk
    omega
  dag_R_lt i j k hij hjk hlt := by
    have hylt : (Y.a i j).val < (Y.a j k).val := (hord i j k hij hjk).mpr hlt
    have htb := Y.tb i j k hij hjk
    have hnz := Y.nz i j k hij hjk
    have h1 := (Y.a i j).isLt; have h2 := (Y.a j k).isLt; have h3 := (Y.a i k).isLt
    omega
  dag_R_gt i j k hij hjk hgt := by
    have hnz := C.nz i j k hij hjk
    have hylt : ¬ (Y.a i j).val < (Y.a j k).val := by
      rw [hord i j k hij hjk]; omega
    have htb := Y.tb i j k hij hjk
    have hynz := Y.nz i j k hij hjk
    have h1 := (Y.a i j).isLt; have h2 := (Y.a j k).isLt; have h3 := (Y.a i k).isLt
    omega
  no_war j k₁ k₂ h1 h2 := by
    rintro ⟨hR, hL⟩
    obtain ⟨m, hm⟩ := hodd
    have hlt1 := (Y.a j k₁).isLt
    have hlt2 := (Y.a j k₂).isLt
    exact Y.war j k₁ k₂ h1 h2 ⟨by omega, by omega⟩
  no_wal i₁ i₂ j h1 h2 := by
    rintro ⟨hR, hL⟩
    obtain ⟨m, hm⟩ := hodd
    have hlt1 := (Y.a i₁ j).isLt
    have hlt2 := (Y.a i₂ j).isLt
    exact Y.wal i₁ i₂ j h1 h2 ⟨by omega, by omega⟩

/-! ### Part 2: Induced Subconfiguration, `aWindow`, and Conditional All-`n` Bridge -/

/-- Induced `TBConfig S.card M` on any vertex subset `S : Finset (Fin N)`. -/
def TBConfig.restrict {N M : ℕ} (C : TBConfig N M) (S : Finset (Fin N)) :
    TBConfig S.card M where
  a i j := C.a (S.orderEmbOfFin rfl i) (S.orderEmbOfFin rfl j)
  tb _ _ _ hij hjk :=
    C.tb _ _ _ ((S.orderEmbOfFin rfl).strictMono hij) ((S.orderEmbOfFin rfl).strictMono hjk)
  nz _ _ _ hij hjk :=
    C.nz _ _ _ ((S.orderEmbOfFin rfl).strictMono hij) ((S.orderEmbOfFin rfl).strictMono hjk)
  war _ _ _ h1 h2 :=
    C.war _ _ _ ((S.orderEmbOfFin rfl).strictMono h1) ((S.orderEmbOfFin rfl).strictMono h2)
  wal _ _ _ h1 h2 :=
    C.wal _ _ _ ((S.orderEmbOfFin rfl).strictMono h1) ((S.orderEmbOfFin rfl).strictMono h2)

/-- Complementary flat window `A_s = {v : Fin N | bWord C v s = bWord C v (s + 2)}`. -/
noncomputable def aWindow {N M : ℕ} (C : TBConfig N M) (s : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun v : Fin N => bWord C v s = bWord C v (s + 2))

lemma card_eq_aWindow_add_bWindow {N M : ℕ} (C : TBConfig N M) (s : ℕ) :
    N = (aWindow C s).card + (bWindow C s).card := by
  classical
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin N)))
    (p := fun v : Fin N => bWord C v s = bWord C v (s + 2))
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h.symm

/-- **Primary Target (`H` — Rotated All-Chart `A_s`-Halving at level `n`):**
every `TBConfig N (2n - 1)` has some cut `s` and some chart rotation `c` in which the
induced configuration on `A_s` admits `CompressionPotentials`. -/
def RotatedHalvingAt (n : ℕ) : Prop :=
  ∀ (hn : 2 ≤ 2 * n - 1) {N : ℕ} (C : TBConfig N (2 * n - 1)),
    ∃ s c : ℕ,
      Nonempty (CompressionPotentials
        ((C.rotate hn c).restrict ((aWindow C s).image (C.rotateEquiv hn c))))

/-- **Inductive `TBConfig` Bound from `RotatedHalvingAt` (`n ≥ 6`):**
combining pure-kernel `n = 5` (`tbConfig_card_le_twenty`), `C1` (`tbConfig_bWindow_compress`),
and `C2` (`tbConfig_of_potentials`) proves `K ≤ 2^(n-1) + 2^(n-3)` for all `n ≥ 3`. -/
theorem tbConfig_card_le_of_rotatedHalving
    (hH : ∀ n, 6 ≤ n → RotatedHalvingAt n) :
    ∀ {n K : ℕ}, 3 ≤ n → TBConfig K (2 * n - 1) → K ≤ 2 ^ (n - 1) + 2 ^ (n - 3) := by
  intro n
  induction n with
  | zero => intro _ h; omega
  | succ m ih =>
    intro K h3 C
    by_cases hm : m + 1 = 3
    · obtain rfl : m = 2 := by omega
      have h5 : K ≤ 5 := by
        have h1 := flipLayer_one_card_le (n := 3) (by omega) C
        have hunion : (Finset.univ : Finset (Fin K)) ⊆ flipLayer C 1 := by
          intro v _
          obtain ⟨q, hq⟩ := flipCount_odd (by omega : 2 ≤ 5) C v
          have hsb := flipLayer_stride_bound (n := 3) (by omega) C (flipCount C v)
          have hv : v ∈ flipLayer C (flipCount C v) := by simp [flipLayer]
          have hpos : 1 ≤ (flipLayer C (flipCount C v)).card := Finset.card_pos.mpr ⟨v, hv⟩
          have hle5 : flipCount C v ≤ 5 := by
            unfold flipCount
            calc ((Finset.range 5).filter _).card ≤ (Finset.range 5).card := Finset.card_filter_le _ _
              _ = 5 := Finset.card_range 5
          have hne5 : flipCount C v ≠ 5 := by
            intro heq5
            have hall : ∀ t ∈ Finset.range 5, bWord C v t ≠ bWord C v (t + 1) := by
              have hsub : (Finset.range 5).filter (fun t => bWord C v t ≠ bWord C v (t + 1)) = Finset.range 5 :=
                Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [Finset.card_range]; exact heq5.ge)
              intro t ht; rw [← hsub, Finset.mem_filter] at ht; exact ht.2
            have hni := bWord_no_island (by omega : 2 ≤ 5) C v 1
            have hback : bWord C v (1 + 2 * 5 - 1) = bWord C v 0 := by
              rw [← bWord_mod (by omega : 2 ≤ 5) C v (1 + 2 * 5 - 1),
                  show (1 + 2 * 5 - 1) % (2 * 5) = 0 % (2 * 5) by omega, bWord_mod (by omega)]
            rw [hback] at hni
            rcases hni with h | h
            · exact hall 1 (by simp) h
            · exact hall 0 (by simp) h.symm
          have hle2 : flipCount C v ≤ 2 := by
            by_contra hgt2
            have hzero : Nat.choose (3 - 1) (flipCount C v) = 0 :=
              Nat.choose_eq_zero_of_lt (by omega)
            rw [hzero, mul_zero] at hsb
            have hmp : 0 < (2 * 3 - 1 - flipCount C v) * (flipLayer C (flipCount C v)).card :=
              Nat.mul_pos (by omega) (by omega)
            omega
          simp only [flipLayer, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        calc K = (Finset.univ : Finset (Fin K)).card := (Fintype.card_fin K).symm
          _ ≤ (flipLayer C 1).card := Finset.card_le_card hunion
          _ ≤ 5 := h1
      simpa using h5
    · by_cases hm4 : m + 1 = 4
      · obtain rfl : m = 3 := by omega
        have h10 : K ≤ 10 := tbConfig_card_le_ten C
        simpa using h10
      · by_cases hm5 : m + 1 = 5
        · obtain rfl : m = 4 := by omega
          have h20 : K ≤ 20 := tbConfig_card_le_twenty C
          simpa using h20
        · -- `m + 1 ≥ 6`: apply `H` + `C1` + `C2` + induction hypothesis at `m`!
          have hm6 : 6 ≤ m + 1 := by omega
          have hM7 : 7 ≤ 2 * (m + 1) - 1 := by omega
          have hM2 : 2 ≤ 2 * (m + 1) - 1 := by omega
          have hodd : Odd (2 * (m + 1) - 1) := ⟨m, by omega⟩
          have hMsub : 2 * (m + 1) - 1 - 2 = 2 * m - 1 := by omega
          obtain ⟨s, c, ⟨P⟩⟩ := hH (m + 1) hm6 hM2 C
          let Simg := (aWindow C s).image (C.rotateEquiv hM2 c)
          have hcardA : Simg.card = (aWindow C s).card :=
            Finset.card_image_of_injective _ (C.rotateEquiv hM2 c).injective
          have hYA_raw : TBConfig Simg.card (2 * (m + 1) - 1 - 2) :=
            tbConfig_of_potentials (by omega) hodd _ P
          have hYA : TBConfig Simg.card (2 * m - 1) := hMsub ▸ hYA_raw
          have hboundA : (aWindow C s).card ≤ 2 ^ (m - 1) + 2 ^ (m - 3) := by
            rw [← hcardA]
            exact ih (by omega) hYA
          have hboundB : (bWindow C s).card ≤ 2 ^ (m - 1) + 2 ^ (m - 3) := by
            refine bWindow_card_le_of_bound hM7 C s (fun {K'} C' => ?_)
            exact ih (by omega) (hMsub ▸ C')
          have htot := card_eq_aWindow_add_bWindow C s
          have hpow1 : 2 ^ (m + 1 - 1) = 2 * 2 ^ (m - 1) := by
            rw [show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ, mul_comm]
          have hpow3 : 2 ^ (m + 1 - 3) = 2 * 2 ^ (m - 3) := by
            rw [show m + 1 - 3 = (m - 3) + 1 by omega, pow_succ, mul_comm]
          omega

end Erdos504.Crossing

namespace Erdos504

open Real

/-- **Master Conditional All-`n` Sendov Theorem:**
proving `Crossing.RotatedHalvingAt n` for all `n ≥ 6` immediately closes Sendov's exact
Band 1 + Band 2 theorem for every `n ≥ 3` and every `N ∈ (2^(n-1), 2^n]`. -/
theorem sendov_all_n_of_rotatedHalving
    (hH : ∀ n, 6 ≤ n → Crossing.RotatedHalvingAt n)
    {n N : ℕ} (hn : 3 ≤ n) (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n) :
    minimaxAngle N =
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π :=
  sendov_of_tb_bound hn h1 h2 (fun C => Crossing.tbConfig_card_le_of_rotatedHalving hH hn C)

end Erdos504
