import Erdos504.PlanarTheoremX

/-!
# Track 3 scoping wrapper (`v5.3` Rank 2)

Write `u = π / n`, `U = 2 ^ (n - 3)`, and `(P)` for `∃ φ, GenericDir n S φ ∧ N2U n S φ ⊆ RR S n φ`.

* `P_ge7_of_P_eq_ge7`, `sendov_all_n_of_P_eq_ge7`: `(P)` at exactly `5U + 1` points suffices.
* `HullEdgeEpsCell`, `LongestHullEdgeEpsCell`, `FullCut`, `CutChart`, `Wings`: the `+ε` cell of
  a counterclockwise hull edge and the exhaustive disjoint full-butterfly cut `S = L ⊔ R`.
* `T3Cut`, `T3Small`, `T3Big3U` and `sendov_all_n_of_T3` (pure-kernel conditional bridge, any cell selector).
* `A19Chart`, `A19High`, `A19Chart.in_anchor`, `A19Chart.out_anchor` (proved),
  `sendov_all_n_of_A19`: conditional bridge against `theorem_X_plus`.
-/

open scoped Real

namespace Erdos504

namespace PlanarWindow

open Crossing

/-! ### 1. Exact-`5U + 1` extraction -/

/-- `(P)` at exactly `5U + 1` points gives the hypothesis of `sendov_all_n_of_P_ge7`. -/
theorem P_ge7_of_P_eq_ge7
    (hP : ∀ n : ℕ, n ≥ 7 → ∀ S : Finset ℂ, StrictAngleBound (Real.pi / n) S →
      S.card = 5 * 2 ^ (n - 3) + 1 → ∃ φ : ℝ, GenericDir n S φ ∧ N2U n S φ ⊆ RR S n φ) :
    ∀ n : ℕ, n ≥ 7 → ∀ S : Finset ℂ, StrictAngleBound (Real.pi / n) S →
      5 * 2 ^ (n - 3) < S.card → ∃ φ : ℝ, GenericDir n S φ ∧ N2U n S φ ⊆ RR S n φ := by
  intro n hn S hB hc
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (show 5 * 2 ^ (n - 3) + 1 ≤ S.card by omega)
  have hTB := strictAngleBound_mono hB hTS
  obtain ⟨φ, hG, hsub⟩ := hP n hn T hTB hT
  exact absurd (card_le_five_mul_of_N2U_subset_RR (by omega) hTB hG hsub) (by omega)

theorem sendov_all_n_of_P_eq_ge7
    (hP : ∀ n : ℕ, n ≥ 7 → ∀ S : Finset ℂ, StrictAngleBound (Real.pi / n) S →
      S.card = 5 * 2 ^ (n - 3) + 1 → ∃ φ : ℝ, GenericDir n S φ ∧ N2U n S φ ⊆ RR S n φ)
    {n N : ℕ} (hn : 3 ≤ n) (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n) :
    minimaxAngle N =
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π :=
  sendov_all_n_of_P_ge7 (P_ge7_of_P_eq_ge7 hP) hn h1 h2

/-! ### 2. Hull-edge cut charts -/

/-- `p → q` is a counterclockwise hull edge: every other site lies strictly to its left. -/
def IsCCWHullEdge (S : Finset ℂ) (p q : ℂ) : Prop :=
  p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ ∀ z ∈ S, z ≠ p → z ≠ q → 0 < coneL (Complex.arg (q - p)) (z - p)

/-- `φ` lies in the generic cell just after the bearing `θ`: every direction of `(θ, φ]` is
generic. -/
def EpsAfter (n : ℕ) (S : Finset ℂ) (θ φ : ℝ) : Prop :=
  θ < φ ∧ ∀ ψ : ℝ, θ < ψ → ψ ≤ φ → GenericDir n S ψ

/-- The `+ε` cell of some counterclockwise hull edge. -/
def HullEdgeEpsCell (n : ℕ) (S : Finset ℂ) (φ : ℝ) : Prop :=
  ∃ p q : ℂ, IsCCWHullEdge S p q ∧ EpsAfter n S (Complex.arg (q - p)) φ

/-- The `+ε` cell of a longest counterclockwise hull edge (`LONGEST +ε`). -/
def LongestHullEdgeEpsCell (n : ℕ) (S : Finset ℂ) (φ : ℝ) : Prop :=
  ∃ p q : ℂ, IsCCWHullEdge S p q ∧
    (∀ p' q' : ℂ, IsCCWHullEdge S p' q' → ‖q' - p'‖ ≤ ‖q - p‖) ∧
    EpsAfter n S (Complex.arg (q - p)) φ

/-- Full butterfly cut: `L` holds the `k` lowest sites in `coneL (φ - u)`, `R` the `|S| - k`
lowest in `coneL (φ + u)`, both are nonempty, and they partition `S`. Without nonemptiness,
`k = 0` would give every generic direction the trivial cut `∅ ⊔ S`. -/
def FullCut (n : ℕ) (S : Finset ℂ) (φ : ℝ) (L R : Finset ℂ) : Prop :=
  ∃ k : ℕ,
    L = @Finset.filter ℂ (fun p => lowCount (φ - π / n) S p < k) (Classical.decPred _) S ∧
    R = @Finset.filter ℂ (fun p => lowCount (φ + π / n) S p < S.card - k)
      (Classical.decPred _) S ∧
    L.Nonempty ∧ R.Nonempty ∧ Disjoint L R ∧ L ∪ R = S

/-- A cut chart: generic direction, in a selected cell, with a full cut. -/
structure CutChart (Cell : ℕ → Finset ℂ → ℝ → Prop) (n : ℕ) (S : Finset ℂ) (φ : ℝ)
    (L R : Finset ℂ) : Prop where
  generic : GenericDir n S φ
  cell : Cell n S φ
  cut : FullCut n S φ L R

/-- `(small, big)` names the two wings `(L, R)` in either order. -/
def Wings (L R small big : Finset ℂ) : Prop :=
  (small = L ∧ big = R) ∨ (small = R ∧ big = L)

/-- Exhaustive disjoint wing accounting: `small ⊔ big = S`, so `|small| + |big| = |S|`. -/
theorem Wings.accounting {Cell : ℕ → Finset ℂ → ℝ → Prop} {n : ℕ} {S : Finset ℂ} {φ : ℝ}
    {L R small big : Finset ℂ} (hW : Wings L R small big) (hC : CutChart Cell n S φ L R) :
    Disjoint small big ∧ small ∪ big = S ∧ small.card + big.card = S.card := by
  obtain ⟨-, -, -, -, -, hd, hu⟩ := hC.cut
  have h : Disjoint small big ∧ small ∪ big = S := by
    rcases hW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hd, hu⟩
    · exact ⟨hd.symm, by rw [Finset.union_comm]; exact hu⟩
  exact ⟨h.1, h.2, by rw [← Finset.card_union_of_disjoint h.1, h.2]⟩

/-- **T3-Cut.** Above `5U`, some selected cell carries a full cut. -/
def T3Cut (Cell : ℕ → Finset ℂ → ℝ → Prop) : Prop :=
  ∀ n : ℕ, 7 ≤ n → ∀ S : Finset ℂ, StrictAngleBound (π / n) S → 5 * 2 ^ (n - 3) < S.card →
    ∃ (φ : ℝ) (L R : Finset ℂ), CutChart Cell n S φ L R

/-- **T3-Small** (Opus-37 `K1–K4`). Above `4U`, on every cut chart one wing has at most `2U`
sites and the other wing contains `N2U`. -/
def T3Small (Cell : ℕ → Finset ℂ → ℝ → Prop) : Prop :=
  ∀ n : ℕ, 7 ≤ n → ∀ S : Finset ℂ, StrictAngleBound (π / n) S → 4 * 2 ^ (n - 3) < S.card →
    ∀ (φ : ℝ) (L R : Finset ℂ), CutChart Cell n S φ L R →
      ∃ small big : Finset ℂ, Wings L R small big ∧ small.card ≤ 2 * 2 ^ (n - 3) ∧
        N2U n S φ ⊆ big

/-- **T3-Big3U.** At every size, on every cut chart, if `(P)` fails there then the wing holding
`N2U` has at most `3U` sites. -/
def T3Big3U (Cell : ℕ → Finset ℂ → ℝ → Prop) : Prop :=
  ∀ n : ℕ, 7 ≤ n → ∀ S : Finset ℂ, StrictAngleBound (π / n) S →
    ∀ (φ : ℝ) (L R : Finset ℂ), CutChart Cell n S φ L R →
      ∀ small big : Finset ℂ, Wings L R small big → N2U n S φ ⊆ big →
        ¬ N2U n S φ ⊆ RR S n φ → big.card ≤ 3 * 2 ^ (n - 3)

/-- `T3-Cut + T3-Small + T3-Big3U` give `(P)` above `5U`, on the chart of `T3-Cut`. -/
theorem P_of_T3 {Cell : ℕ → Finset ℂ → ℝ → Prop} (hCut : T3Cut Cell) (hSmall : T3Small Cell)
    (hBig : T3Big3U Cell) :
    ∀ n : ℕ, n ≥ 7 → ∀ S : Finset ℂ, StrictAngleBound (Real.pi / n) S →
      5 * 2 ^ (n - 3) < S.card → ∃ φ : ℝ, GenericDir n S φ ∧ N2U n S φ ⊆ RR S n φ := by
  intro n hn S hB hc
  obtain ⟨φ, L, R, hC⟩ := hCut n hn S hB hc
  obtain ⟨small, big, hW, hs, hN⟩ := hSmall n hn S hB (by omega) φ L R hC
  obtain ⟨-, -, hcard⟩ := hW.accounting hC
  refine ⟨φ, hC.generic, ?_⟩
  by_contra hP
  have hb := hBig n hn S hB φ L R hC small big hW hN hP
  omega

theorem sendov_all_n_of_T3 {Cell : ℕ → Finset ℂ → ℝ → Prop} (hCut : T3Cut Cell)
    (hSmall : T3Small Cell) (hBig : T3Big3U Cell)
    {n N : ℕ} (hn : 3 ≤ n) (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n) :
    minimaxAngle N =
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π :=
  sendov_all_n_of_P_ge7 (P_of_T3 hCut hSmall hBig) hn h1 h2

/-! ### 3. Astra-19 pointwise `mem_MStar` hook -/

/-- Astra-19 chart at `φ`: `a` maximizes `coneL (φ + u)` and `b` maximizes `coneL (φ - u)` on
`S`, and both opposite support ranks are below `2U`. On `I_v` these are the fixed hull
neighbours of the upper support vertex `v` (Astra-19 §3). -/
structure A19Chart (n : ℕ) (S : Finset ℂ) (φ : ℝ) (a b : ℂ) : Prop where
  generic : GenericDir n S φ
  mem_a : a ∈ S
  mem_b : b ∈ S
  a_max : ∀ z ∈ S, coneL (φ + π / n) z ≤ coneL (φ + π / n) a
  b_max : ∀ z ∈ S, coneL (φ - π / n) z ≤ coneL (φ - π / n) b
  rank_a : lowCount (φ - π / n) S a < 2 * 2 ^ (n - 3)
  rank_b : lowCount (φ + π / n) S b < 2 * 2 ^ (n - 3)

/-- `H`: the sites of `N2U` strictly higher than `a` in `coneL φ`. -/
noncomputable def A19High (n : ℕ) (S : Finset ℂ) (φ : ℝ) (a : ℂ) : Finset ℂ :=
  @Finset.filter ℂ (fun x => coneL φ a < coneL φ x) (Classical.decPred _) (N2U n S φ)

lemma A19High_subset {n : ℕ} {S : Finset ℂ} {φ : ℝ} {a : ℂ} : A19High n S φ a ⊆ N2U n S φ :=
  Finset.filter_subset _ _

private lemma lowCount_le_of_lt {c : ℝ} {S : Finset ℂ} {x y : ℂ} (h : coneL c x < coneL c y) :
    lowCount c S x ≤ lowCount c S y := by
  unfold lowCount
  apply Finset.card_le_card
  intro r hr
  simp only [Finset.mem_filter] at hr ⊢
  exact ⟨hr.1, hr.2.trans h⟩

/-- Third conjunct of `mem_MStar`: `a ∈ W` anchors every `x ∈ N2U` by the window chord `a → x`. -/
theorem A19Chart.in_anchor {n : ℕ} (hn : 3 ≤ n) {S : Finset ℂ} {φ : ℝ} {a b : ℂ}
    (hA : A19Chart n S φ a b) {x : ℂ} (hx : x ∈ N2U n S φ) :
    ∃ a' ∈ W n S φ, a' ≠ x ∧ InWindow n φ (x - a') := by
  obtain ⟨hxS, hxM, hxP⟩ := mem_N2U.mp hx
  have haM : a ∈ PMinus n S φ := mem_PMinus.mpr ⟨hA.mem_a, hA.rank_a⟩
  have hax : a ≠ x := fun h => hxM (h ▸ haM)
  have hlt : coneL (φ + π / n) x < coneL (φ + π / n) a := by
    have hne := (hA.generic a hA.mem_a x hxS hax).2.2
    exact lt_of_le_of_ne (hA.a_max x hxS) fun h => hne (by rw [coneL_sub, h, sub_self])
  have haP : a ∉ PPlus n S φ := fun h =>
    hxP (mem_PPlus.mpr ⟨hxS, (lowCount_le_of_lt hlt).trans_lt (mem_PPlus.mp h).2⟩)
  have hw := (inWindow_iff_cone hn).mpr
    ⟨lemma_H_minus haM hxS hxM, by rw [coneL_sub]; linarith⟩
  exact ⟨a, mem_W.mpr ⟨haM, haP⟩, hax, hw.2⟩

/-- Fourth conjunct of `mem_MStar`: `b ∈ E` anchors every `x ∈ N2U` by the window chord
`x → b`. -/
theorem A19Chart.out_anchor {n : ℕ} (hn : 3 ≤ n) {S : Finset ℂ} {φ : ℝ} {a b : ℂ}
    (hA : A19Chart n S φ a b) {x : ℂ} (hx : x ∈ N2U n S φ) :
    ∃ b' ∈ E n S φ, b' ≠ x ∧ InWindow n φ (b' - x) := by
  obtain ⟨hxS, hxM, hxP⟩ := mem_N2U.mp hx
  have hbP : b ∈ PPlus n S φ := mem_PPlus.mpr ⟨hA.mem_b, hA.rank_b⟩
  have hbx : b ≠ x := fun h => hxP (h ▸ hbP)
  have hlt : coneL (φ - π / n) x < coneL (φ - π / n) b := by
    have hne := (hA.generic x hxS b hA.mem_b hbx.symm).2.1
    exact lt_of_le_of_ne (hA.b_max x hxS) fun h => hne (by rw [coneL_sub, h, sub_self])
  have hbM : b ∉ PMinus n S φ := fun h =>
    hxM (mem_PMinus.mpr ⟨hxS, (lowCount_le_of_lt hlt).trans_lt (mem_PMinus.mp h).2⟩)
  have hw := (inWindow_iff_cone hn).mpr
    ⟨by rw [coneL_sub]; linarith, lemma_H_plus hbP hxS hxP⟩
  exact ⟨b, mem_E.mpr ⟨hbP, hbM⟩, hbx, hw.2⟩

/-- **A19-Select.** At exactly `5U + 1` points some chart has `|H| ≥ U + 1`. -/
def A19SelectProp : Prop :=
  ∀ n : ℕ, 7 ≤ n → ∀ S : Finset ℂ, StrictAngleBound (π / n) S →
    S.card = 5 * 2 ^ (n - 3) + 1 →
      ∃ (φ : ℝ) (a b : ℂ), A19Chart n S φ a b ∧ 2 ^ (n - 3) + 1 ≤ (A19High n S φ a).card

/-- **A19-Peak** (second conjunct of `mem_MStar`, on `H` only). Above `4U`, on every chart
every site of `H` is a peak. -/
def A19PeakProp : Prop :=
  ∀ n : ℕ, 7 ≤ n → ∀ S : Finset ℂ, StrictAngleBound (π / n) S → 4 * 2 ^ (n - 3) < S.card →
    ∀ (φ : ℝ) (a b : ℂ), A19Chart n S φ a b → A19High n S φ a ⊆ RR S n φ

/-- `H ⊆ MStar` pointwise through all four conjuncts of `mem_MStar`; then `U + 1 ≤ |H| ≤ |MStar|
≤ U` contradicts `theorem_X_plus`. -/
theorem false_of_A19 {n : ℕ} (hn : 7 ≤ n) {S : Finset ℂ} (hB : StrictAngleBound (π / n) S)
    {φ : ℝ} {a b : ℂ} (hA : A19Chart n S φ a b) (hpeak : A19High n S φ a ⊆ RR S n φ)
    (hH : 2 ^ (n - 3) + 1 ≤ (A19High n S φ a).card) : False := by
  have hsub : A19High n S φ a ⊆ MStar n S φ := fun x hx =>
    mem_MStar.mpr ⟨A19High_subset hx, hpeak hx, hA.in_anchor (by omega) (A19High_subset hx),
      hA.out_anchor (by omega) (A19High_subset hx)⟩
  have h1 := Finset.card_le_card hsub
  have h2 := (theorem_X_plus (by omega) hB hA.generic).1
  omega

theorem sendov_all_n_of_A19 (hSel : A19SelectProp) (hPeak : A19PeakProp)
    {n N : ℕ} (hn : 3 ≤ n) (h1 : 2 ^ (n - 1) < N) (h2 : N ≤ 2 ^ n) :
    minimaxAngle N =
      if 2 ^ (n - 1) + 2 ^ (n - 3) < N then (1 - 1 / (n : ℝ)) * π
      else (1 - 2 / (2 * (n : ℝ) - 1)) * π :=
  sendov_all_n_of_P_eq_ge7 (fun m hm S hB hc => by
    obtain ⟨φ, a, b, hA, hH⟩ := hSel m hm S hB hc
    exact (false_of_A19 hm hB hA (hPeak m hm S hB (by omega) φ a b hA) hH).elim) hn h1 h2

end PlanarWindow

end Erdos504
