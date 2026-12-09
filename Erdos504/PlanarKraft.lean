import Erdos504.PlanarCore

/-!
# Multi-arc Kraft bound, the `(2, 2, 1)` cover bound and `u`-cone chain covers

Write `u = π / n` and `U = 2 ^ (n - 3)`.

* `closedArc_no_turn` (Lemma K0): in a valid set no site has an incoming and an outgoing chord
  whose bearings lie in one closed arc of width at most `u`.
* `kraft_multi_arc` (Lemma K'): if every chord of a valid set `F` lies in one of `m` closed
  projective arcs of width `u`, the sign cubes `kraftCube` of the sites are pairwise disjoint
  subsets of `Fin m → Bool`, so their sizes sum to at most `2 ^ m`.
* `card_le_two_pow_of_multi_arc_cover`: every sign cube is nonempty, so `|F| ≤ 2 ^ m`.
* `card_le_five_mul_of_ma221` (MA-221 bound): a cover `S ⊆ A ∪ B ∪ C` with `n - 2`, `n - 2` and
  `n - 3` arcs gives `|S| ≤ 5U`.
* `card_le_two_of_uConeChain`: a chain of the open `u`-cone relation has at most two points.
* `card_le_two_mul_of_u_cone_chain_cover`, `card_le_five_mul_of_u_cone_chain_cover` (W1): a cover
  by `k` such chains gives `|S| ≤ 2k`, so `k ≤ 5 * 2 ^ (n - 4)` gives `|S| ≤ 5U`.
-/

open scoped Real

namespace Erdos504

namespace PlanarWindow

open Crossing

/-- The bearing of `z` lies in the closed arc `[a, a + w]` modulo `2π`. -/
def InClosedArc (a w : ℝ) (z : ℂ) : Prop :=
  ∃ k : ℤ, a ≤ Complex.arg z + (k : ℝ) * (2 * π) ∧ Complex.arg z + (k : ℝ) * (2 * π) ≤ a + w

/-- The line of `z` lies in the closed projective arc `[a, a + w]` modulo `π`, that is
`arg z ∈ [a, a + w] ∪ [a + π, a + π + w]` modulo `2π`: `z` or `-z` has bearing in `[a, a + w]`. -/
def InProjArc (a w : ℝ) (z : ℂ) : Prop :=
  InClosedArc a w z ∨ InClosedArc a w (-z)

/-- Every chord of `F` lies in one of `m` closed projective arcs of width `π / n`. -/
def MultiArcCovered (n m : ℕ) (F : Finset ℂ) : Prop :=
  ∃ a : Fin m → ℝ, ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ∃ i, InProjArc (a i) (π / n) (y - x)

/-- **Lemma K0.** No site of a valid set has an incoming chord `p → x` and an outgoing chord
`x → q` with both bearings in one closed arc of width at most `π / n`. -/
lemma closedArc_no_turn {n : ℕ} (hn : 2 ≤ n) {S : Finset ℂ} (hB : StrictAngleBound (π / n) S)
    {a w : ℝ} (hw : w ≤ π / n) {p x q : ℂ} (hp : p ∈ S) (hx : x ∈ S) (hq : q ∈ S)
    (hpx : p ≠ x) (hxq : x ≠ q) (h1 : InClosedArc a w (x - p)) (h2 : InClosedArc a w (q - x)) :
    False := by
  obtain ⟨k1, h1l, h1u⟩ := h1
  obtain ⟨k2, h2l, h2u⟩ := h2
  exact not_short_turn hn hB hp hx hq hpx hxq (α := Complex.arg (x - p) + (k1 : ℝ) * (2 * π))
    (β := Complex.arg (q - x) + (k2 : ℝ) * (2 * π)) ⟨k1, by ring⟩ ⟨k2, by ring⟩
    (by rw [abs_le]; constructor <;> linarith)

open Classical in
/-- Sign cube of `x` against the arcs `[a i, a i + w]`: sign words that are `true` where `x`
emits a chord and `false` where `x` receives one. -/
noncomputable def kraftCube {m : ℕ} (w : ℝ) (a : Fin m → ℝ) (F : Finset ℂ) (x : ℂ) :
    Finset (Fin m → Bool) :=
  Finset.univ.filter fun s => ∀ i,
    ((∃ y ∈ F, y ≠ x ∧ InClosedArc (a i) w (y - x)) → s i = true) ∧
      ((∃ y ∈ F, y ≠ x ∧ InClosedArc (a i) w (x - y)) → s i = false)

/-- **Lemma K' (multi-arc Kraft, cube form).** If every chord of a valid set `F` lies in one of
the closed projective arcs `[a i, a i + π / n]`, the sign cubes of the sites are pairwise
disjoint, so their sizes sum to at most `2 ^ m`. -/
theorem kraft_multi_arc {n m : ℕ} {F : Finset ℂ} (a : Fin m → ℝ)
    (hcov : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ∃ i, InProjArc (a i) (π / n) (y - x)) :
    ∑ x ∈ F, (kraftCube (π / n) a F x).card ≤ 2 ^ m := by
  have hdisj : (F : Set ℂ).PairwiseDisjoint (kraftCube (π / n) a F) := by
    intro x hx y hy hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro s hsx hsy
    simp only [kraftCube, Finset.mem_filter, Finset.mem_univ, true_and] at hsx hsy
    obtain ⟨i, hi | hi⟩ := hcov x hx y hy hxy
    · have h1 := (hsx i).1 ⟨y, hy, Ne.symm hxy, hi⟩
      have h2 := (hsy i).2 ⟨x, hx, hxy, hi⟩
      rw [h1] at h2; exact Bool.noConfusion h2
    · rw [neg_sub] at hi
      have h1 := (hsy i).1 ⟨x, hx, hxy, hi⟩
      have h2 := (hsx i).2 ⟨y, hy, Ne.symm hxy, hi⟩
      rw [h1] at h2; exact Bool.noConfusion h2
  rw [← Finset.card_biUnion hdisj]
  calc _ ≤ (Finset.univ : Finset (Fin m → Bool)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = 2 ^ m := by simp

/-- Every site of a valid set has a nonempty sign cube (Lemma K0). -/
lemma kraftCube_nonempty {n m : ℕ} (hn : 2 ≤ n) {F : Finset ℂ} (hB : StrictAngleBound (π / n) F)
    (a : Fin m → ℝ) {x : ℂ} (hx : x ∈ F) : (kraftCube (π / n) a F x).Nonempty := by
  classical
  refine ⟨fun i => decide (∃ y ∈ F, y ≠ x ∧ InClosedArc (a i) (π / n) (y - x)), ?_⟩
  simp only [kraftCube, Finset.mem_filter, Finset.mem_univ, true_and]
  intro i
  refine ⟨fun h => by simpa using h, fun ⟨p, hp, hpx, hin⟩ => ?_⟩
  rw [decide_eq_false_iff_not]
  rintro ⟨q, hq, hqx, hout⟩
  exact closedArc_no_turn hn hB le_rfl hp hx hq hpx (Ne.symm hqx) hin hout

/-- **Multi-arc bound.** A valid set whose chords lie in `m` closed projective arcs of width
`π / n` has at most `2 ^ m` points. -/
theorem card_le_two_pow_of_multi_arc_cover {n m : ℕ} (hn : 2 ≤ n) {F : Finset ℂ}
    (hB : StrictAngleBound (π / n) F) (a : Fin m → ℝ)
    (hcov : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ∃ i, InProjArc (a i) (π / n) (y - x)) :
    F.card ≤ 2 ^ m :=
  calc F.card = ∑ _x ∈ F, 1 := by simp
    _ ≤ ∑ x ∈ F, (kraftCube (π / n) a F x).card := Finset.sum_le_sum fun _ hx =>
        Nat.succ_le_of_lt (Finset.card_pos.2 (kraftCube_nonempty hn hB a hx))
    _ ≤ 2 ^ m := kraft_multi_arc a hcov

theorem card_le_two_pow_of_multiArcCovered {n m : ℕ} (hn : 2 ≤ n) {F : Finset ℂ}
    (hB : StrictAngleBound (π / n) F) (h : MultiArcCovered n m F) : F.card ≤ 2 ^ m := by
  obtain ⟨a, ha⟩ := h
  exact card_le_two_pow_of_multi_arc_cover hn hB a ha

/-- **MA-221 bound.** A cover `S ⊆ A ∪ B ∪ C` by parts whose chords lie in `n - 2`, `n - 2` and
`n - 3` closed projective arcs of width `π / n` gives `|S| ≤ 5 * 2 ^ (n - 3)`. -/
theorem card_le_five_mul_of_ma221 {n : ℕ} (hn : 3 ≤ n) {S A B C : Finset ℂ}
    (hB : StrictAngleBound (π / n) S) (hAS : A ⊆ S) (hBS : B ⊆ S) (hCS : C ⊆ S)
    (hcov : S ⊆ A ∪ B ∪ C) (hA : MultiArcCovered n (n - 2) A)
    (hB' : MultiArcCovered n (n - 2) B) (hC : MultiArcCovered n (n - 3) C) :
    S.card ≤ 5 * 2 ^ (n - 3) := by
  have h1 := card_le_two_pow_of_multiArcCovered (by omega) (strictAngleBound_mono hB hAS) hA
  have h2 := card_le_two_pow_of_multiArcCovered (by omega) (strictAngleBound_mono hB hBS) hB'
  have h3 := card_le_two_pow_of_multiArcCovered (by omega) (strictAngleBound_mono hB hCS) hC
  have hc := (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  rw [show n - 2 = n - 3 + 1 by omega, pow_succ] at h1 h2
  omega

/-- Open `u`-cone relation at `θ`: `x ≠ y` and the bearing of `y - x` lies in `(θ, θ + π / n)`
modulo `2π`. -/
def UConeRel (n : ℕ) (θ : ℝ) (x y : ℂ) : Prop :=
  x ≠ y ∧ ∃ k : ℤ, θ < Complex.arg (y - x) + (k : ℝ) * (2 * π) ∧
    Complex.arg (y - x) + (k : ℝ) * (2 * π) < θ + π / n

/-- A valid set has no `u`-cone path `x → y → z`. -/
lemma uCone_no_path {n : ℕ} (hn : 2 ≤ n) {S : Finset ℂ} (hB : StrictAngleBound (π / n) S)
    {θ : ℝ} {x y z : ℂ} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (h1 : UConeRel n θ x y)
    (h2 : UConeRel n θ y z) : False := by
  obtain ⟨hxy, k1, h1l, h1u⟩ := h1
  obtain ⟨hyz, k2, h2l, h2u⟩ := h2
  exact not_short_turn hn hB hx hy hz hxy hyz (α := Complex.arg (y - x) + (k1 : ℝ) * (2 * π))
    (β := Complex.arg (z - y) + (k2 : ℝ) * (2 * π)) ⟨k1, by ring⟩ ⟨k2, by ring⟩
    (by rw [abs_le]; constructor <;> linarith)

/-- Any two distinct points of `P` are joined one way by the `u`-cone relation at `θ`. -/
def UConeChain (n : ℕ) (θ : ℝ) (P : Finset ℂ) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, x ≠ y → UConeRel n θ x y ∨ UConeRel n θ y x

/-- A `u`-cone chain in a valid set has at most two points: three points would contain a path. -/
lemma card_le_two_of_uConeChain {n : ℕ} (hn : 2 ≤ n) {S P : Finset ℂ}
    (hB : StrictAngleBound (π / n) S) (hPS : P ⊆ S) {θ : ℝ} (hP : UConeChain n θ P) :
    P.card ≤ 2 := by
  by_contra hc
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.1 (show 2 < P.card by omega)
  have hx' := hPS hx
  have hy' := hPS hy
  have hz' := hPS hz
  rcases hP x hx y hy hxy with h1 | h1 <;> rcases hP y hy z hz hyz with h2 | h2 <;>
    rcases hP x hx z hz hxz with h3 | h3 <;>
    first
    | exact uCone_no_path hn hB hx' hy' hz' h1 h2
    | exact uCone_no_path hn hB hx' hz' hy' h3 h2
    | exact uCone_no_path hn hB hz' hx' hy' h3 h1
    | exact uCone_no_path hn hB hy' hx' hz' h1 h3
    | exact uCone_no_path hn hB hy' hz' hx' h2 h3
    | exact uCone_no_path hn hB hz' hy' hx' h2 h1

/-- **`u`-cone chain cover.** A valid set covered by `k` chains of the `u`-cone relation at one
direction `θ` has at most `2k` points. -/
theorem card_le_two_mul_of_u_cone_chain_cover {n k : ℕ} (hn : 2 ≤ n) {S : Finset ℂ}
    (hB : StrictAngleBound (π / n) S) (θ : ℝ) (P : Fin k → Finset ℂ) (hPS : ∀ i, P i ⊆ S)
    (hP : ∀ i, UConeChain n θ (P i)) (hcov : S ⊆ Finset.univ.biUnion P) : S.card ≤ 2 * k :=
  calc S.card ≤ (Finset.univ.biUnion P).card := Finset.card_le_card hcov
    _ ≤ ∑ i, (P i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin k, 2 :=
      Finset.sum_le_sum fun i _ => card_le_two_of_uConeChain hn hB (hPS i) (hP i)
    _ = 2 * k := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- **W1 bound.** A cover by at most `5 * 2 ^ (n - 4)` chains of the `u`-cone relation at one
direction gives `|S| ≤ 5 * 2 ^ (n - 3)`. -/
theorem card_le_five_mul_of_u_cone_chain_cover {n k : ℕ} (hn : 4 ≤ n) {S : Finset ℂ}
    (hB : StrictAngleBound (π / n) S) (θ : ℝ) (P : Fin k → Finset ℂ) (hPS : ∀ i, P i ⊆ S)
    (hP : ∀ i, UConeChain n θ (P i)) (hcov : S ⊆ Finset.univ.biUnion P)
    (hk : k ≤ 5 * 2 ^ (n - 4)) : S.card ≤ 5 * 2 ^ (n - 3) := by
  have := card_le_two_mul_of_u_cone_chain_cover (by omega) hB θ P hPS hP hcov
  rw [show n - 3 = n - 4 + 1 by omega, pow_succ]
  omega

end PlanarWindow

end Erdos504
