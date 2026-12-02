import Erdos504.CrossingPotential

/-!
# Three-Label Triangle-Transversal Reduction and One-Sided Forced-Flip Bound

For every odd circumference `M = 2 * n - 1` (`n ≥ 3`) and every `C : TBConfig N (2 * n - 1)`:

* `TBConfig.card_le_two_pow_add_transversal`: if a set `T : Finset (Fin N)` meets every
  3-element chain `i < j < k` with `(C.a i j).val ≤ 2` and `(C.a j k).val ≤ 2`, then
  `N ≤ 2 ^ (n - 1) + T.card`.
* `TBConfig.forcedPos` and `TBConfig.forcedNeg`: the middle vertices of `{0, 1, 2}`-chains
  of positive (`out 0 ∧ in 2`) and negative (`in 0 ∧ out 2`) sign.
* `TBConfig.forcedPos_card_le`, `TBConfig.forcedNeg_card_le`: each sign class has size
  at most `2 ^ (n - 3)`.
* `TBConfig.card_le_two_pow_add_forced`: `N ≤ 2 ^ (n - 1) + (forcedPos C).card + (forcedNeg C).card`.
* `TBConfig.card_le_sendov_of_one_sided_forced`: whenever either sign class is empty
  (`forcedPos C = ∅ ∨ forcedNeg C = ∅`), `N ≤ 2 ^ (n - 1) + 2 ^ (n - 3)`.

All proofs are elementary and depend only on `(NZ)`, `(WAR)`, and `(WAL)` (strictly standard axioms).
-/

namespace Erdos504.Crossing

/-- A vertex set `T` is a 3-chain transversal for the initial 3-label window `{0, 1, 2}`
if it hits every triple `i < j < k` whose consecutive edges have labels `≤ 2`. -/
def IsWindow3Transversal {N M : ℕ} (C : TBConfig N M) (T : Finset (Fin N)) : Prop :=
  ∀ i j k : Fin N, i < j → j < k →
    (C.a i j).val ≤ 2 → (C.a j k).val ≤ 2 → i ∈ T ∨ j ∈ T ∨ k ∈ T

/-- **Three-label triangle-transversal bound:** for every `n ≥ 3`, every `TBConfig N (2 * n - 1)`,
and every transversal `T` of `{0, 1, 2}`-chains, `N ≤ 2 ^ (n - 1) + T.card`. -/
theorem TBConfig.card_le_two_pow_add_transversal {N n : ℕ} (hn : 3 ≤ n)
    (C : TBConfig N (2 * n - 1)) (T : Finset (Fin N))
    (hT : IsWindow3Transversal C T) :
    N ≤ 2 ^ (n - 1) + T.card := by
  classical
  let S : Finset (Fin N) := Finset.univ \ T
  have hsplit : S.card + T.card = N := by
    have hdisj : Disjoint S T := Finset.sdiff_disjoint
    have hunion : S ∪ T = Finset.univ := by
      ext x; simp [S]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  let code : Fin N → (Fin (n - 1) → Bool) := fun i s =>
    if s.val = 0 then
      decide (∃ j ∈ S, i < j ∧ (C.a i j).val ≤ 2)
    else
      decide (∃ j ∈ S, i < j ∧ 3 ≤ (C.a i j).val ∧ ((C.a i j).val - 3) / 2 = s.val - 1)
  have hinj : Set.InjOn code (S : Set (Fin N)) := by
    intro i hi j hj hcode
    by_contra hne
    have hcontra : ∀ u v : Fin N, u ∈ S → v ∈ S → u < v → code u = code v → False := by
      intro u v hu hv huv heq
      by_cases hle2 : (C.a u v).val ≤ 2
      · let s0 : Fin (n - 1) := ⟨0, by omega⟩
        have hu0 : code u s0 = true := by
          simp only [code, s0, ↓reduceIte, decide_eq_true_eq]
          exact ⟨v, hv, huv, hle2⟩
        have hv0 : code v s0 = true := by rw [← heq]; exact hu0
        simp only [code, s0, ↓reduceIte, decide_eq_true_eq] at hv0
        obtain ⟨w, hw, hvw, hvw2⟩ := hv0
        have hhit := hT u v w huv hvw hle2 hvw2
        have huT : u ∉ T := (Finset.mem_sdiff.mp hu).2
        have hvT : v ∉ T := (Finset.mem_sdiff.mp hv).2
        have hwT : w ∉ T := (Finset.mem_sdiff.mp hw).2
        rcases hhit with h | h | h
        · exact huT h
        · exact hvT h
        · exact hwT h
      · have hge3 : 3 ≤ (C.a u v).val := by omega
        have hltM : (C.a u v).val < 2 * n - 1 := (C.a u v).isLt
        let s : Fin (n - 1) := ⟨((C.a u v).val - 3) / 2 + 1, by omega⟩
        have hs_ne : s.val ≠ 0 := by dsimp [s]; omega
        have hu_s : code u s = true := by
          simp only [code, hs_ne, ↓reduceIte, decide_eq_true_eq]
          exact ⟨v, hv, huv, hge3, by simp [s]⟩
        have hv_s : code v s = true := by rw [← heq]; exact hu_s
        simp only [code, hs_ne, ↓reduceIte, decide_eq_true_eq] at hv_s
        obtain ⟨w, _, hvw, hw3, hdiv⟩ := hv_s
        have hnz := C.nz u v w huv hvw
        have hs_eq : s.val - 1 = ((C.a u v).val - 3) / 2 := by simp [s]
        omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hcontra i j (Finset.mem_coe.mp hi) (Finset.mem_coe.mp hj) hlt hcode
    · exact hcontra j i (Finset.mem_coe.mp hj) (Finset.mem_coe.mp hi) hgt hcode.symm
  have hS_card : S.card ≤ 2 ^ (n - 1) := by
    have h := Finset.card_le_card_of_injOn code
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
    simpa [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using h
  omega

/-- Positive forced-flip set `T₀⁺`: vertices with an outgoing label-`0` edge and an incoming
label-`2` edge. -/
noncomputable def TBConfig.forcedPos {N M : ℕ} (C : TBConfig N M) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun j =>
    (∃ k : Fin N, j < k ∧ (C.a j k).val = 0) ∧
    (∃ i : Fin N, i < j ∧ (C.a i j).val = 2))

/-- Negative forced-flip set `T₀⁻`: vertices with an incoming label-`0` edge and an outgoing
label-`2` edge. -/
noncomputable def TBConfig.forcedNeg {N M : ℕ} (C : TBConfig N M) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun j =>
    (∃ i : Fin N, i < j ∧ (C.a i j).val = 0) ∧
    (∃ k : Fin N, j < k ∧ (C.a j k).val = 2))

/-- `forcedPos C` and `forcedNeg C` are disjoint by `(NZ)`. -/
lemma TBConfig.forcedPos_disjoint_forcedNeg {N M : ℕ} (C : TBConfig N M) :
    Disjoint C.forcedPos C.forcedNeg := by
  classical
  rw [Finset.disjoint_left]
  intro j hpos hneg
  simp only [TBConfig.forcedPos, TBConfig.forcedNeg, Finset.mem_filter, Finset.mem_univ,
    true_and] at hpos hneg
  obtain ⟨⟨k, hjk, hak⟩, _⟩ := hpos
  obtain ⟨⟨i, hij, hai⟩, _⟩ := hneg
  have hnz := C.nz i j k hij hjk
  omega

/-- The union `T₀⁺ ∪ T₀⁻` is a transversal of all `{0, 1, 2}`-chains. -/
lemma TBConfig.forced_union_isWindow3Transversal {N M : ℕ} (C : TBConfig N M) :
    IsWindow3Transversal C (C.forcedPos ∪ C.forcedNeg) := by
  classical
  intro i j k hij hjk h1 h2
  right; left
  have hnz := C.nz i j k hij hjk
  rw [Finset.mem_union]
  rcases hnz with hlt | hgt
  · right
    simp only [TBConfig.forcedNeg, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨i, hij, by omega⟩, ⟨k, hjk, by omega⟩⟩
  · left
    simp only [TBConfig.forcedPos, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨k, hjk, by omega⟩, ⟨i, hij, by omega⟩⟩

/-- Auxiliary band bound: any subset `U` whose internal edge labels lie in `[4, 2 * n - 3]`
has cardinality at most `2 ^ (n - 3)`. -/
private lemma card_le_two_pow_sub_three_of_band {N n : ℕ} (hn : 3 ≤ n)
    (C : TBConfig N (2 * n - 1)) (U : Finset (Fin N))
    (hU : ∀ u ∈ U, ∀ v ∈ U, u < v → 4 ≤ (C.a u v).val ∧ (C.a u v).val ≤ 2 * n - 3) :
    U.card ≤ 2 ^ (n - 3) := by
  classical
  let code : Fin N → (Fin (n - 3) → Bool) := fun i s =>
    decide (∃ j ∈ U, i < j ∧ 4 ≤ (C.a i j).val ∧ ((C.a i j).val - 4) / 2 = s.val)
  have hinj : Set.InjOn code (U : Set (Fin N)) := by
    intro i hi j hj hcode
    by_contra hne
    have hcontra : ∀ u v : Fin N, u ∈ U → v ∈ U → u < v → code u = code v → False := by
      intro u v hu hv huv heq
      obtain ⟨hge4, hle⟩ := hU u hu v hv huv
      let s : Fin (n - 3) := ⟨((C.a u v).val - 4) / 2, by omega⟩
      have hu_s : code u s = true := by
        simp only [code, decide_eq_true_eq]
        exact ⟨v, hv, huv, hge4, rfl⟩
      have hv_s : code v s = true := by rw [← heq]; exact hu_s
      simp only [code, decide_eq_true_eq] at hv_s
      obtain ⟨w, _, hvw, hw4, hdiv⟩ := hv_s
      have hnz := C.nz u v w huv hvw
      have hs_eq : s.val = ((C.a u v).val - 4) / 2 := rfl
      omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hcontra i j (Finset.mem_coe.mp hi) (Finset.mem_coe.mp hj) hlt hcode
    · exact hcontra j i (Finset.mem_coe.mp hj) (Finset.mem_coe.mp hi) hgt hcode.symm
  have h := Finset.card_le_card_of_injOn code
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
  simpa [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using h

/-- Every positive forced-flip class satisfies `|T₀⁺| ≤ 2 ^ (n - 3)`. -/
theorem TBConfig.forcedPos_card_le {N n : ℕ} (hn : 3 ≤ n)
    (C : TBConfig N (2 * n - 1)) :
    C.forcedPos.card ≤ 2 ^ (n - 3) := by
  classical
  refine card_le_two_pow_sub_three_of_band hn C C.forcedPos ?_
  intro u hu v hv huv
  simp only [TBConfig.forcedPos, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  obtain ⟨⟨ku, huku, haku⟩, ⟨iu, hiuv, haiu⟩⟩ := hu
  obtain ⟨⟨kv, hvkv, hakv⟩, _⟩ := hv
  have hnz1 := C.nz iu u v hiuv huv
  have hnz2 := C.nz u v kv huv hvkv
  have hwar : (C.a u v).val ≠ (2 * n - 1) - 1 := by
    intro htop
    exact C.war u ku v huku huv ⟨haku, htop⟩
  have hlt := (C.a u v).isLt
  omega

/-- Every negative forced-flip class satisfies `|T₀⁻| ≤ 2 ^ (n - 3)`. -/
theorem TBConfig.forcedNeg_card_le {N n : ℕ} (hn : 3 ≤ n)
    (C : TBConfig N (2 * n - 1)) :
    C.forcedNeg.card ≤ 2 ^ (n - 3) := by
  classical
  refine card_le_two_pow_sub_three_of_band hn C C.forcedNeg ?_
  intro u hu v hv huv
  simp only [TBConfig.forcedNeg, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  obtain ⟨⟨iu, hiuv, haiu⟩, _⟩ := hu
  obtain ⟨⟨iv, hivv, haiv⟩, ⟨kv, hvkv, hakv⟩⟩ := hv
  have hnz1 := C.nz iu u v hiuv huv
  have hnz2 := C.nz u v kv huv hvkv
  have hwal : (C.a u v).val ≠ (2 * n - 1) - 1 := by
    intro htop
    exact C.wal iv u v hivv huv ⟨haiv, htop⟩
  have hlt := (C.a u v).isLt
  omega

/-- **Forced-flip cardinality bound:** `N ≤ 2 ^ (n - 1) + |T₀⁺| + |T₀⁻|`. -/
theorem TBConfig.card_le_two_pow_add_forced {N n : ℕ} (hn : 3 ≤ n)
    (C : TBConfig N (2 * n - 1)) :
    N ≤ 2 ^ (n - 1) + C.forcedPos.card + C.forcedNeg.card := by
  have h := C.card_le_two_pow_add_transversal hn (C.forcedPos ∪ C.forcedNeg)
    C.forced_union_isWindow3Transversal
  rw [Finset.card_union_of_disjoint C.forcedPos_disjoint_forcedNeg] at h
  omega

/-- **Forced Case 1 theorem (all `n ≥ 3`):** if either forced-flip class of `{0, 1, 2}` is empty,
then `N ≤ 2 ^ (n - 1) + 2 ^ (n - 3)`. -/
theorem TBConfig.card_le_sendov_of_one_sided_forced {N n : ℕ} (hn : 3 ≤ n)
    (C : TBConfig N (2 * n - 1))
    (h1 : C.forcedPos = ∅ ∨ C.forcedNeg = ∅) :
    N ≤ 2 ^ (n - 1) + 2 ^ (n - 3) := by
  have hmain := C.card_le_two_pow_add_forced hn
  have hpos := C.forcedPos_card_le hn
  have hneg := C.forcedNeg_card_le hn
  rcases h1 with hp | hn'
  · rw [hp, Finset.card_empty] at hmain; omega
  · rw [hn', Finset.card_empty] at hmain; omega

end Erdos504.Crossing
