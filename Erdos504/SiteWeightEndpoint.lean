import Erdos504.SiteWeightReduce
import Batteries.Tactic.OpenPrivate

/-!
# Site weight: the high polar endpoint

For `n ≥ 4`, a sharp site `p` and a polar endpoint `x` of `p` with slot count at least `n - 3`
leave weight at most `2 * 2 ^ (n - 3)` on the other sites (`A2_POLAR_ENDPOINT_HIGH`).

The proof splits the other sites into two sign classes by the bin `H = [π - π / n, π)` and
covers each class by `n - 3` bins that may depend on the site, through a per-site version of
the sign-word count `kraft`.
-/

open scoped Real

namespace Erdos504

namespace SiteWeight

open private phase_lift far_iff_lifts abs_arg_div_lifts phase_mem phase_neg_of_pos polar lift_neg
  exp_add_pi angle_eq_abs_arg_div lift_tie_false two_u_lt_pi far_left_ne_zero far_right_ne_zero
  arg_lift arg_mem_of_im_pos lift_ne_zero sin_transfer from Erdos504.SiteWeightSharp
open private im_div_ne_zero abs_arg_div_lt abs_arg_conj from Erdos504.SiteWeightSix
open private card_le_ceil ceil_lt_add_one' phase_gap_of_far' phase_eq_of_lift lift_pos_false
  chord_dir ray_data ray_pair after_data strictAngleBound_conj siteSlotCount_conj
  polarBefore_conj polarAfter_conj sum_conj conj_injective angle_conj sum_sdiff_polar
  im_neg_of_inv_im_pos inv_im_pos_of_im_neg from Erdos504.SiteWeightPolar

/-! ### Sign words with bins that depend on the site -/

/-- Sign-word count with a bin map `r y` that depends on the site `y`. -/
private lemma kraft_site {C : Finset ℂ} {m : ℕ} {F : ℂ → Finset ℂ} {r : ℂ → ℂ → ℕ}
    {sg : ℂ → Prop}
    (h1 : ∀ y ∈ C, ∀ f ∈ F y, r y f ∈ Finset.Icc 1 m)
    (h2 : ∀ y ∈ C, ∀ x ∈ C, x ≠ y → r y (x - y) ∈ Finset.Icc 1 m)
    (h3 : ∀ y ∈ C, ∀ f ∈ F y, ∀ g ∈ F y, r y f = r y g → f = g)
    (h4 : ∀ y ∈ C, ∀ f ∈ F y, ∀ x ∈ C, x ≠ y → r y f ≠ r y (x - y))
    (h5 : ∀ y ∈ C, ∀ x ∈ C, ∀ x' ∈ C, x ≠ y → x' ≠ y → r y (x - y) = r y (x' - y) →
      sg (x - y) → sg (x' - y))
    (h6 : ∀ y ∈ C, ∀ x ∈ C, x ≠ y → r y (x - y) = r x (y - x) ∧ (sg (x - y) ↔ ¬ sg (y - x))) :
    ∑ y ∈ C, 2 ^ (F y).card ≤ 2 ^ m := by
  classical
  obtain ⟨W, hWmem⟩ : ∃ W : ℂ → Finset (Finset ℕ), ∀ y w, w ∈ W y ↔
      (w ⊆ Finset.Icc 1 m ∧ ∀ x ∈ C, x ≠ y → (r y (x - y) ∈ w ↔ sg (x - y))) :=
    ⟨fun y => (Finset.Icc 1 m).powerset.filter
      fun w => ∀ x ∈ C, x ≠ y → (r y (x - y) ∈ w ↔ sg (x - y)),
      fun y w => by rw [Finset.mem_filter, Finset.mem_powerset]⟩
  have hdisj : ∀ y ∈ C, ∀ x ∈ C, y ≠ x → Disjoint (W y) (W x) := by
    intro y hy x hx hyx
    rw [Finset.disjoint_left]
    intro w hwy hwx
    have hy' := ((hWmem y w).mp hwy).2 x hx (Ne.symm hyx)
    have hx' := ((hWmem x w).mp hwx).2 y hy hyx
    obtain ⟨hr, hs⟩ := h6 y hy x hx (Ne.symm hyx)
    rw [hr] at hy'
    tauto
  have hbig : ∀ y ∈ C, 2 ^ (F y).card ≤ (W y).card := by
    intro y hy
    obtain ⟨word, hword⟩ : ∃ word : Finset ℂ → Finset ℕ, ∀ S, word S =
        ((C.erase y).filter fun x => sg (x - y)).image (fun x => r y (x - y)) ∪ S.image (r y) :=
      ⟨_, fun _ => rfl⟩
    have key : ∀ S : Finset ℂ, S ⊆ F y → ∀ f ∈ F y, (r y f ∈ word S ↔ f ∈ S) := by
      intro S hS f hf
      rw [hword]
      constructor
      · intro hk
        rcases Finset.mem_union.mp hk with hk | hk
        · obtain ⟨x, hx, hrr⟩ := Finset.mem_image.mp hk
          have hx' := Finset.mem_erase.mp (Finset.mem_filter.mp hx).1
          exact absurd hrr.symm (h4 y hy f hf x hx'.2 hx'.1)
        · obtain ⟨g, hg, hrr⟩ := Finset.mem_image.mp hk
          rw [← h3 y hy g (hS hg) f hf hrr]; exact hg
      · intro hfS
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem (r y) hfS)
    rw [← Finset.card_powerset]
    apply Finset.card_le_card_of_injOn word
    · intro S hS
      have hSF : S ⊆ F y := Finset.mem_powerset.mp (Finset.mem_coe.mp hS)
      rw [Finset.mem_coe, hWmem, hword]
      constructor
      · intro k hk
        rcases Finset.mem_union.mp hk with hk | hk
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
          have hx' := Finset.mem_erase.mp (Finset.mem_filter.mp hx).1
          exact h2 y hy x hx'.2 hx'.1
        · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hk
          exact h1 y hy f (hSF hf)
      · intro x hx hxy
        constructor
        · intro hk
          rcases Finset.mem_union.mp hk with hk | hk
          · obtain ⟨x', hx', hrr⟩ := Finset.mem_image.mp hk
            have hx'' := Finset.mem_filter.mp hx'
            have hx3 := Finset.mem_erase.mp hx''.1
            exact h5 y hy x' hx3.2 x hx hx3.1 hxy hrr hx''.2
          · obtain ⟨f, hf, hrr⟩ := Finset.mem_image.mp hk
            exact absurd hrr (h4 y hy f (hSF hf) x hx hxy)
        · intro hs
          exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxy, hx⟩, hs⟩, rfl⟩)
    · intro S hS T hT hST
      have hSF : S ⊆ F y := Finset.mem_powerset.mp (Finset.mem_coe.mp hS)
      have hTF : T ⊆ F y := Finset.mem_powerset.mp (Finset.mem_coe.mp hT)
      ext f
      constructor
      · intro hf
        refine (key T hTF f (hSF hf)).mp ?_
        rw [← hST]
        exact (key S hSF f (hSF hf)).mpr hf
      · intro hf
        refine (key S hSF f (hTF hf)).mp ?_
        rw [hST]
        exact (key T hTF f (hTF hf)).mpr hf
  calc ∑ y ∈ C, 2 ^ (F y).card ≤ ∑ y ∈ C, (W y).card := Finset.sum_le_sum hbig
    _ = (C.biUnion W).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (Finset.Icc 1 m).powerset.card := Finset.card_le_card (by
        intro w hw
        obtain ⟨y, -, hwy⟩ := Finset.mem_biUnion.mp hw
        exact Finset.mem_powerset.mpr ((hWmem y w).mp hwy).1)
    _ = 2 ^ m := by rw [Finset.card_powerset, Nat.card_Icc]; simp

/-- **Cap from per-site bins.** Let `Q` be valid, `n ≥ 4`, `C ⊆ Q`, and measure phases from `d`.
Give each site `v ∈ C` half-open bins `[ℓ v j, ℓ v j + π / n)`, `1 ≤ j ≤ m`, increasing in `j`
by at least `π / n`. If every chord of `C` has phase in `(0, π)` and in one bin with the same
index at both ends, and every slot of `F v` lies in a bin of `v`, then
`∑ v ∈ C, 2 ^ |F v| ≤ 2 ^ m`. -/
private theorem site_bins_cap {n m : ℕ} (hn : 4 ≤ n) {Q C : Finset ℂ} {d : ℂ} (hd : d ≠ 0)
    (hB : Crossing.StrictAngleBound (π / n) Q) (hCQ : C ⊆ Q) (ℓ : ℂ → ℕ → ℝ)
    (F : ℂ → Finset ℂ) (hF : ∀ v ∈ C, pencilSlots (π / n) (pencil Q v) (F v))
    (hmono : ∀ v ∈ C, ∀ j j' : ℕ, j < j' → ℓ v j + π / n ≤ ℓ v j')
    (hchord : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 0 < phase d (y - x) ∧ phase d (y - x) < π ∧
      ∃ j ∈ Finset.Icc 1 m, (ℓ x j ≤ phase d (y - x) ∧ phase d (y - x) < ℓ x j + π / n) ∧
        (ℓ y j ≤ phase d (y - x) ∧ phase d (y - x) < ℓ y j + π / n))
    (hslot : ∀ v ∈ C, ∀ f ∈ F v, ∃ j ∈ Finset.Icc 1 m, ℓ v j ≤ phase d f ∧
      phase d f < ℓ v j + π / n) :
    ∑ v ∈ C, 2 ^ (F v).card ≤ 2 ^ m := by
  classical
  obtain ⟨hu, h2u⟩ := two_u_lt_pi hn
  set P : ℂ → ℝ → ℕ → Prop := fun v θ j => j ∈ Finset.Icc 1 m ∧ ℓ v j ≤ θ ∧ θ < ℓ v j + π / n
    with hP
  have huniq : ∀ v ∈ C, ∀ θ j j', P v θ j → P v θ j' → j = j' := by
    rintro v hv θ j j' ⟨-, a1, a2⟩ ⟨-, b1, b2⟩
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := hmono v hv j j' h; linarith
    · have := hmono v hv j' j h; linarith
  set R : ℂ → ℝ → ℕ := fun v θ => if h : ∃ j, P v θ j then Nat.find h else 0 with hR
  have hRspec : ∀ v θ, (∃ j, P v θ j) → P v θ (R v θ) := by
    intro v θ h
    simp only [hR, dif_pos h]
    exact Nat.find_spec h
  have hReq : ∀ v ∈ C, ∀ θ j, P v θ j → R v θ = j := fun v hv θ j h =>
    huniq v hv θ _ _ (hRspec v θ ⟨j, h⟩) h
  have hRnear : ∀ v θ θ', (∃ j, P v θ j) → (∃ j, P v θ' j) → R v θ = R v θ' →
      |θ - θ'| < π / n := by
    intro v θ θ' h h' he
    obtain ⟨-, a1, a2⟩ := hRspec v θ h
    obtain ⟨-, b1, b2⟩ := hRspec v θ' h'
    rw [he] at a1 a2
    rw [abs_lt]; constructor <;> linarith
  have hfar : ∀ {z w : ℂ}, projectiveFar (π / n) z w → π / n < |phase d z - phase d w| :=
    fun h => (phase_gap_of_far' hd (far_left_ne_zero hu h) (far_right_ne_zero hu h) h).1
  have hslotP : ∀ y ∈ C, ∀ f ∈ F y, ∃ j, P y (phase d f) j := by
    intro y hy f hf
    obtain ⟨j, hj, h1, h2⟩ := hslot y hy f hf
    exact ⟨j, hj, h1, h2⟩
  have hchordP : ∀ y ∈ C, ∀ x ∈ C, x ≠ y → ∃ j, P y (phase d (x - y)) j := by
    intro y hy x hx hxy
    obtain ⟨-, -, j, hj, ⟨h1, h2⟩, -⟩ := hchord y hy x hx hxy.symm
    exact ⟨j, hj, h1, h2⟩
  exact kraft_site (C := C) (m := m) (F := F) (r := fun v z => R v (phase d z))
    (sg := fun z => 0 ≤ Complex.arg (z / d))
    (fun y hy f hf => (hRspec _ _ (hslotP y hy f hf)).1)
    (fun y hy x hx hxy => (hRspec _ _ (hchordP y hy x hx hxy)).1)
    (fun y hy f hf g hg hr => by
      by_contra hne
      have h1 := hfar ((hF y hy).2.1 f hf g hg hne)
      have h2 := hRnear _ _ _ (hslotP y hy f hf) (hslotP y hy g hg) hr
      linarith)
    (fun y hy f hf x hx hxy hr => by
      have h1 := hfar ((hF y hy).2.2 f hf (x - y) (mem_pencil.mpr ⟨x, hCQ hx, hxy, rfl⟩))
      have h2 := hRnear _ _ _ (hslotP y hy f hf) (hchordP y hy x hx hxy) hr
      linarith)
    (fun y hy x hx x' hx' hxy hx'y hr hs => by
      by_contra hns
      have hxx' : x ≠ x' := fun h => hns (h ▸ hs)
      have hc := hchord y hy x hx hxy.symm
      have hc' := hchord y hy x' hx' hx'y.symm
      have hnear := hRnear _ _ _ (hchordP y hy x hx hxy) (hchordP y hy x' hx' hx'y) hr
      obtain ⟨κ, hκ, hl, hsg⟩ := phase_lift hd (sub_ne_zero.mpr hxy)
      obtain ⟨κ', hκ', hl', hsg'⟩ := phase_lift hd (sub_ne_zero.mpr hx'y)
      have hκpos : 0 < κ := hsg.mpr hs
      have hκ'neg : κ' < 0 := lt_of_le_of_ne (not_lt.mp fun h => hns (hsg'.mp h)) hκ'
      have hang := hB x (hCQ hx) y (hCQ hy) x' (hCQ hx') hxy hx'y hxx'
      rw [angle_eq_abs_arg_div hxy hx'y,
        abs_arg_div_lifts hd hκ hκ' hl hl' (by linarith) (by linarith),
        if_neg (not_lt.mpr (div_nonpos_iff.mpr (Or.inl ⟨hκpos.le, hκ'neg.le⟩)))] at hang
      linarith)
    (fun y hy x hx hxy => by
      obtain ⟨c1, c2, j, hj, ⟨a1, a2⟩, ⟨b1, b2⟩⟩ := hchord y hy x hx hxy.symm
      have hneg := phase_neg_of_pos hd (sub_ne_zero.mpr hxy) c1 c2
      rw [neg_sub] at hneg
      refine ⟨?_, fun h h' => (hneg.2.mp h') h, fun h => by_contra fun h' => h (hneg.2.mpr h')⟩
      show R y (phase d (x - y)) = R x (phase d (y - x))
      rw [hneg.1, hReq y hy _ j ⟨hj, a1, a2⟩, hReq x hx _ j ⟨hj, b1, b2⟩])

/-- A point of `[A, A + N w)` lies in one of the `N` half-open bins `[A + (j - 1) w, A + j w)`. -/
private lemma bin_of_Ico {A θ w : ℝ} {N : ℕ} (hw : 0 < w) (h1 : A ≤ θ) (h2 : θ < A + N * w) :
    ∃ j ∈ Finset.Icc 1 N, A + ((j : ℝ) - 1) * w ≤ θ ∧ θ < A + j * w := by
  have hx0 : 0 ≤ (θ - A) / w := div_nonneg (by linarith) hw.le
  have hxN : (θ - A) / w < N := by rw [div_lt_iff₀ hw]; linarith
  have hxw : (θ - A) / w * w = θ - A := div_mul_cancel₀ _ hw.ne'
  have hf1 := Nat.floor_le hx0
  have hf2 := Nat.lt_floor_add_one ((θ - A) / w)
  have hfN : ⌊(θ - A) / w⌋₊ < N := (Nat.floor_lt hx0).mpr hxN
  refine ⟨⌊(θ - A) / w⌋₊ + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, ?_⟩ <;> push_cast
  · nlinarith
  · nlinarith

/-! ### Geometry after the endpoint -/

private lemma pos_of_mul_eq {a b s t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (h : a * s = b * t) : 0 < s := by
  by_contra hc
  have h1 := mul_nonpos_of_nonneg_of_nonpos ha.le (not_lt.mp hc)
  have h2 := mul_pos hb ht
  linarith

private lemma pos_of_sin_pos {y : ℝ} (h : 0 < Real.sin y) (h1 : -π ≤ y) : 0 < y := by
  by_contra hc
  exact absurd h (not_lt.mpr (Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.mp hc) h1))

private lemma lt_pi_of_sin_pos {y : ℝ} (h : 0 < Real.sin y) (h1 : y ≤ 2 * π) : y < π := by
  by_contra hc
  have h2 : 0 ≤ Real.sin (y - π) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [Real.sin_sub_pi] at h2
  linarith

/-- Two lines at a site with phases within `u` and opposite signs make an angle above
`π - u`. -/
private lemma opp_close_false {u : ℝ} {D a b c : ℂ} (hD : D ≠ 0) (hab : a ≠ b) (hcb : c ≠ b)
    (hang : EuclideanGeometry.angle a b c < π - u)
    (hs1 : 0 ≤ Complex.arg ((a - b) / D)) (hs2 : ¬ 0 ≤ Complex.arg ((c - b) / D))
    (hclose : |phase D (a - b) - phase D (c - b)| < u) : False := by
  obtain ⟨κ, hκ, hl, hsg⟩ := phase_lift hD (sub_ne_zero.mpr hab)
  obtain ⟨κ', hκ', hl', hsg'⟩ := phase_lift hD (sub_ne_zero.mpr hcb)
  have hκpos : 0 < κ := hsg.mpr hs1
  have hκ'neg : κ' < 0 := lt_of_le_of_ne (not_lt.mp fun h => hs2 (hsg'.mp h)) hκ'
  have p1 := phase_mem D (a - b)
  have p2 := phase_mem D (c - b)
  rw [angle_eq_abs_arg_div hab hcb,
    abs_arg_div_lifts hD hκ hκ' hl hl' (by linarith) (by linarith),
    if_neg (not_lt.mpr (div_nonpos_iff.mpr (Or.inl ⟨hκpos.le, hκ'neg.le⟩)))] at hang
  linarith

/-- **Chord between two sites after the endpoint.** Sites `i`, `j` with bearings `αi < αj`
from `p` and line lifts `li`, `lj` from `x`: the chord `i → j` has phase `θ` in
`(αi + u, αj + π - u)`, its argument is `θ`, and the order of `li`, `lj` bounds `θ`. -/
private lemma endpoint_chord {u : ℝ} {D p x i j : ℂ} {ρi ρj αi αj τi τj li lj : ℝ}
    (hD : D ≠ 0) (hu : 0 < u) (hρi : 0 < ρi) (hρj : 0 < ρj)
    (hpi : i - p = D * (ρi * Complex.exp ((αi : ℂ) * Complex.I)))
    (hpj : j - p = D * (ρj * Complex.exp ((αj : ℂ) * Complex.I)))
    (hτi : 0 < τi) (hτj : 0 < τj)
    (hxi : i - x = D * (τi * Complex.exp ((li : ℂ) * Complex.I)))
    (hxj : j - x = D * (τj * Complex.exp ((lj : ℂ) * Complex.I)))
    (hαi : 0 < αi) (hαj : αj < u) (hαij : αi < αj)
    (hli1 : u < li) (hli2 : li < αi + π - u) (hlj1 : u < lj) (hlj2 : lj < αj + π - u)
    (hij : i ≠ j)
    (a1 : EuclideanGeometry.angle p i j < π - u) (a2 : EuclideanGeometry.angle p j i < π - u)
    (a3 : EuclideanGeometry.angle x i j < π - u) (a4 : EuclideanGeometry.angle x j i < π - u) :
    li ≠ lj ∧ ∃ θ : ℝ, phase D (j - i) = θ ∧ Complex.arg ((j - i) / D) = θ ∧
      αi + u < θ ∧ θ < αj + π - u ∧
      (li < lj → li + u < θ ∧ lj < θ) ∧ (lj < li → θ < li - u ∧ θ < lj) := by
  have hpi' := Real.pi_pos
  obtain ⟨τ, θ, hτ, he, h1, h2⟩ := chord_dir hD hρi hρj hpi hpj hαij (by linarith) a1 a2
  have hph : phase D (j - i) = θ := by
    rw [he]; exact phase_eq_of_lift hD hτ.ne' (by linarith) (by linarith)
  have harg : Complex.arg ((j - i) / D) = θ := by
    rw [he, mul_div_cancel_left₀ _ hD, arg_lift hτ.ne' (by linarith) (by linarith), if_pos hτ]
  have hne : li ≠ lj := by
    intro hl
    rw [hl] at hxi
    exact lift_tie_false hD hu hτi hτj hxi hxj hij a3 a4
  refine ⟨hne, θ, hph, harg, h1, h2, fun hlt => ?_, fun hlt => ?_⟩
  · obtain ⟨τ', θ', hτ', he', h1', h2'⟩ := chord_dir hD hτi hτj hxi hxj hlt (by linarith) a3 a4
    have heq : θ = θ' := by
      by_contra hc
      rcases lt_or_gt_of_ne hc with h | h
      · exact lift_pos_false hD hτ hτ' (he.symm.trans he') (by linarith) (by linarith)
      · exact lift_pos_false hD hτ' hτ (he'.symm.trans he) (by linarith) (by linarith)
    obtain ⟨-, hs⟩ := sin_transfer hD hτi hτj hxi hxj he
    have hs1 : 0 < Real.sin (lj - li) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hs2 : 0 < Real.sin (θ - lj) := pos_of_mul_eq (div_pos hτ hτj) (div_pos hτi hτj) hs1 hs
    have := pos_of_sin_pos hs2 (by linarith)
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨τ', θ', hτ', he', h1', h2'⟩ := chord_dir hD hτj hτi hxj hxi hlt (by linarith) a4 a3
    have hx := exp_add_pi (θ' - π)
    rw [sub_add_cancel] at hx
    have he'' : j - i = D * (τ' * Complex.exp (((θ' - π : ℝ) : ℂ) * Complex.I)) := by
      have e : j - i = -(i - j) := by ring
      rw [e, he', hx]; ring
    have heq : θ = θ' - π := by
      by_contra hc
      rcases lt_or_gt_of_ne hc with h | h
      · exact lift_pos_false hD hτ hτ' (he.symm.trans he'') (by linarith) (by linarith)
      · exact lift_pos_false hD hτ' hτ (he''.symm.trans he) (by linarith) (by linarith)
    obtain ⟨hs, -⟩ := sin_transfer hD hτj hτi hxj hxi he'
    have hs1 : 0 < Real.sin (li - lj) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hs2 : 0 < Real.sin (θ' - lj) := pos_of_mul_eq (div_pos hτ' hτj) (div_pos hτi hτj) hs1 hs
    have := lt_pi_of_sin_pos hs2 (by linarith)
    exact ⟨by linarith, by linarith⟩

set_option maxHeartbeats 16000000 in
/-- **Core.** A sharp site `p` and a site `x` with `a_x ≥ n - 3`: the sites after `x` in the
polar order around `p` weigh at most `2 * 2 ^ (n - 3)`. -/
private theorem endpoint_core {n : ℕ} (hn : 4 ≤ n) {Q : Finset ℂ}
    (hB : Crossing.StrictAngleBound (π / n) Q) {p x : ℂ} (hp : isSharp n Q p) (hx : x ∈ Q)
    (hpx : p ≠ x) (hh : n - 3 ≤ siteSlotCount n Q x) :
    ∑ v ∈ polarAfter Q p x, 2 ^ siteSlotCount n Q v ≤ 2 * 2 ^ (n - 3) := by
  classical
  have hn3 : 3 ≤ n := by omega
  obtain ⟨hu, h2u⟩ := two_u_lt_pi hn
  have hpi := Real.pi_pos
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnu : (n : ℝ) * (π / n) = π := by field_simp
  have hD : x - p ≠ 0 := sub_ne_zero.mpr hpx.symm
  have hQ2 : 2 ≤ Q.card := Finset.one_lt_card.mpr ⟨p, hp.1, x, hx, hpx⟩
  obtain ⟨T, hT_def⟩ : ∃ T : Finset ℂ, T = polarAfter Q p x := ⟨_, rfl⟩
  rw [← hT_def]
  have hTQ : ∀ t ∈ T, t ∈ Q ∧ t ≠ p ∧ t ≠ x := fun t ht => by
    rw [hT_def] at ht
    exact ⟨(mem_polarAfter.mp ht).1, (mem_polarAfter.mp ht).2.1, (mem_polarAfter.mp ht).2.2.1⟩
  have hdata : ∀ t ∈ T, ∃ ρ α τ l : ℝ, 0 < ρ ∧
      t - p = (x - p) * (ρ * Complex.exp ((α : ℂ) * Complex.I)) ∧ 0 < α ∧ α < π / n ∧ 0 < τ ∧
      t - x = (x - p) * (τ * Complex.exp ((l : ℂ) * Complex.I)) ∧ π / n < l ∧
      l < α + π - π / n := by
    intro t ht
    obtain ⟨htQ, htp, -⟩ := hTQ t ht
    obtain ⟨hρ, hr, ha⟩ := ray_data hn hB hp hx hpx htQ htp
    obtain ⟨hα, τ, l, hτ, he, h1, h2⟩ := after_data hn hB hp hx hpx (hT_def ▸ ht)
    exact ⟨_, _, τ, l, hρ, hr, hα, (abs_lt.mp ha).2, hτ, he, h1, h2⟩
  choose! ρ α τ l hdat using hdata
  choose G hG using fun y : ℂ => exists_pencilSlots_card_eq hn3 (pencil Q y)
  set u := π / n with hu_def
  have hGcard : ∀ v, siteSlotCount n Q v = (G v).card := fun v => by
    unfold siteSlotCount; rw [if_pos hQ2, (hG v).2]
  have hlπ : ∀ t ∈ T, l t < π := fun t ht => by
    linarith [(hdat t ht).2.2.2.2.2.2.2, (hdat t ht).2.2.2.1]
  have hαinj : ∀ i ∈ T, ∀ j ∈ T, α i = α j → i = j := by
    intro i hi j hj he
    by_contra hij
    obtain ⟨hρi, hri, -⟩ := hdat i hi
    obtain ⟨hρj, hrj, -⟩ := hdat j hj
    rw [he] at hri
    exact lift_tie_false hD hu hρi hρj hri hrj hij
      (hB p hp.1 i (hTQ i hi).1 j (hTQ j hj).1 (hTQ i hi).2.1.symm (Ne.symm hij)
        (hTQ j hj).2.1.symm)
      (hB p hp.1 j (hTQ j hj).1 i (hTQ i hi).1 (hTQ j hj).2.1.symm hij (hTQ i hi).2.1.symm)
  have hchd : ∀ i ∈ T, ∀ j ∈ T, α i < α j → l i ≠ l j ∧ ∃ θ : ℝ, phase (x - p) (j - i) = θ ∧
      Complex.arg ((j - i) / (x - p)) = θ ∧ α i + u < θ ∧ θ < α j + π - u ∧
      (l i < l j → l i + u < θ ∧ l j < θ) ∧ (l j < l i → θ < l i - u ∧ θ < l j) := by
    intro i hi j hj hlt
    have hij : i ≠ j := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    obtain ⟨hρi, hri, hαi, -, hτi, hxi, hli1, hli2⟩ := hdat i hi
    obtain ⟨hρj, hrj, -, hαj, hτj, hxj, hlj1, hlj2⟩ := hdat j hj
    obtain ⟨hiQ, hip, hix⟩ := hTQ i hi
    obtain ⟨hjQ, hjp, hjx⟩ := hTQ j hj
    exact endpoint_chord hD hu hρi hρj hri hrj hτi hτj hxi hxj hαi hαj hlt hli1 hli2 hlj1
      hlj2 hij
      (hB p hp.1 i hiQ j hjQ hip.symm (Ne.symm hij) hjp.symm)
      (hB p hp.1 j hjQ i hiQ hjp.symm hij hip.symm)
      (hB x hx i hiQ j hjQ hix.symm (Ne.symm hij) hjx.symm)
      (hB x hx j hjQ i hiQ hjx.symm hij hix.symm)
  have hθlt : ∀ i ∈ T, ∀ j ∈ T, α i < α j →
      0 < phase (x - p) (j - i) ∧ phase (x - p) (j - i) < π := by
    intro i hi j hj hlt
    obtain ⟨-, θ, hθ, -, h1, h2, -⟩ := hchd i hi j hj hlt
    rw [hθ]
    exact ⟨by linarith [(hdat i hi).2.2.1], by linarith [(hdat j hj).2.2.2.1]⟩
  have hneg : ∀ i ∈ T, ∀ j ∈ T, α i < α j → phase (x - p) (i - j) = phase (x - p) (j - i) ∧
      ¬ 0 ≤ Complex.arg ((i - j) / (x - p)) := by
    intro i hi j hj hlt
    have hne : j - i ≠ 0 := sub_ne_zero.mpr (fun h => by rw [h] at hlt; exact lt_irrefl _ hlt)
    obtain ⟨h1, h2⟩ := hθlt i hi j hj hlt
    have key := phase_neg_of_pos hD hne h1 h2
    rw [neg_sub] at key
    obtain ⟨-, θ, -, harg, hθ1, -⟩ := hchd i hi j hj hlt
    refine ⟨key.1, fun h => (key.2.mp h) ?_⟩
    rw [harg]; linarith [(hdat i hi).2.2.1]
  have hsymm : ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
      phase (x - p) (i - j) = phase (x - p) (j - i) := by
    intro i hi j hj hij
    rcases lt_trichotomy (α i) (α j) with h | h | h
    · exact (hneg i hi j hj h).1
    · exact absurd (hαinj i hi j hj h) hij
    · exact (hneg j hj i hi h).1.symm
  -- slots at the sites of `T`
  have hslotv : ∀ v ∈ T, ∀ f ∈ G v, α v + u < phase (x - p) f ∧
      phase (x - p) f < α v + π - u ∧ u < |phase (x - p) f - l v| := by
    intro v hv f hf
    obtain ⟨hρv, hrv, hαv0, hαvu, hτv, hlv, hlv1, hlv2⟩ := hdat v hv
    obtain ⟨hvQ, hvp, hvx⟩ := hTQ v hv
    obtain ⟨κ, hκ, hl, -⟩ := phase_lift hD ((hG v).1.1 f hf)
    have pm := phase_mem (x - p) f
    have hpv := lift_neg hrv
    have hxv := lift_neg hlv
    rw [neg_sub] at hpv hxv
    have far1 := (hG v).1.2.2 f hf _ (mem_pencil.mpr ⟨p, hp.1, hvp.symm, rfl⟩)
    rw [far_iff_lifts hD hκ (neg_ne_zero.mpr hρv.ne') hl hpv (by linarith) (by linarith)]
      at far1
    have far2 := (hG v).1.2.2 f hf _ (mem_pencil.mpr ⟨x, hx, hvx.symm, rfl⟩)
    rw [far_iff_lifts hD hκ (neg_ne_zero.mpr hτv.ne') hl hxv (by linarith) (by linarith)]
      at far2
    have h1 : α v + u < phase (x - p) f := by
      rcases lt_abs.mp far1.1 with h | h <;> linarith
    have h2 : phase (x - p) f < α v + π - u := by
      have := le_abs_self (phase (x - p) f - α v); linarith [far1.2]
    exact ⟨h1, h2, far2.1⟩
  obtain ⟨F', hF'⟩ : ∃ F' : ℂ → Finset ℂ, ∀ v, F' v =
      (G v).filter (fun f => phase (x - p) f < π - u) := ⟨_, fun _ => rfl⟩
  have hF'slots : ∀ v ∈ T, pencilSlots u (pencil Q v) (F' v) := fun v _ => by
    rw [hF']
    exact ⟨fun f hf => (hG v).1.1 f (Finset.mem_filter.mp hf).1,
      fun f hf g hg hfg => (hG v).1.2.1 f (Finset.mem_filter.mp hf).1 g
        (Finset.mem_filter.mp hg).1 hfg,
      fun f hf e he => (hG v).1.2.2 f (Finset.mem_filter.mp hf).1 e he⟩
  have hF'mem : ∀ v, ∀ f ∈ F' v, f ∈ G v ∧ phase (x - p) f < π - u := fun v f hf => by
    rw [hF'] at hf; exact Finset.mem_filter.mp hf
  -- a slot in `H` and a chord in `H` at one site are too close
  have hHslot : ∀ v ∈ T, ∀ f ∈ G v, ∀ w ∈ T, w ≠ v → π - u ≤ phase (x - p) f →
      π - u ≤ phase (x - p) (w - v) → False := by
    intro v hv f hf w hw hwv h1 h2
    have := (phase_gap_of_far' hD ((hG v).1.1 f hf) (sub_ne_zero.mpr hwv)
      ((hG v).1.2.2 f hf _ (mem_pencil.mpr ⟨w, (hTQ w hw).1, hwv, rfl⟩))).1
    have p1 := phase_mem (x - p) f
    have p2 := phase_mem (x - p) (w - v)
    have : |phase (x - p) f - phase (x - p) (w - v)| ≤ u := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  obtain ⟨Out, hOut⟩ : ∃ Out : ℂ → Prop, ∀ v, Out v ↔
      ∃ w ∈ T, α v < α w ∧ π - u ≤ phase (x - p) (w - v) := ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨Hs, hHs⟩ : ∃ Hs : ℂ → Prop, ∀ v, Hs v ↔
      ∃ f ∈ G v, π - u ≤ phase (x - p) f := ⟨_, fun _ => Iff.rfl⟩
  have hHsOut : ∀ v ∈ T, Hs v → ¬ Out v := by
    intro v hv hs ho
    obtain ⟨f, hf, hf1⟩ := (hHs v).mp hs
    obtain ⟨w, hw, hvw, hw1⟩ := (hOut v).mp ho
    exact hHslot v hv f hf w hw (fun h => by rw [h] at hvw; exact lt_irrefl _ hvw) hf1 hw1
  -- the two classes have no chord in `H`
  have noHA : ∀ i ∈ T.filter (fun v => Hs v ∨ Out v), ∀ j ∈ T.filter (fun v => Hs v ∨ Out v),
      α i < α j → phase (x - p) (j - i) < π - u := by
    intro i hi j hj hlt
    obtain ⟨hiT, -⟩ := Finset.mem_filter.mp hi
    obtain ⟨hjT, hj'⟩ := Finset.mem_filter.mp hj
    by_contra hc
    push Not at hc
    have hij : i ≠ j := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    rcases hj' with hs | ho
    · obtain ⟨f, hf, hf1⟩ := (hHs j).mp hs
      exact hHslot j hjT f hf i hiT hij hf1 (by rw [hsymm i hiT j hjT hij]; exact hc)
    · obtain ⟨w, hw, hjw, hw1⟩ := (hOut j).mp ho
      have hwj : w ≠ j := fun h => by rw [h] at hjw; exact lt_irrefl _ hjw
      have hwi : w ≠ i := fun h => by rw [h] at hjw; linarith
      obtain ⟨-, θ', hθ', harg', -⟩ := hchd j hjT w hw hjw
      obtain ⟨-, θ'', -, -, hθ''1, -⟩ := hchd j hjT w hw hjw
      have hs1 : 0 ≤ Complex.arg ((w - j) / (x - p)) := by
        rw [harg']; linarith [(hdat j hjT).2.2.1, hθ''1]
      obtain ⟨hph, hs2⟩ := hneg i hiT j hjT hlt
      have t1 := (hθlt i hiT j hjT hlt).2
      have t2 := (hθlt j hjT w hw hjw).2
      exact opp_close_false hD hwj hij
        (hB w (hTQ w hw).1 j (hTQ j hjT).1 i (hTQ i hiT).1 hwj hij hwi) hs1 hs2
        (by rw [hph, abs_lt]; constructor <;> linarith)
  have noHB : ∀ i ∈ T.filter (fun v => ¬ Out v), ∀ j ∈ T.filter (fun v => ¬ Out v),
      α i < α j → phase (x - p) (j - i) < π - u := by
    intro i hi j hj hlt
    by_contra hc
    exact (Finset.mem_filter.mp hi).2 ((hOut i).mpr ⟨j, (Finset.mem_filter.mp hj).1, hlt,
      not_lt.mp hc⟩)
  -- per-class cap
  have hclass : ∀ C ⊆ T, (∀ i ∈ C, ∀ j ∈ C, α i < α j → phase (x - p) (j - i) < π - u) →
      ∑ v ∈ C, 2 ^ (F' v).card ≤ 2 ^ (n - 3) := by
    intro C hCT hnoH
    rcases C.eq_empty_or_nonempty with hC | hCne
    · rw [hC, Finset.sum_empty]; exact Nat.zero_le _
    have hCQ : C ⊆ Q := fun v hv => (hTQ v (hCT hv)).1
    have hn3R : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
    -- turn a pair statement for `α i < α j` into the chord hypothesis
    have hlift : ∀ ℓ : ℂ → ℕ → ℝ, (∀ i ∈ C, ∀ j ∈ C, α i < α j →
        ∃ k ∈ Finset.Icc 1 (n - 3),
          (ℓ i k ≤ phase (x - p) (j - i) ∧ phase (x - p) (j - i) < ℓ i k + u) ∧
          (ℓ j k ≤ phase (x - p) (j - i) ∧ phase (x - p) (j - i) < ℓ j k + u)) →
        ∀ a ∈ C, ∀ b ∈ C, a ≠ b → 0 < phase (x - p) (b - a) ∧ phase (x - p) (b - a) < π ∧
          ∃ k ∈ Finset.Icc 1 (n - 3),
            (ℓ a k ≤ phase (x - p) (b - a) ∧ phase (x - p) (b - a) < ℓ a k + u) ∧
            (ℓ b k ≤ phase (x - p) (b - a) ∧ phase (x - p) (b - a) < ℓ b k + u) := by
      intro ℓ hpair a ha b hb hab
      rcases lt_trichotomy (α a) (α b) with h | h | h
      · exact ⟨(hθlt a (hCT ha) b (hCT hb) h).1, (hθlt a (hCT ha) b (hCT hb) h).2,
          hpair a ha b hb h⟩
      · exact absurd (hαinj a (hCT ha) b (hCT hb) h) hab
      · obtain ⟨k, hk, h1, h2⟩ := hpair b hb a ha h
        rw [hsymm b (hCT hb) a (hCT ha) (Ne.symm hab)]
        exact ⟨(hθlt b (hCT hb) a (hCT ha) h).1, (hθlt b (hCT hb) a (hCT ha) h).2, k, hk, h2, h1⟩
    by_cases hshort : ∀ t ∈ T, π - 2 * u ≤ l t
    · -- short fan
      obtain ⟨e, he, hemin⟩ := C.exists_min_image α hCne
      have hord : ∀ i ∈ C, ∀ j ∈ C, α i < α j → l j < l i ∧
          α i + u < phase (x - p) (j - i) ∧ phase (x - p) (j - i) < l i - u := by
        intro i hi j hj hlt
        obtain ⟨hne, θ, hθ, -, h1, h2, h3, h4⟩ := hchd i (hCT hi) j (hCT hj) hlt
        have hH := hnoH i hi j hj hlt
        rw [hθ] at hH ⊢
        rcases lt_or_gt_of_ne hne with h | h
        · have := (h3 h).1; have := hshort i (hCT hi); linarith
        · exact ⟨h, h1, (h4 h).1⟩
      have hle : ∀ t ∈ C, α e ≤ α t ∧ l t ≤ l e := by
        intro t ht
        refine ⟨hemin t ht, ?_⟩
        by_cases hte : t = e
        · rw [hte]
        · have hlt : α e < α t := lt_of_le_of_ne (hemin t ht)
            (fun h => hte (hαinj e (hCT he) t (hCT ht) h).symm)
          exact (hord e he t ht hlt).1.le
      have hle_e := (hdat e (hCT he)).2.2.2.2.2.2.2
      have hbin : ∀ θ, α e + u < θ → θ < l e - u → ∃ k ∈ Finset.Icc 1 (n - 3),
          α e + k * u ≤ θ ∧ θ < α e + k * u + u := by
        intro θ h1 h2
        obtain ⟨k, hk, hk1, hk2⟩ := bin_of_Ico (A := α e + u) (N := n - 3) hu h1.le (by
          rw [hn3R]; nlinarith)
        exact ⟨k, hk, by linarith, by linarith⟩
      refine (site_bins_cap hn hD hB hCQ (fun _ k => α e + k * u) F'
        (fun v hv => hF'slots v (hCT hv)) ?_ (hlift _ ?_) ?_)
      · intro v _ j j' hjj
        have : (j : ℝ) + 1 ≤ j' := by exact_mod_cast hjj
        show α e + j * u + u ≤ α e + j' * u
        nlinarith
      · intro i hi j hj hlt
        obtain ⟨-, h1, h2⟩ := hord i hi j hj hlt
        obtain ⟨k, hk, hk1, hk2⟩ := hbin (phase (x - p) (j - i)) (by linarith [(hle i hi).1])
          (by linarith [(hle i hi).2])
        exact ⟨k, hk, ⟨hk1, hk2⟩, ⟨hk1, hk2⟩⟩
      · intro v hv f hf
        obtain ⟨hfG, hfH⟩ := hF'mem v f hf
        obtain ⟨h1, h2, h3⟩ := hslotv v (hCT hv) f hfG
        have h4 : phase (x - p) f < l v - u := by
          rcases lt_abs.mp h3 with h | h
          · have := hshort v (hCT hv); linarith
          · linarith
        exact hbin _ (by linarith [(hle v hv).1]) (by linarith [(hle v hv).2])
    · -- separated fan
      push Not at hshort
      obtain ⟨t₀, ht₀, ht₀l⟩ := hshort
      obtain ⟨tD, htD, hDmin⟩ := T.exists_min_image l ⟨t₀, ht₀⟩
      have hlD : l tD < π - 2 * u := lt_of_le_of_lt (hDmin t₀ ht₀) ht₀l
      have hlD0 : u < l tD := (hdat tD htD).2.2.2.2.2.2.1
      have hGx : n - 3 ≤ (G x).card := by rw [← hGcard]; exact hh
      have hxslot : ∀ f ∈ G x, u < phase (x - p) f ∧ phase (x - p) f < π - u ∧
          ∀ t ∈ T, u < |phase (x - p) f - l t| := by
        intro f hf
        obtain ⟨κ, hκ, hl, -⟩ := phase_lift hD ((hG x).1.1 f hf)
        have pm := phase_mem (x - p) f
        have hpx_l : p - x = (x - p) * (((-1 : ℝ) : ℂ) *
            Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) := by
          rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero]; push_cast; ring
        have far1 := (hG x).1.2.2 f hf _ (mem_pencil.mpr ⟨p, hp.1, hpx, rfl⟩)
        rw [far_iff_lifts hD hκ (by norm_num) hl hpx_l (by linarith) (by linarith), sub_zero,
          abs_of_nonneg pm.1] at far1
        refine ⟨far1.1, far1.2, fun t ht => ?_⟩
        obtain ⟨-, -, -, -, hτt, hlt, hlt1, -⟩ := hdat t ht
        have far2 := (hG x).1.2.2 f hf _ (mem_pencil.mpr ⟨t, (hTQ t ht).1, (hTQ t ht).2.2, rfl⟩)
        rw [far_iff_lifts hD hκ hτt.ne' hl hlt (by linarith [hlπ t ht]) (by linarith)] at far2
        exact far2.1
      have hsepx : ∀ f ∈ G x, ∀ g ∈ G x, f ≠ g → u ≤ |phase (x - p) f - phase (x - p) g| :=
        fun f hf g hg hfg => (phase_gap_of_far' hD ((hG x).1.1 f hf) ((hG x).1.1 g hg)
          ((hG x).1.2.1 f hf g hg hfg)).1.le
      have hneq : ∀ f ∈ G x, ∀ t ∈ T, phase (x - p) f ≠ l t := fun f hf t ht h => by
        have := (hxslot f hf).2.2 t ht; rw [h, sub_self, abs_zero] at this; linarith
      -- every site is near (`l ≥ π - u`) or far (`l ≤ l tD + u`)
      have hG0 : ∀ t ∈ T, π - u ≤ l t ∨ l t ≤ l tD + u := by
        intro t ht
        by_contra hc
        push Not at hc
        obtain ⟨hc1, hc2⟩ := hc
        have k1 := card_le_ceil ((G x).filter fun f => phase (x - p) f < l tD)
          (fun f => phase (x - p) f) hu (A := u) (B := l tD - u) (fun f hf => by
            obtain ⟨hfG, hfc⟩ := Finset.mem_filter.mp hf
            obtain ⟨h1, -, h3⟩ := hxslot f hfG
            have := h3 tD htD
            rw [abs_of_neg (by linarith)] at this
            exact ⟨h1.le, by linarith⟩)
          (fun f hf g hg hfg => hsepx f (Finset.mem_filter.mp hf).1 g
            (Finset.mem_filter.mp hg).1 hfg)
        have k2 := card_le_ceil ((G x).filter fun f => l tD < phase (x - p) f ∧
            phase (x - p) f < l t) (fun f => phase (x - p) f) hu (A := l tD + u) (B := l t - u)
          (fun f hf => by
            obtain ⟨hfG, hf1, hf2⟩ := Finset.mem_filter.mp hf
            obtain ⟨-, -, h3⟩ := hxslot f hfG
            have a1 := h3 tD htD
            have a2 := h3 t ht
            rw [abs_of_pos (by linarith)] at a1
            rw [abs_of_neg (by linarith)] at a2
            exact ⟨by linarith, by linarith⟩)
          (fun f hf g hg hfg => hsepx f (Finset.mem_filter.mp hf).1 g
            (Finset.mem_filter.mp hg).1 hfg)
        have k3 := card_le_ceil ((G x).filter fun f => l t < phase (x - p) f)
          (fun f => phase (x - p) f) hu (A := l t + u) (B := π - u) (fun f hf => by
            obtain ⟨hfG, hfc⟩ := Finset.mem_filter.mp hf
            obtain ⟨-, h2, h3⟩ := hxslot f hfG
            have a2 := h3 t ht
            rw [abs_of_pos (by linarith)] at a2
            exact ⟨by linarith, h2⟩)
          (fun f hf g hg hfg => hsepx f (Finset.mem_filter.mp hf).1 g
            (Finset.mem_filter.mp hg).1 hfg)
        have hcov : (G x).card ≤ ((G x).filter fun f => phase (x - p) f < l tD).card +
            ((G x).filter fun f => l tD < phase (x - p) f ∧ phase (x - p) f < l t).card +
            ((G x).filter fun f => l t < phase (x - p) f).card := by
          refine le_trans (Finset.card_le_card (t := ((G x).filter fun f =>
            phase (x - p) f < l tD) ∪ ((G x).filter fun f => l tD < phase (x - p) f ∧
            phase (x - p) f < l t) ∪ ((G x).filter fun f => l t < phase (x - p) f)) ?_)
            ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
          intro f hf
          simp only [Finset.mem_union, Finset.mem_filter]
          rcases lt_or_gt_of_ne (hneq f hf tD htD) with h | h
          · exact Or.inl (Or.inl ⟨hf, h⟩)
          · rcases lt_or_gt_of_ne (hneq f hf t ht) with h' | h'
            · exact Or.inl (Or.inr ⟨hf, h, h'⟩)
            · exact Or.inr ⟨hf, h'⟩
        have c1 := ceil_lt_add_one' (x := (l tD - u - u) / u) (by rw [lt_div_iff₀ hu]; linarith)
        have c2 := ceil_lt_add_one' (x := (l t - u - (l tD + u)) / u)
          (by rw [lt_div_iff₀ hu]; linarith)
        have c3 := ceil_lt_add_one' (x := (π - u - (l t + u)) / u)
          (by rw [lt_div_iff₀ hu]; linarith)
        have e1 : (l tD - u - u) / u * u = l tD - u - u := div_mul_cancel₀ _ hu.ne'
        have e2 : (l t - u - (l tD + u)) / u * u = l t - u - (l tD + u) :=
          div_mul_cancel₀ _ hu.ne'
        have e3 : (π - u - (l t + u)) / u * u = π - u - (l t + u) := div_mul_cancel₀ _ hu.ne'
        have hsum : (n : ℝ) - 3 ≤ ⌈(l tD - u - u) / u⌉₊ + ⌈(l t - u - (l tD + u)) / u⌉₊ +
            ⌈(π - u - (l t + u)) / u⌉₊ := by
          have h : n - 3 ≤ ⌈(l tD - u - u) / u⌉₊ + ⌈(l t - u - (l tD + u)) / u⌉₊ +
              ⌈(π - u - (l t + u)) / u⌉₊ := by omega
          rw [← hn3R]; exact_mod_cast h
        have m1 := mul_lt_mul_of_pos_right c1 hu
        have m2 := mul_lt_mul_of_pos_right c2 hu
        have m3 := mul_lt_mul_of_pos_right c3 hu
        have m0 := mul_le_mul_of_nonneg_right hsum hu.le
        nlinarith
      -- the gap: `d = ⌊(π - l tD) / u⌋₊`
      obtain ⟨d, hd_def⟩ : ∃ d : ℕ, d = ⌊(π - l tD) / u⌋₊ := ⟨_, rfl⟩
      have hβ2 : 2 < (π - l tD) / u := by rw [lt_div_iff₀ hu]; linarith
      have hβn : (π - l tD) / u < n - 1 := by rw [div_lt_iff₀ hu]; nlinarith
      have hd1 : (d : ℝ) ≤ (π - l tD) / u := by rw [hd_def]; exact Nat.floor_le (by linarith)
      have hd2 : (π - l tD) / u < d + 1 := by rw [hd_def]; exact Nat.lt_floor_add_one _
      have hd1' : (d : ℝ) * u ≤ π - l tD := by rwa [le_div_iff₀ hu] at hd1
      have hd2' : π - l tD < (d + 1) * u := by rwa [div_lt_iff₀ hu] at hd2
      have hd2n : 2 ≤ d := by rw [hd_def]; exact Nat.le_floor (by push_cast; linarith)
      have hdn : d + 2 ≤ n := by
        have h1 : (d : ℝ) + 1 < n := by linarith
        have h2 : d + 1 < n := by exact_mod_cast h1
        omega
      have hG1 : ∀ lam : ℝ, (∀ f ∈ G x, phase (x - p) f < lam - u) → ∀ t ∈ T,
          l t ≤ l tD + u → (d : ℝ) * u < lam - l t := by
        intro lam hlam t ht htf
        have k1 := card_le_ceil ((G x).filter fun f => phase (x - p) f < l tD)
          (fun f => phase (x - p) f) hu (A := u) (B := l tD - u) (fun f hf => by
            obtain ⟨hfG, hfc⟩ := Finset.mem_filter.mp hf
            obtain ⟨h1, -, h3⟩ := hxslot f hfG
            have := h3 tD htD
            rw [abs_of_neg (by linarith)] at this
            exact ⟨h1.le, by linarith⟩)
          (fun f hf g hg hfg => hsepx f (Finset.mem_filter.mp hf).1 g
            (Finset.mem_filter.mp hg).1 hfg)
        have k2 := card_le_ceil ((G x).filter fun f => ¬ phase (x - p) f < l tD)
          (fun f => phase (x - p) f) hu (A := l t + u) (B := lam - u)
          (fun f hf => by
            obtain ⟨hfG, hfc⟩ := Finset.mem_filter.mp hf
            obtain ⟨-, -, h3⟩ := hxslot f hfG
            have a1 := h3 tD htD
            have a2 := h3 t ht
            rw [abs_of_pos (lt_of_le_of_ne (not_lt.mp hfc)
              (Ne.symm (hneq f hfG tD htD)) |> sub_pos.mpr)] at a1
            have : l t < phase (x - p) f := by
              rcases lt_or_gt_of_ne (hneq f hfG t ht) with h | h
              · rw [abs_of_neg (by linarith)] at a2; linarith
              · exact h
            rw [abs_of_pos (by linarith)] at a2
            exact ⟨by linarith, hlam f hfG⟩)
          (fun f hf g hg hfg => hsepx f (Finset.mem_filter.mp hf).1 g
            (Finset.mem_filter.mp hg).1 hfg)
        have hsplit := Finset.card_filter_add_card_filter_not (s := G x)
          (fun f => phase (x - p) f < l tD)
        have hc1 : ⌈(l tD - u - u) / u⌉₊ ≤ n - 2 - d := by
          rw [Nat.ceil_le, div_le_iff₀ hu, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          push_cast; nlinarith
        have hc2 : d - 2 < ⌈(lam - u - (l t + u)) / u⌉₊ := by omega
        rw [Nat.lt_ceil, Nat.cast_sub hd2n, lt_div_iff₀ hu] at hc2
        push_cast at hc2
        nlinarith
      have hfar_hi : ∀ t ∈ T, l t ≤ l tD + u → l t < π - d * u := by
        intro t ht htf
        have := hG1 π (fun f hf => (hxslot f hf).2.1) t ht htf
        linarith
      have hfar_lo : ∀ t ∈ T, π - (d + 1) * u < l t := fun t ht => by
        linarith [hDmin t ht]
      have hnearfar : ∀ s ∈ T, π - u ≤ l s → ∀ t ∈ T, l t ≤ l tD + u →
          (d : ℝ) * u < l s - l t := by
        intro s hs hsn t ht htf
        refine hG1 (l s) (fun f hf => ?_) t ht htf
        obtain ⟨-, h2, h3⟩ := hxslot f hf
        have := h3 s hs
        rw [abs_of_neg (by linarith)] at this
        linarith
      have hfarnear : ∀ t ∈ T, ¬ π - u ≤ l t → l t ≤ l tD + u := fun t ht h =>
        (hG0 t ht).resolve_left h
      have hN0 : ((n - d - 2 : ℕ) : ℝ) = (n : ℝ) - d - 2 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      -- the class cap for a parameter `r`
      have hsepC : ∀ r : ℝ, 0 < r → r ≤ u → (∀ t ∈ C, u - r < α t) →
          (∀ t ∈ C, π - u ≤ l t → l t ≤ π - r) → ∑ v ∈ C, 2 ^ (F' v).card ≤ 2 ^ (n - 3) := by
        intro r hr0 hru hαr hnr
        obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℂ → ℕ → ℝ, ∀ v k, ℓ v k =
            if π - u ≤ l v ∨ k ≤ n - d - 2 then 2 * u - r + ((k : ℝ) - 1) * u
            else π - d * u + ((k : ℝ) - (n - d - 2 : ℕ) - 1) * u := ⟨_, fun _ _ => rfl⟩
        have hbinN : ∀ v k, π - u ≤ l v → ℓ v k = 2 * u - r + ((k : ℝ) - 1) * u :=
          fun v k h => by rw [hℓ, if_pos (Or.inl h)]
        have hbinL : ∀ v k, k ≤ n - d - 2 → ℓ v k = 2 * u - r + ((k : ℝ) - 1) * u :=
          fun v k h => by rw [hℓ, if_pos (Or.inr h)]
        have hbinU : ∀ v k, ¬ π - u ≤ l v → ¬ k ≤ n - d - 2 →
            ℓ v k = π - d * u + ((k : ℝ) - (n - d - 2 : ℕ) - 1) * u :=
          fun v k h h' => by rw [hℓ, if_neg (not_or.mpr ⟨h, h'⟩)]
        have fN : ∀ θ, 2 * u - r ≤ θ → θ < π - u - r → ∃ k ∈ Finset.Icc 1 (n - 3),
            2 * u - r + ((k : ℝ) - 1) * u ≤ θ ∧ θ < 2 * u - r + ((k : ℝ) - 1) * u + u := by
          intro θ h1 h2
          obtain ⟨k, hk, hk1, hk2⟩ := bin_of_Ico (A := 2 * u - r) (N := n - 3) hu h1 (by
            rw [hn3R]; nlinarith)
          exact ⟨k, hk, hk1, by linarith⟩
        have fL : ∀ θ, 2 * u - r ≤ θ → θ < π - d * u - r → ∃ k ∈ Finset.Icc 1 (n - 3),
            k ≤ n - d - 2 ∧ 2 * u - r + ((k : ℝ) - 1) * u ≤ θ ∧
            θ < 2 * u - r + ((k : ℝ) - 1) * u + u := by
          intro θ h1 h2
          obtain ⟨k, hk, hk1, hk2⟩ := bin_of_Ico (A := 2 * u - r) (N := n - d - 2) hu h1 (by
            rw [hN0]; nlinarith)
          obtain ⟨hk0, hkN⟩ := Finset.mem_Icc.mp hk
          exact ⟨k, Finset.mem_Icc.mpr ⟨hk0, by omega⟩, hkN, hk1, by linarith⟩
        have fU : ∀ θ, π - d * u ≤ θ → θ < π - u → ∃ k ∈ Finset.Icc 1 (n - 3),
            ¬ k ≤ n - d - 2 ∧ π - d * u + ((k : ℝ) - (n - d - 2 : ℕ) - 1) * u ≤ θ ∧
            θ < π - d * u + ((k : ℝ) - (n - d - 2 : ℕ) - 1) * u + u := by
          intro θ h1 h2
          obtain ⟨k, hk, hk1, hk2⟩ := bin_of_Ico (A := π - d * u) (N := d - 1) hu h1 (by
            rw [Nat.cast_sub (by omega)]; push_cast; nlinarith)
          obtain ⟨hk0, hkN⟩ := Finset.mem_Icc.mp hk
          refine ⟨n - d - 2 + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, ?_, ?_⟩ <;>
            push_cast <;> linarith
        have hlo : ∀ t ∈ C, 2 * u - r < α t + u := fun t ht => by linarith [hαr t ht]
        have hnear_lt : ∀ t ∈ T, π - u ≤ l t → l tD + u < l t := fun t ht h => by linarith
        refine site_bins_cap hn hD hB hCQ ℓ F' (fun v hv => hF'slots v (hCT hv)) ?_
          (hlift ℓ ?_) ?_
        · intro v hv j j' hjj
          have hj : (j : ℝ) + 1 ≤ j' := by exact_mod_cast hjj
          by_cases hv' : π - u ≤ l v
          · rw [hbinN v j hv', hbinN v j' hv']; nlinarith
          by_cases hj1 : j ≤ n - d - 2
          · rw [hbinL v j hj1]
            by_cases hj2 : j' ≤ n - d - 2
            · rw [hbinL v j' hj2]; nlinarith
            · rw [hbinU v j' hv' hj2]
              have : (j : ℝ) ≤ (n - d - 2 : ℕ) := by exact_mod_cast hj1
              have : ((n - d - 2 : ℕ) : ℝ) + 1 ≤ j' := by exact_mod_cast (show n - d - 2 + 1 ≤ j' by omega)
              rw [hN0] at *
              nlinarith
          · rw [hbinU v j hv' hj1, hbinU v j' hv' (by omega)]; nlinarith
        · intro i hi j hj hlt
          obtain ⟨hne, θ, hθ, -, h1, h2, h3, h4⟩ := hchd i (hCT hi) j (hCT hj) hlt
          have hH := hnoH i hi j hj hlt
          rw [hθ] at hH ⊢
          by_cases hi' : π - u ≤ l i
          · by_cases hj' : π - u ≤ l j
            · have hji : l j < l i := by
                rcases lt_or_gt_of_ne hne with h | h
                · have := (h3 h).1; linarith [hlπ j (hCT hj), (hdat j (hCT hj)).2.2.2.1]
                · exact h
              obtain ⟨k, hk, hk1, hk2⟩ := fN θ (by linarith [hlo i hi])
                (by linarith [(h4 hji).1, hnr i hi hi'])
              exact ⟨k, hk, by rw [hbinN i k hi']; exact ⟨hk1, hk2⟩,
                by rw [hbinN j k hj']; exact ⟨hk1, hk2⟩⟩
            · have hjf := hfarnear j (hCT hj) hj'
              have hji : l j < l i := by linarith [hnear_lt i (hCT hi) hi']
              have hg := hnearfar i (hCT hi) hi' j (hCT hj) hjf
              obtain ⟨k, hk, hkN, hk1, hk2⟩ := fL θ (by linarith [hlo i hi])
                (by linarith [(h4 hji).2, hnr i hi hi'])
              exact ⟨k, hk, by rw [hbinN i k hi']; exact ⟨hk1, hk2⟩,
                by rw [hbinL j k hkN]; exact ⟨hk1, hk2⟩⟩
          · have hif := hfarnear i (hCT hi) hi'
            by_cases hj' : π - u ≤ l j
            · have hij : l i < l j := by linarith [hnear_lt j (hCT hj) hj']
              have := (h3 hij).2
              exact absurd hH (not_lt.mpr (by linarith))
            · have hjf := hfarnear j (hCT hj) hj'
              rcases lt_or_gt_of_ne hne with h | h
              · obtain ⟨k, hk, hkN, hk1, hk2⟩ := fU θ
                  (by linarith [(h3 h).1, hfar_lo i (hCT hi)]) hH
                exact ⟨k, hk, by rw [hbinU i k hi' hkN]; exact ⟨hk1, hk2⟩,
                  by rw [hbinU j k hj' hkN]; exact ⟨hk1, hk2⟩⟩
              · obtain ⟨k, hk, hkN, hk1, hk2⟩ := fL θ (by linarith [hlo i hi])
                  (by linarith [(h4 h).1, hfar_hi i (hCT hi) hif])
                exact ⟨k, hk, by rw [hbinL i k hkN]; exact ⟨hk1, hk2⟩,
                  by rw [hbinL j k hkN]; exact ⟨hk1, hk2⟩⟩
        · intro v hv f hf
          obtain ⟨hfG, hfH⟩ := hF'mem v f hf
          obtain ⟨h1, h2, h3⟩ := hslotv v (hCT hv) f hfG
          by_cases hv' : π - u ≤ l v
          · have h4 : phase (x - p) f < l v - u := by
              rcases lt_abs.mp h3 with h | h
              · linarith
              · linarith
            obtain ⟨k, hk, hk1, hk2⟩ := fN (phase (x - p) f) (by linarith [hlo v hv])
              (by linarith [hnr v hv hv'])
            exact ⟨k, hk, by rw [hbinN v k hv']; exact hk1, by rw [hbinN v k hv']; exact hk2⟩
          · have hvf := hfarnear v (hCT hv) hv'
            rcases lt_abs.mp h3 with h | h
            · obtain ⟨k, hk, hkN, hk1, hk2⟩ := fU (phase (x - p) f)
                (by linarith [hfar_lo v (hCT hv)]) hfH
              exact ⟨k, hk, by rw [hbinU v k hv' hkN]; exact hk1,
                by rw [hbinU v k hv' hkN]; exact hk2⟩
            · obtain ⟨k, hk, hkN, hk1, hk2⟩ := fL (phase (x - p) f) (by linarith [hlo v hv])
                (by linarith [hfar_hi v (hCT hv) hvf])
              exact ⟨k, hk, by rw [hbinL v k hkN]; exact hk1, by rw [hbinL v k hkN]; exact hk2⟩
      -- choose the parameter
      by_cases hnear : ∃ s ∈ C, π - u ≤ l s
      · obtain ⟨s₀, hs₀, hs₀l⟩ := hnear
        obtain ⟨e, he, hemin⟩ := (C.filter fun s => π - u ≤ l s).exists_min_image α
          ⟨s₀, Finset.mem_filter.mpr ⟨hs₀, hs₀l⟩⟩
        obtain ⟨heC, hel⟩ := Finset.mem_filter.mp he
        have heT := hCT heC
        have hel2 := (hdat e heT).2.2.2.2.2.2.2
        refine hsepC (π - l e) (by linarith [hlπ e heT]) (by linarith) (fun t ht => ?_)
          (fun t ht htn => ?_)
        · by_cases htn : π - u ≤ l t
          · linarith [hemin t (Finset.mem_filter.mpr ⟨ht, htn⟩)]
          · have htf := hfarnear t (hCT ht) htn
            have hlt : α e < α t := by
              by_contra hc
              push Not at hc
              have hte : t ≠ e := fun h => htn (h ▸ hel)
              have hlt' : α t < α e := lt_of_le_of_ne hc (fun h => hte (hαinj t (hCT ht) e heT h))
              obtain ⟨-, θ, hθ, -, -, -, h3, -⟩ := hchd t (hCT ht) e heT hlt'
              have hH := hnoH t ht e heC hlt'
              rw [hθ] at hH
              have := (h3 (by linarith)).2
              linarith
            linarith
        · by_cases hte : t = e
          · rw [hte]; linarith
          · have hlt : α e < α t := lt_of_le_of_ne (hemin t (Finset.mem_filter.mpr ⟨ht, htn⟩))
              (fun h => hte (hαinj e heT t (hCT ht) h).symm)
            obtain ⟨hne, θ, hθ, -, -, h2, h3, -⟩ := hchd e heT t (hCT ht) hlt
            rcases lt_or_gt_of_ne hne with h | h
            · have := (h3 h).1; linarith [(hdat t (hCT ht)).2.2.2.1]
            · linarith
      · push Not at hnear
        exact hsepC u hu le_rfl (fun t ht => by linarith [(hdat t (hCT ht)).2.2.1])
          (fun t ht h => absurd h (not_le.mpr (hnear t ht)))
  -- assemble
  have hpt : ∀ v ∈ T, 2 ^ (G v).card ≤ (if Hs v ∨ Out v then 2 ^ (F' v).card else 0) +
      (if ¬ Out v then 2 ^ (F' v).card else 0) := by
    intro v hv
    have hsplit := Finset.card_filter_add_card_filter_not (s := G v)
      (fun f => phase (x - p) f < π - u)
    rw [← hF'] at hsplit
    have hk1 : ((G v).filter fun f => ¬ phase (x - p) f < π - u).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun f hf g hg => ?_
      obtain ⟨hfG, hf2⟩ := Finset.mem_filter.mp hf
      obtain ⟨hgG, hg2⟩ := Finset.mem_filter.mp hg
      by_contra hfg
      have := (phase_gap_of_far' hD ((hG v).1.1 f hfG) ((hG v).1.1 g hgG)
        ((hG v).1.2.1 f hfG g hgG hfg)).1
      have p1 := phase_mem (x - p) f
      have p2 := phase_mem (x - p) g
      have : |phase (x - p) f - phase (x - p) g| ≤ u :=
        abs_le.mpr ⟨by linarith [not_lt.mp hf2], by linarith [not_lt.mp hg2]⟩
      linarith
    by_cases hs : Hs v
    · have ho := hHsOut v hv hs
      rw [if_pos (Or.inl hs), if_pos ho]
      have : (G v).card ≤ (F' v).card + 1 := by omega
      calc 2 ^ (G v).card ≤ 2 ^ ((F' v).card + 1) := Nat.pow_le_pow_right (by norm_num) this
        _ = _ := by rw [pow_succ]; ring
    · have hk0 : ((G v).filter fun f => ¬ phase (x - p) f < π - u).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro f hf hc
        exact hs ((hHs v).mpr ⟨f, hf, not_lt.mp hc⟩)
      have hc : (G v).card = (F' v).card := by omega
      rw [hc]
      by_cases ho : Out v
      · rw [if_pos (Or.inr ho), if_neg (not_not.mpr ho)]; omega
      · rw [if_neg (by tauto), if_pos ho]; omega
  have hA := hclass (T.filter fun v => Hs v ∨ Out v) (Finset.filter_subset _ _) noHA
  have hBc := hclass (T.filter fun v => ¬ Out v) (Finset.filter_subset _ _) noHB
  calc ∑ v ∈ T, 2 ^ siteSlotCount n Q v = ∑ v ∈ T, 2 ^ (G v).card :=
        Finset.sum_congr rfl fun v _ => by rw [hGcard]
    _ ≤ ∑ v ∈ T, ((if Hs v ∨ Out v then 2 ^ (F' v).card else 0) +
        (if ¬ Out v then 2 ^ (F' v).card else 0)) := Finset.sum_le_sum hpt
    _ = ∑ v ∈ T.filter (fun v => Hs v ∨ Out v), 2 ^ (F' v).card +
        ∑ v ∈ T.filter (fun v => ¬ Out v), 2 ^ (F' v).card := by
        rw [Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_filter]
    _ ≤ 2 ^ (n - 3) + 2 ^ (n - 3) := Nat.add_le_add hA hBc
    _ = 2 * 2 ^ (n - 3) := by ring

/-! ### Main results -/

/-- **`A2_POLAR_ENDPOINT_HIGH`.** For every `n ≥ 4`, a sharp site `p` and a polar endpoint `x`
of `p` with slot count at least `n - 3` leave weight at most `2 * 2 ^ (n - 3)` on the other
sites. Reflection by complex conjugation puts the other sites after `x`. -/
theorem polarEndpointHighProp (n : ℕ) (hn : 4 ≤ n) : PolarEndpointHighProp n := by
  intro Q hB p x hp hx hxp hnint hh
  have hn3 : 3 ≤ n := by omega
  have hpx : p ≠ x := Ne.symm hxp
  have hset : (Q.erase p).erase x = Q \ {p, x} := by
    ext v
    simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [hset, sum_sdiff_polar hn3 hB hp.1 hx hpx]
  by_cases hbef : polarBefore Q p x = ∅
  · rw [hbef, Finset.sum_empty, zero_add]
    exact endpoint_core hn hB hp hx hpx hh
  · have haft : polarAfter Q p x = ∅ := by
      by_contra hne
      obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hbef
      obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      exact hnint ⟨w, (mem_polarBefore.mp hw).1, z, (mem_polarAfter.mp hz).1,
        (mem_polarBefore.mp hw).2.2.2, (mem_polarAfter.mp hz).2.2.2⟩
    rw [haft, Finset.sum_empty, add_zero]
    set σ := starRingEnd ℂ with hσ
    have hB' := strictAngleBound_conj hB
    have hp' : isSharp n (Q.image σ) (σ p) :=
      ⟨Finset.mem_image_of_mem _ hp.1, by rw [siteSlotCount_conj hn3]; exact hp.2⟩
    have hx' : σ x ∈ Q.image σ := Finset.mem_image_of_mem _ hx
    have hpx' : σ p ≠ σ x := fun h => hpx (conj_injective h)
    have hh' : n - 3 ≤ siteSlotCount n (Q.image σ) (σ x) := by
      rw [siteSlotCount_conj hn3]; exact hh
    have h := endpoint_core hn hB' hp' hx' hpx' hh'
    rw [polarAfter_conj, sum_conj hn3] at h
    exact h

/-- **Sharp plus high.** For `n ≥ 4`, a sharp site and any other site with slot count at least
`n - 3` force `W(Q) ≤ 5 * 2 ^ (n - 3)`. -/
theorem siteWeight_le_of_sharp_and_high {n : ℕ} (hn : 4 ≤ n) {Q : Finset ℂ}
    (hB : Crossing.StrictAngleBound (π / n) Q) {p y : ℂ} (hp : isSharp n Q p) (hy : y ∈ Q)
    (hyp : y ≠ p) (hyh : n - 3 ≤ siteSlotCount n Q y) : siteWeight n Q ≤ 5 * 2 ^ (n - 3) :=
  siteWeight_le_of_sharp_and_high_of_endpoint hn (polarEndpointHighProp n hn) hB hp hy hyp hyh

/-- **One-sharp cap up to seven points.** For `n ≥ 4`, a valid set with at most seven points
and a sharp site has `W(Q) ≤ 5 * 2 ^ (n - 3)`. -/
theorem siteWeight_card_le_seven_of_sharp {n : ℕ} (hn : 4 ≤ n) {Q : Finset ℂ} (hQ : Q.card ≤ 7)
    (hB : Crossing.StrictAngleBound (π / n) Q) {p : ℂ} (hp : isSharp n Q p) :
    siteWeight n Q ≤ 5 * 2 ^ (n - 3) :=
  siteWeight_card_le_seven_of_sharp_of_endpoint hn (polarEndpointHighProp n hn) hQ hB hp

/-- **Six-site cap, conditional only on the angle-sum step.** For `n ≥ 4`, given
`SixFiveHighExclusion n`, every valid six-point set has `W(Q) ≤ 5 * 2 ^ (n - 3)`. -/
theorem siteWeight_card_six_of_exclusion_uncond {n : ℕ} (hn : 4 ≤ n)
    (hX : SixFiveHighExclusion n) {Q : Finset ℂ} (hQ : Q.card = 6)
    (hB : Crossing.StrictAngleBound (π / n) Q) : siteWeight n Q ≤ 5 * 2 ^ (n - 3) :=
  siteWeight_card_six_of_props hn hX (polarEndpointHighProp n hn) hQ hB

end SiteWeight

end Erdos504
