import Erdos504.SiteWeightPacking

/-!
# Two sharp sites: reduction of the `5 * 2 ^ (n - 3)` cap to wedge clearance (axis A2 bridge)

* `angle_le_of_isSharp`: at a sharp site of a valid set, two pencil lines make an angle at most
  `π / n`;
* `far_apex_of_two_sharp`: for `n ≥ 4`, a third site sees two sharp sites under an angle in
  `(π / n, π - π / n)`;
* `pencilSlotCount_union_eq_of_clear`: directions that every slot already clears do not change
  the slot count;
* `two_sharp_cap_of_clear`, `two_sharp_cap_of_apex`: the cap `W(Q) ≤ 5 * 2 ^ (n - 3)` from
  `fixed_pencil_packing`, given the clearance of the residual chords and slots against the two
  lines from one residual site to the sharp sites;
* `two_sharp_cap`: the unconditional cap for `n ≥ 4`. The clearance comes from an oriented
  layer of lifts relative to the base direction `q - p`: residual sites lie on one side of the
  base, their base angles are nested, and every residual chord and slot lies in the window of
  the site with the least base angle;
* `exists_sharp_wedge`, `angle_lt_of_isSharp`: for `n ≥ 4` the pencil lines at a sharp site lie
  in a closed wedge of width `π / n`, and two of them make an angle strictly below `π / n`;
* `inherited_cap_of_windows`: the cap `∑ v ∈ C, 2 ^ a_v(Q) ≤ 2 ^ (n - 3)` for a set of sites
  whose pencils have an anchor line, a line in the window `(u, 2u)` and a line above `π - u`,
  and whose chords have phase in `[2u, π - u]` (`u = π / n`), by the sign-word count `kraft`.
-/

open scoped Real

namespace Erdos504

namespace SiteWeight

/-- A pencil extended by directions that every slot already clears keeps its slot count. -/
theorem pencilSlotCount_union_eq_of_clear {n : ℕ} (hn : 3 ≤ n) {D₁ D : Finset ℂ}
    (h : ∀ t : ℂ, (∀ e ∈ D₁, projectiveFar (π / n) t e) →
      ∀ d ∈ D, projectiveFar (π / n) t d) :
    pencilSlotCount n (D₁ ∪ D) = pencilSlotCount n D₁ := by
  apply le_antisymm (pencilSlotCount_anti hn Finset.subset_union_left)
  obtain ⟨F, hF, hcard⟩ := exists_pencilSlots_card_eq hn D₁
  rw [← hcard]
  refine card_le_pencilSlotCount hn ⟨hF.1, hF.2.1, ?_⟩
  intro t ht d hd
  rcases Finset.mem_union.mp hd with hd | hd
  · exact hF.2.2 t ht d hd
  · exact h t (hF.2.2 t ht) d hd

/-- At a sharp site of a valid set, two pencil lines make an angle at most `π / n`. -/
theorem angle_le_of_isSharp {n : ℕ} (hn : 3 ≤ n) {Q : Finset ℂ}
    (hB : Crossing.StrictAngleBound (π / n) Q) {v x y : ℂ}
    (hv : isSharp n Q v) (hx : x ∈ Q) (hy : y ∈ Q) (hxv : x ≠ v) (hyv : y ≠ v) (hxy : x ≠ y) :
    EuclideanGeometry.angle y v x ≤ π / n := by
  have hang := hB y hy v hv.1 x hx hyv hxv (Ne.symm hxy)
  by_contra hcon
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
    Complex.angle_eq_abs_arg (sub_ne_zero.mpr hyv) (sub_ne_zero.mpr hxv)] at hang hcon
  exact not_far_of_isSharp hn hv hx hy hxv hyv ⟨not_le.mp hcon, hang⟩

/-- For `n ≥ 4`, a third site sees two sharp sites under an angle in `(π / n, π - π / n)`. -/
theorem far_apex_of_two_sharp {n : ℕ} (hn : 4 ≤ n) {Q : Finset ℂ}
    (hB : Crossing.StrictAngleBound (π / n) Q) {p q x : ℂ} (hpq : p ≠ q)
    (hp : isSharp n Q p) (hq : isSharp n Q q) (hx : x ∈ Q) (hxp : x ≠ p) (hxq : x ≠ q) :
    projectiveFar (π / n) (q - x) (p - x) := by
  have hn3 : 3 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hu : (0 : ℝ) < π / n := by positivity
  have h4 : 4 * (π / n) ≤ π := by
    have h := mul_le_mul_of_nonneg_right hn4 hu.le
    have e : (n : ℝ) * (π / n) = π := by field_simp
    rwa [e] at h
  have hsum : EuclideanGeometry.angle q x p + EuclideanGeometry.angle x p q +
      EuclideanGeometry.angle p q x = π :=
    EuclideanGeometry.angle_add_angle_add_angle_eq_pi p hxq
  have h1 := angle_le_of_isSharp hn3 hB hp hq.1 hx hpq.symm hxp hxq.symm
  have h2 := angle_le_of_isSharp hn3 hB hq hx hp.1 hxq hpq hxp
  have h3 := hB q hq.1 x hx p hp.1 hxq.symm hxp.symm hpq.symm
  have e : EuclideanGeometry.angle q x p = |Complex.arg ((q - x) / (p - x))| := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
      Complex.angle_eq_abs_arg (sub_ne_zero.mpr hxq.symm) (sub_ne_zero.mpr hxp.symm)]
  rw [e] at hsum h3
  exact ⟨by linarith, h3⟩

/-- **Two-sharp cap from a clearing pencil.** Let `p`, `q` be sharp sites of a valid `Q` and `D`
a pencil with two far lines. If every chord of the residual sites is far from `D` and every
direction far from the pencil at a residual site is far from `D`, then
`W(Q) ≤ 5 * 2 ^ (n - 3)`. -/
theorem two_sharp_cap_of_clear {n : ℕ} (hn : 3 ≤ n) {Q D : Finset ℂ}
    (hB : Crossing.StrictAngleBound (π / n) Q) {p q d₁ d₂ : ℂ} (hpq : p ≠ q)
    (hp : isSharp n Q p) (hq : isSharp n Q q)
    (h₁ : d₁ ∈ D) (h₂ : d₂ ∈ D) (hfar : projectiveFar (π / n) d₂ d₁)
    (hchord : ∀ x ∈ (Q.erase p).erase q, ∀ y ∈ (Q.erase p).erase q, x ≠ y →
      ∀ d ∈ D, projectiveFar (π / n) (y - x) d)
    (hslot : ∀ y ∈ (Q.erase p).erase q, ∀ t : ℂ,
      (∀ e ∈ pencil Q y, projectiveFar (π / n) t e) → ∀ d ∈ D, projectiveFar (π / n) t d) :
    siteWeight n Q ≤ 5 * 2 ^ (n - 3) := by
  have hcard : 2 ≤ Q.card := by
    have hsub : ({p, q} : Finset ℂ) ⊆ Q := by
      intro z hz
      rcases Finset.mem_insert.mp hz with hz | hz
      · rw [hz]; exact hp.1
      · rw [Finset.mem_singleton.mp hz]; exact hq.1
    have h := Finset.card_le_card hsub
    rwa [Finset.card_pair hpq] at h
  have hEQ : (Q.erase p).erase q ⊆ Q := fun z hz =>
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
  have hpack := fixed_pencil_packing hn hB hEQ ⟨d₁, h₁⟩ hchord
  apply two_sharp_cap_of_rest hn hpq hp hq
  calc ∑ v ∈ (Q.erase p).erase q, 2 ^ siteSlotCount n Q v
      = ∑ v ∈ (Q.erase p).erase q, 2 ^ pencilSlotCount n (pencil Q v ∪ D) :=
        Finset.sum_congr rfl fun v hv => by
          rw [pencilSlotCount_union_eq_of_clear hn (hslot v hv)]
          unfold siteSlotCount
          rw [if_pos hcard]
    _ ≤ 2 ^ pencilSlotCount n D := hpack
    _ ≤ 2 ^ (n - 3) :=
        Nat.pow_le_pow_right (by norm_num) (pencilSlotCount_le_sub_three hn h₁ h₂ hfar)

/-- **Two-sharp cap from apex clearance.** For `n ≥ 4` and sharp sites `p`, `q` of a valid `Q`,
`W(Q) ≤ 5 * 2 ^ (n - 3)` as soon as some residual site `x₀` has both lines `x₀p`, `x₀q` cleared
by every residual chord and by every direction far from the pencil at a residual site. -/
theorem two_sharp_cap_of_apex {n : ℕ} (hn : 4 ≤ n) {Q : Finset ℂ}
    (hB : Crossing.StrictAngleBound (π / n) Q) {p q : ℂ} (hpq : p ≠ q)
    (hp : isSharp n Q p) (hq : isSharp n Q q)
    (hapex : ((Q.erase p).erase q).Nonempty → ∃ x₀ ∈ (Q.erase p).erase q,
      (∀ x ∈ (Q.erase p).erase q, ∀ y ∈ (Q.erase p).erase q, x ≠ y →
        projectiveFar (π / n) (y - x) (p - x₀) ∧ projectiveFar (π / n) (y - x) (q - x₀)) ∧
      (∀ y ∈ (Q.erase p).erase q, ∀ t : ℂ, (∀ e ∈ pencil Q y, projectiveFar (π / n) t e) →
        projectiveFar (π / n) t (p - x₀) ∧ projectiveFar (π / n) t (q - x₀))) :
    siteWeight n Q ≤ 5 * 2 ^ (n - 3) := by
  have hn3 : 3 ≤ n := by omega
  rcases Finset.eq_empty_or_nonempty ((Q.erase p).erase q) with hE | hE
  · apply two_sharp_cap_of_rest hn3 hpq hp hq
    rw [hE, Finset.sum_empty]
    exact Nat.zero_le _
  · obtain ⟨x₀, hx₀, hch, hsl⟩ := hapex hE
    have hx₀q := (Finset.mem_erase.mp hx₀).1
    have hx₀' := Finset.mem_erase.mp (Finset.mem_erase.mp hx₀).2
    refine two_sharp_cap_of_clear hn3 (D := {p - x₀, q - x₀}) hB hpq hp hq
      (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      (far_apex_of_two_sharp hn hB hpq hp hq hx₀'.2 hx₀'.1 hx₀q) ?_ ?_
    · intro x hx y hy hxy d hd
      rcases Finset.mem_insert.mp hd with hd | hd
      · rw [hd]; exact (hch x hx y hy hxy).1
      · rw [Finset.mem_singleton.mp hd]; exact (hch x hx y hy hxy).2
    · intro y hy t ht d hd
      rcases Finset.mem_insert.mp hd with hd | hd
      · rw [hd]; exact (hsl y hy t ht).1
      · rw [Finset.mem_singleton.mp hd]; exact (hsl y hy t ht).2

/-! ## Oriented layer: lifts of directions relative to a base direction `d`

A direction `z` has lift `θ` with signed radius `r` when `z = d * (r * exp (θ * I))`. -/

private lemma exp_add_pi (ψ : ℝ) :
    Complex.exp (((ψ + π : ℝ) : ℂ) * Complex.I) = -Complex.exp ((ψ : ℂ) * Complex.I) := by
  rw [show ((ψ + π : ℝ) : ℂ) * Complex.I = ψ * Complex.I + π * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]

private lemma exp_sub_pi (ψ : ℝ) :
    Complex.exp (((ψ - π : ℝ) : ℂ) * Complex.I) = -Complex.exp ((ψ : ℂ) * Complex.I) := by
  rw [show ((ψ - π : ℝ) : ℂ) * Complex.I = ψ * Complex.I - π * Complex.I by push_cast; ring,
    Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]

private lemma arg_exp_of_mem {ψ : ℝ} (h1 : -π < ψ) (h2 : ψ ≤ π) :
    Complex.arg (Complex.exp ((ψ : ℂ) * Complex.I)) = ψ := by
  rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
  exact ⟨h1, by linarith⟩

/-- `|arg|` of a nonzero real multiple of a unit vector. -/
private lemma abs_arg_lift {c ψ : ℝ} (hc : c ≠ 0) (h1 : -π ≤ ψ) (h2 : ψ ≤ π) :
    |Complex.arg ((c : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I))| =
      if 0 < c then |ψ| else π - |ψ| := by
  have hpi := Real.pi_pos
  split_ifs with hpos
  · rw [Complex.arg_real_mul _ hpos]
    rcases eq_or_lt_of_le h1 with h | h
    · subst h
      rw [Complex.arg_exp_mul_I, toIocMod_apply_left, abs_neg, abs_of_pos hpi,
        abs_of_pos (by linarith)]
      ring
    · rw [arg_exp_of_mem h h2]
  · have hneg : 0 < -c := by
      have := lt_of_le_of_ne (not_lt.mp hpos) hc
      linarith
    rcases lt_or_ge 0 ψ with hψ | hψ
    · have e : (c : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) =
          ((-c : ℝ) : ℂ) * Complex.exp (((ψ - π : ℝ) : ℂ) * Complex.I) := by
        rw [exp_sub_pi]; push_cast; ring
      rw [e, Complex.arg_real_mul _ hneg, arg_exp_of_mem (by linarith) (by linarith),
        abs_of_nonpos (by linarith), abs_of_pos hψ]
      ring
    · have e : (c : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) =
          ((-c : ℝ) : ℂ) * Complex.exp (((ψ + π : ℝ) : ℂ) * Complex.I) := by
        rw [exp_add_pi]; push_cast; ring
      rw [e, Complex.arg_real_mul _ hneg, arg_exp_of_mem (by linarith) (by linarith),
        abs_of_nonneg (by linarith), abs_of_nonpos hψ]
      ring

private lemma lift_ne_zero {d z : ℂ} {r θ : ℝ} (hd : d ≠ 0) (hr : r ≠ 0)
    (hz : z = d * (r * Complex.exp ((θ : ℂ) * Complex.I))) : z ≠ 0 := by
  rw [hz]
  exact mul_ne_zero hd (mul_ne_zero (by exact_mod_cast hr) (Complex.exp_ne_zero _))

private lemma lift_neg {d z : ℂ} {r θ : ℝ}
    (hz : z = d * (r * Complex.exp ((θ : ℂ) * Complex.I))) :
    -z = d * (((-r : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  rw [hz]; push_cast; ring

private lemma lift_div {d z t : ℂ} {r s θ φ : ℝ} (hd : d ≠ 0) (hs : s ≠ 0)
    (hz : z = d * (r * Complex.exp ((θ : ℂ) * Complex.I)))
    (ht : t = d * (s * Complex.exp ((φ : ℂ) * Complex.I))) :
    z / t = ((r / s : ℝ) : ℂ) * Complex.exp (((θ - φ : ℝ) : ℂ) * Complex.I) := by
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  have he := Complex.exp_ne_zero ((φ : ℂ) * Complex.I)
  rw [show ((θ - φ : ℝ) : ℂ) * Complex.I = θ * Complex.I - φ * Complex.I by push_cast; ring,
    Complex.exp_sub, hz, ht]
  push_cast
  field_simp

private lemma abs_arg_div_lifts {d z t : ℂ} {r s θ φ : ℝ} (hd : d ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hz : z = d * (r * Complex.exp ((θ : ℂ) * Complex.I)))
    (ht : t = d * (s * Complex.exp ((φ : ℂ) * Complex.I)))
    (h1 : -π ≤ θ - φ) (h2 : θ - φ ≤ π) :
    |Complex.arg (z / t)| = if 0 < r / s then |θ - φ| else π - |θ - φ| := by
  rw [lift_div hd hs hz ht, abs_arg_lift (div_ne_zero hr hs) h1 h2]

/-- Farness of two lines read off from their lifts. -/
private lemma far_iff_lifts {u : ℝ} {d z t : ℂ} {r s θ φ : ℝ} (hd : d ≠ 0) (hr : r ≠ 0)
    (hs : s ≠ 0) (hz : z = d * (r * Complex.exp ((θ : ℂ) * Complex.I)))
    (ht : t = d * (s * Complex.exp ((φ : ℂ) * Complex.I)))
    (h1 : -π ≤ θ - φ) (h2 : θ - φ ≤ π) :
    projectiveFar u z t ↔ u < |θ - φ| ∧ |θ - φ| < π - u := by
  unfold projectiveFar
  rw [abs_arg_div_lifts hd hr hs hz ht h1 h2]
  split_ifs
  · rfl
  · constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

private lemma angle_eq_abs_arg_div {a v b : ℂ} (ha : a ≠ v) (hb : b ≠ v) :
    EuclideanGeometry.angle a v b = |Complex.arg ((a - v) / (b - v))| := by
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
    Complex.angle_eq_abs_arg (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb)]

private lemma polar {d : ℂ} (hd : d ≠ 0) (z : ℂ) :
    z = d * ((‖z / d‖ : ℝ) * Complex.exp ((Complex.arg (z / d) : ℂ) * Complex.I)) := by
  rw [Complex.norm_mul_exp_arg_mul_I]
  field_simp

/-- Sine transfer in the triangle `v`, `x`, `y`: the side of the chord `y - x` relative to the
rays from `v`. -/
private lemma sin_transfer {d v x y : ℂ} {r s τ a b θ : ℝ} (hd : d ≠ 0) (hr : 0 < r)
    (hs : 0 < s) (hx : x - v = d * (r * Complex.exp ((a : ℂ) * Complex.I)))
    (hy : y - v = d * (s * Complex.exp ((b : ℂ) * Complex.I)))
    (hyx : y - x = d * (τ * Complex.exp ((θ : ℂ) * Complex.I))) :
    τ / r * Real.sin (θ - a) = s / r * Real.sin (b - a) ∧
      τ / s * Real.sin (θ - b) = r / s * Real.sin (b - a) := by
  have hxv := lift_ne_zero hd hr.ne' hx
  have hyv := lift_ne_zero hd hs.ne' hy
  constructor
  · have e3 : (y - x) / (x - v) = (y - v) / (x - v) - 1 := by field_simp; ring
    have h := congrArg Complex.im e3
    rw [lift_div hd hr.ne' hyx hx, lift_div hd hr.ne' hy hx, Complex.sub_im, Complex.one_im,
      sub_zero, Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im,
      Complex.exp_ofReal_mul_I_im] at h
    exact h
  · have e3 : (y - x) / (y - v) = 1 - (x - v) / (y - v) := by field_simp; ring
    have h := congrArg Complex.im e3
    rw [lift_div hd hs.ne' hyx hy, lift_div hd hs.ne' hx hy, Complex.sub_im, Complex.one_im,
      zero_sub, Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im,
      Complex.exp_ofReal_mul_I_im, ← neg_sub b a, Real.sin_neg] at h
    linarith

/-- A line with lift strictly inside the window `(a₀ + u, g₀ - u)` is far from the lines with
lifts `a₀` and `g₀`. -/
private lemma far_of_window {u : ℝ} {d t z₁ z₂ : ℂ} {κ r₁ r₂ φ a₀ g₀ : ℝ} (hd : d ≠ 0)
    (hκ : κ ≠ 0) (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (ht : t = d * (κ * Complex.exp ((φ : ℂ) * Complex.I)))
    (h₁ : z₁ = d * (r₁ * Complex.exp ((a₀ : ℂ) * Complex.I)))
    (h₂ : z₂ = d * (r₂ * Complex.exp ((g₀ : ℂ) * Complex.I)))
    (ha₀ : 0 < a₀) (hg₀ : g₀ < π) (hlo : a₀ + u < φ) (hhi : φ < g₀ - u) (hu : 0 < u) :
    projectiveFar u t z₁ ∧ projectiveFar u t z₂ := by
  constructor
  · rw [far_iff_lifts hd hκ hr₁ ht h₁ (by linarith) (by linarith), abs_of_pos (by linarith)]
    constructor <;> linarith
  · rw [far_iff_lifts hd hκ hr₂ ht h₂ (by linarith) (by linarith), abs_of_neg (by linarith)]
    constructor <;> linarith


/-- **Nested triangles.** Sites `x`, `y` above the base `pq` with small base angles and
`a x < a y`: the base angle at `q` is also larger for `y`, and the chord `y - x` has a lift
strictly inside `(a x + u, g x - u)`. -/
private lemma chord_window {u : ℝ} {d p q x y : ℂ} {ρx σx ρy σy ax gx ay gy : ℝ}
    (hd : d ≠ 0) (h2u : 2 * u < π)
    (hρx : 0 < ρx) (hσx : 0 < σx) (hρy : 0 < ρy) (hσy : 0 < σy)
    (hxp : x - p = d * (ρx * Complex.exp ((ax : ℂ) * Complex.I)))
    (hxq : x - q = d * (σx * Complex.exp ((gx : ℂ) * Complex.I)))
    (hyp : y - p = d * (ρy * Complex.exp ((ay : ℂ) * Complex.I)))
    (hyq : y - q = d * (σy * Complex.exp ((gy : ℂ) * Complex.I)))
    (hax : 0 < ax) (hgx : gx < π) (hgy0 : 0 < gy) (hgy : gy < π) (hay : ay ≤ u)
    (hgxu : π - u ≤ gx)
    (hlt : ax < ay) (hxy : x ≠ y)
    (hpxy : EuclideanGeometry.angle p x y < π - u)
    (hqxy : EuclideanGeometry.angle q x y < π - u)
    (hpyx : EuclideanGeometry.angle p y x < π - u) :
    gy < gx ∧ ∃ τ θ : ℝ, 0 < τ ∧ y - x = d * (τ * Complex.exp ((θ : ℂ) * Complex.I)) ∧
      ax + u < θ ∧ θ < gx - u := by
  have hyx0 : (y - x) / d ≠ 0 := div_ne_zero (sub_ne_zero.mpr hxy.symm) hd
  obtain ⟨τ, θ, hτ, hθ1, hθ2, hyx⟩ : ∃ τ θ : ℝ, 0 < τ ∧ -π < θ ∧ θ ≤ π ∧
      y - x = d * (τ * Complex.exp ((θ : ℂ) * Complex.I)) :=
    ⟨_, _, norm_pos_iff.mpr hyx0, Complex.neg_pi_lt_arg _, Complex.arg_le_pi _, polar hd _⟩
  have hpx : p ≠ x := fun h => by
    rw [h, sub_self] at hxp; exact lift_ne_zero hd hρx.ne' hxp rfl
  have hqx : q ≠ x := fun h => by
    rw [h, sub_self] at hxq; exact lift_ne_zero hd hσx.ne' hxq rfl
  have hpy : p ≠ y := fun h => by
    rw [h, sub_self] at hyp; exact lift_ne_zero hd hρy.ne' hyp rfl
  -- lifts of the reversed vectors
  have hpx' := lift_neg hxp
  have hqx' := lift_neg hxq
  have hpy' := lift_neg hyp
  have hxy' := lift_neg hyx
  rw [neg_sub] at hpx' hqx' hpy' hxy'
  obtain ⟨hs1, hs3⟩ := sin_transfer hd hρx hρy hxp hyp hyx
  obtain ⟨hs2, -⟩ := sin_transfer hd hσx hσy hxq hyq hyx
  have hsin_a : 0 < Real.sin (ay - ax) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hS1 : 0 < Real.sin (θ - ax) := by
    by_contra hc
    nlinarith [mul_nonneg (div_pos hτ hρx).le (neg_nonneg.mpr (not_lt.mp hc)),
      mul_pos (div_pos hρy hρx) hsin_a]
  have hS3 : 0 < Real.sin (θ - ay) := by
    by_contra hc
    nlinarith [mul_nonneg (div_pos hτ hρy).le (neg_nonneg.mpr (not_lt.mp hc)),
      mul_pos (div_pos hρx hρy) hsin_a]
  rw [angle_eq_abs_arg_div hpx hxy.symm] at hpxy
  rw [angle_eq_abs_arg_div hqx hxy.symm] at hqxy
  rw [angle_eq_abs_arg_div hpy hxy] at hpyx
  rcases lt_or_ge gy gx with hg | hg
  · -- nested case
    have hsin_g : Real.sin (gy - gx) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
    have hS2 : Real.sin (θ - gx) < 0 := by
      by_contra hc
      nlinarith [mul_nonneg (div_pos hτ hσx).le (not_lt.mp hc),
        mul_pos (div_pos hσy hσx) (neg_pos.mpr hsin_g)]
    have hθg : θ < gx := by
      by_contra hc
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := θ - gx) (by linarith) (by linarith)
      linarith
    have hθg' : gx - π < θ := by
      by_contra hc
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := θ - gx + 2 * π) (by linarith)
        (by linarith)
      rw [Real.sin_add_two_pi] at this
      linarith
    have hθa : ax < θ := by
      by_contra hc
      have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := θ - ax) (by linarith) (by linarith)
      linarith
    refine ⟨hg, τ, θ, hτ, hyx, ?_, ?_⟩
    · rw [abs_arg_div_lifts hd (neg_ne_zero.mpr hρx.ne') hτ.ne' hpx' hyx (by linarith)
        (by linarith), if_neg (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hτ.le)),
        abs_of_neg (by linarith)] at hpxy
      linarith
    · rw [abs_arg_div_lifts hd (neg_ne_zero.mpr hσx.ne') hτ.ne' hqx' hyx (by linarith)
        (by linarith), if_neg (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hτ.le)),
        abs_of_pos (by linarith)] at hqxy
      linarith
  · -- crossing case: impossible
    exfalso
    have hsin_g : 0 ≤ Real.sin (gy - gx) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hS2 : 0 ≤ Real.sin (θ - gx) := by
      by_contra hc
      nlinarith [mul_pos (div_pos hτ hσx) (neg_pos.mpr (not_le.mp hc)),
        mul_nonneg (div_pos hσy hσx).le hsin_g]
    rcases le_or_gt gx θ with hθg | hθg
    · rw [abs_arg_div_lifts hd (neg_ne_zero.mpr hσx.ne') hτ.ne' hqx' hyx (by linarith)
        (by linarith), if_neg (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hτ.le)),
        abs_of_nonpos (by linarith)] at hqxy
      linarith
    · have hθg' : θ ≤ gx - π := by
        by_contra hc
        have := Real.sin_neg_of_neg_of_neg_pi_lt (x := θ - gx) (by linarith) (by linarith)
        linarith
      have hθa : θ < ay - π := by
        by_contra hc
        have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := θ - ay) (by linarith)
          (by linarith)
        linarith
      have hxy'' : x - y = d * (τ * Complex.exp (((θ + π : ℝ) : ℂ) * Complex.I)) := by
        rw [hxy', exp_add_pi]; push_cast; ring
      rw [abs_arg_div_lifts hd (neg_ne_zero.mpr hρy.ne') hτ.ne' hpy' hxy'' (by linarith)
        (by linarith), if_neg (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hτ.le)),
        abs_of_pos (by linarith)] at hpyx
      linarith

/-- Every nonzero direction has a line lift in `(0, π]` relative to `d`. -/
private lemma line_lift_pos {d t : ℂ} (hd : d ≠ 0) (ht0 : t ≠ 0) :
    ∃ κ φ : ℝ, κ ≠ 0 ∧ 0 < φ ∧ φ ≤ π ∧ t = d * (κ * Complex.exp ((φ : ℂ) * Complex.I)) := by
  have ht0' : t / d ≠ 0 := div_ne_zero ht0 hd
  have hpol := polar hd t
  rcases lt_or_ge 0 (Complex.arg (t / d)) with h | h
  · exact ⟨_, _, (norm_pos_iff.mpr ht0').ne', h, Complex.arg_le_pi _, hpol⟩
  · refine ⟨-‖t / d‖, Complex.arg (t / d) + π, neg_ne_zero.mpr (norm_pos_iff.mpr ht0').ne',
      by linarith [Complex.neg_pi_lt_arg (t / d)], by linarith, ?_⟩
    rw [exp_add_pi]; push_cast
    rw [neg_mul_neg]; exact hpol

/-- A slot at a site with small base angles lies in the window of that site. -/
private lemma slot_window {u : ℝ} {d t z₁ z₂ : ℂ} {r₁ r₂ a g : ℝ} (hd : d ≠ 0) (hu : 0 < u)
    (h2u : 2 * u < π) (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (h₁ : z₁ = d * (r₁ * Complex.exp ((a : ℂ) * Complex.I)))
    (h₂ : z₂ = d * (r₂ * Complex.exp ((g : ℂ) * Complex.I)))
    (ha : 0 < a) (hau : a ≤ u) (hg : g < π) (hgu : π - u ≤ g) (ht0 : t ≠ 0)
    (hf₁ : projectiveFar u t z₁) (hf₂ : projectiveFar u t z₂) :
    ∃ κ φ : ℝ, κ ≠ 0 ∧ t = d * (κ * Complex.exp ((φ : ℂ) * Complex.I)) ∧
      a + u < φ ∧ φ < g - u := by
  obtain ⟨κ, φ, hκ, hφ1, hφ2, ht⟩ := line_lift_pos hd ht0
  rw [far_iff_lifts hd hκ hr₁ ht h₁ (by linarith) (by linarith)] at hf₁
  rw [far_iff_lifts hd hκ hr₂ ht h₂ (by linarith) (by linarith)] at hf₂
  refine ⟨κ, φ, hκ, ht, ?_, ?_⟩
  · rcases lt_abs.mp hf₁.1 with h | h <;> linarith
  · rcases lt_abs.mp hf₂.1 with h | h <;> linarith


/-- Two sites on one ray from `p` contradict the angle bound. -/
private lemma lift_tie_false {u : ℝ} {d p x y : ℂ} {ρx ρy a : ℝ} (hd : d ≠ 0) (hu : 0 < u)
    (hρx : 0 < ρx) (hρy : 0 < ρy)
    (hxp : x - p = d * (ρx * Complex.exp ((a : ℂ) * Complex.I)))
    (hyp : y - p = d * (ρy * Complex.exp ((a : ℂ) * Complex.I))) (hxy : x ≠ y)
    (hpxy : EuclideanGeometry.angle p x y < π - u)
    (hpyx : EuclideanGeometry.angle p y x < π - u) : False := by
  have hpi := Real.pi_pos
  have hpx : p ≠ x := fun h => by
    rw [h, sub_self] at hxp; exact lift_ne_zero hd hρx.ne' hxp rfl
  have hpy : p ≠ y := fun h => by
    rw [h, sub_self] at hyp; exact lift_ne_zero hd hρy.ne' hyp rfl
  have hyx : y - x = d * (((ρy - ρx : ℝ) : ℂ) * Complex.exp ((a : ℂ) * Complex.I)) := by
    have : y - x = (y - p) - (x - p) := by ring
    rw [this, hxp, hyp]; push_cast; ring
  have hne : ρy - ρx ≠ 0 := by
    intro h
    apply hxy
    have : y - x = 0 := by rw [hyx, h]; simp
    exact (sub_eq_zero.mp this).symm
  have hxy' := lift_neg hyx
  have hpx' := lift_neg hxp
  have hpy' := lift_neg hyp
  rw [neg_sub] at hxy' hpx' hpy'
  rw [angle_eq_abs_arg_div hpx hxy.symm, abs_arg_div_lifts hd (neg_ne_zero.mpr hρx.ne') hne
    hpx' hyx (by linarith) (by linarith), sub_self, abs_zero] at hpxy
  rw [angle_eq_abs_arg_div hpy hxy, abs_arg_div_lifts hd (neg_ne_zero.mpr hρy.ne')
    (neg_ne_zero.mpr hne) hpy' hxy' (by linarith) (by linarith), sub_self, abs_zero] at hpyx
  rcases lt_or_gt_of_ne hne with h | h
  · rw [if_neg (not_lt.mpr (div_nonpos_iff.mpr (Or.inr ⟨by linarith, by linarith⟩)))] at hpyx
    linarith
  · rw [if_neg (not_lt.mpr (div_nonpos_iff.mpr (Or.inr ⟨by linarith, by linarith⟩)))] at hpxy
    linarith

private lemma arg_mem_of_im_pos {w : ℂ} (h : 0 < w.im) :
    0 < Complex.arg w ∧ Complex.arg w < π := by
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr h.le) fun h0 => ?_,
    Complex.arg_lt_pi_iff.mpr (Or.inr h.ne')⟩
  exact h.ne' (Complex.arg_eq_zero_iff.mp h0.symm).2

private lemma far_left_ne_zero {u : ℝ} {t e : ℂ} (hu : 0 < u) (h : projectiveFar u t e) :
    t ≠ 0 := by
  rintro rfl
  have h1 := h.1
  rw [zero_div, Complex.arg_zero, abs_zero] at h1
  linarith

private lemma two_u_lt_pi {n : ℕ} (hn : 4 ≤ n) : (0 : ℝ) < π / n ∧ 2 * (π / n) < π := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hu : (0 : ℝ) < π / n := by positivity
  have e : (n : ℝ) * (π / n) = π := by field_simp
  have h := mul_le_mul_of_nonneg_right hn4 hu.le
  rw [e] at h
  exact ⟨hu, by linarith⟩

/-- Lifts of the two base rays to a site strictly above the base `pq` of two sharp sites. -/
private lemma point_lifts {n : ℕ} (hn : 4 ≤ n) {Q : Finset ℂ}
    (hB : Crossing.StrictAngleBound (π / n) Q) {p q x : ℂ} (hpq : p ≠ q)
    (hp : isSharp n Q p) (hq : isSharp n Q q) (hx : x ∈ Q) (hxp : x ≠ p) (hxq : x ≠ q)
    (him : 0 < ((x - p) / (q - p)).im) :
    ∃ ρ σ a g : ℝ, 0 < ρ ∧ 0 < σ ∧
      x - p = (q - p) * (ρ * Complex.exp ((a : ℂ) * Complex.I)) ∧
      x - q = (q - p) * (σ * Complex.exp ((g : ℂ) * Complex.I)) ∧
      0 < a ∧ a ≤ π / n ∧ π - π / n ≤ g ∧ g < π := by
  have hd : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  have hn3 : 3 ≤ n := by omega
  have hpi := Real.pi_pos
  have e : (x - q) / (q - p) = (x - p) / (q - p) - 1 := by field_simp; ring
  have him' : 0 < ((x - q) / (q - p)).im := by rw [e]; simpa using him
  have ha := arg_mem_of_im_pos him
  have hg := arg_mem_of_im_pos him'
  have hQ := polar hd (x - q)
  have hσ : 0 < ‖(x - q) / (q - p)‖ := norm_pos_iff.mpr (div_ne_zero (sub_ne_zero.mpr hxq) hd)
  refine ⟨‖(x - p) / (q - p)‖, ‖(x - q) / (q - p)‖, Complex.arg ((x - p) / (q - p)),
    Complex.arg ((x - q) / (q - p)),
    norm_pos_iff.mpr (div_ne_zero (sub_ne_zero.mpr hxp) hd), hσ, polar hd (x - p), hQ, ha.1,
    ?_, ?_, hg.2⟩
  · have h := angle_le_of_isSharp hn3 hB hp hq.1 hx hpq.symm hxp hxq.symm
    rw [angle_eq_abs_arg_div hxp hpq.symm, abs_of_pos ha.1] at h
    exact h
  · have h := angle_le_of_isSharp hn3 hB hq hp.1 hx hpq hxq hxp.symm
    have hpq' : p - q = (q - p) * (((-1 : ℝ) : ℂ) *
        Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) := by
      rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero]; push_cast; ring
    rw [angle_eq_abs_arg_div hxq hpq, abs_arg_div_lifts hd hσ.ne' (by norm_num) hQ hpq'
      (by linarith [hg.1]) (by linarith [hg.2]),
      if_neg (not_lt.mpr (div_nonpos_iff.mpr (Or.inl ⟨hσ.le, by norm_num⟩))), sub_zero,
      abs_of_pos hg.1] at h
    linarith

/-- **Two-sharp cap, all residual sites above the base.** -/
private theorem two_sharp_cap_upper {n : ℕ} (hn : 4 ≤ n) {Q : Finset ℂ}
    (hB : Crossing.StrictAngleBound (π / n) Q) {p q : ℂ} (hpq : p ≠ q)
    (hp : isSharp n Q p) (hq : isSharp n Q q)
    (hup : ∀ x ∈ (Q.erase p).erase q, 0 < ((x - p) / (q - p)).im) :
    siteWeight n Q ≤ 5 * 2 ^ (n - 3) := by
  obtain ⟨hu, h2u⟩ := two_u_lt_pi hn
  have hd : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  have hmem : ∀ x ∈ (Q.erase p).erase q, x ∈ Q ∧ x ≠ p ∧ x ≠ q := fun x hx =>
    ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx),
      (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1, (Finset.mem_erase.mp hx).1⟩
  have hdata : ∀ x ∈ (Q.erase p).erase q, ∃ ρ σ a g : ℝ, 0 < ρ ∧ 0 < σ ∧
      x - p = (q - p) * (ρ * Complex.exp ((a : ℂ) * Complex.I)) ∧
      x - q = (q - p) * (σ * Complex.exp ((g : ℂ) * Complex.I)) ∧
      0 < a ∧ a ≤ π / n ∧ π - π / n ≤ g ∧ g < π := fun x hx =>
    point_lifts hn hB hpq hp hq (hmem x hx).1 (hmem x hx).2.1 (hmem x hx).2.2 (hup x hx)
  choose! ρ σ a g hdata using hdata
  apply two_sharp_cap_of_apex hn hB hpq hp hq
  intro hE
  obtain ⟨x₀, hx₀, hmin⟩ := Finset.exists_min_image _ a hE
  have hpair : ∀ x ∈ (Q.erase p).erase q, ∀ y ∈ (Q.erase p).erase q, x ≠ y → a x < a y →
      g y < g x ∧ ∃ τ θ : ℝ, 0 < τ ∧
        y - x = (q - p) * (τ * Complex.exp ((θ : ℂ) * Complex.I)) ∧
        a x + π / n < θ ∧ θ < g x - π / n := by
    intro x hx y hy hxy hlt
    obtain ⟨hρx, hσx, hPx, hQx, hax, haux, hgux, hgx⟩ := hdata x hx
    obtain ⟨hρy, hσy, hPy, hQy, hay, hauy, hguy, hgy⟩ := hdata y hy
    obtain ⟨hxQ, hxp, hxq⟩ := hmem x hx
    obtain ⟨hyQ, hyp, hyq⟩ := hmem y hy
    exact chord_window hd h2u hρx hσx hρy hσy hPx hQx hPy hQy hax hgx (by linarith) hgy
      hauy hgux hlt hxy (hB p hp.1 x hxQ y hyQ hxp.symm hxy.symm hyp.symm)
      (hB q hq.1 x hxQ y hyQ hxq.symm hxy.symm hyq.symm)
      (hB p hp.1 y hyQ x hxQ hyp.symm hxy hxp.symm)
  have hne : ∀ x ∈ (Q.erase p).erase q, ∀ y ∈ (Q.erase p).erase q, x ≠ y → a x ≠ a y := by
    intro x hx y hy hxy heq
    obtain ⟨hρx, -, hPx, -⟩ := hdata x hx
    obtain ⟨hρy, -, hPy, -⟩ := hdata y hy
    obtain ⟨hxQ, hxp, hxq⟩ := hmem x hx
    obtain ⟨hyQ, hyp, hyq⟩ := hmem y hy
    rw [heq] at hPx
    exact lift_tie_false hd hu hρx hρy hPx hPy hxy
      (hB p hp.1 x hxQ y hyQ hxp.symm hxy.symm hyp.symm)
      (hB p hp.1 y hyQ x hxQ hyp.symm hxy hxp.symm)
  have hgmax : ∀ x ∈ (Q.erase p).erase q, g x ≤ g x₀ := by
    intro x hx
    rcases eq_or_ne x₀ x with h | h
    · rw [h]
    · exact (hpair x₀ hx₀ x hx h
        (lt_of_le_of_ne (hmin x hx) (hne x₀ hx₀ x hx h))).1.le
  obtain ⟨hρ0, hσ0, hP0, hQ0, ha0, hau0, hgu0, hg0⟩ := hdata x₀ hx₀
  have hp0 := lift_neg hP0
  have hq0 := lift_neg hQ0
  rw [neg_sub] at hp0 hq0
  refine ⟨x₀, hx₀, ?_, ?_⟩
  · intro x hx y hy hxy
    rcases lt_or_gt_of_ne (hne x hx y hy hxy) with hlt | hlt
    · obtain ⟨-, τ, θ, hτ, hyx, h1, h2⟩ := hpair x hx y hy hxy hlt
      exact far_of_window hd hτ.ne' (neg_ne_zero.mpr hρ0.ne') (neg_ne_zero.mpr hσ0.ne') hyx
        hp0 hq0 ha0 hg0 (by linarith [hmin x hx]) (by linarith [hgmax x hx]) hu
    · obtain ⟨-, τ, θ, hτ, hxy', h1, h2⟩ := hpair y hy x hx hxy.symm hlt
      have hyx := lift_neg hxy'
      rw [neg_sub] at hyx
      exact far_of_window hd (neg_ne_zero.mpr hτ.ne') (neg_ne_zero.mpr hρ0.ne')
        (neg_ne_zero.mpr hσ0.ne') hyx hp0 hq0 ha0 hg0 (by linarith [hmin y hy])
        (by linarith [hgmax y hy]) hu
  · intro y hy t ht
    obtain ⟨hρy, hσy, hPy, hQy, hay, hauy, hguy, hgy⟩ := hdata y hy
    obtain ⟨hyQ, hyp, hyq⟩ := hmem y hy
    have hpy := lift_neg hPy
    have hqy := lift_neg hQy
    rw [neg_sub] at hpy hqy
    have hf1 := ht (p - y) (mem_pencil.mpr ⟨p, hp.1, hyp.symm, rfl⟩)
    have hf2 := ht (q - y) (mem_pencil.mpr ⟨q, hq.1, hyq.symm, rfl⟩)
    obtain ⟨κ, φ, hκ, htl, h1, h2⟩ := slot_window hd hu h2u (neg_ne_zero.mpr hρy.ne')
      (neg_ne_zero.mpr hσy.ne') hpy hqy hay hauy hgy hguy (far_left_ne_zero hu hf1) hf1 hf2
    exact far_of_window hd hκ (neg_ne_zero.mpr hρ0.ne') (neg_ne_zero.mpr hσ0.ne') htl
      hp0 hq0 ha0 hg0 (by linarith [hmin y hy]) (by linarith [hgmax y hy]) hu

/-- A site on the line `pq` contradicts the angle bound. -/
private lemma collinear_false {n : ℕ} (hn : 4 ≤ n) {Q : Finset ℂ}
    (hB : Crossing.StrictAngleBound (π / n) Q) {p q x : ℂ} (hpq : p ≠ q)
    (hp : p ∈ Q) (hq : q ∈ Q) (hx : x ∈ Q) (hxp : x ≠ p) (hxq : x ≠ q)
    (him : ((x - p) / (q - p)).im = 0) : False := by
  obtain ⟨hu, -⟩ := two_u_lt_pi hn
  have hpi := Real.pi_pos
  have hd : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  obtain ⟨r, hw⟩ : ∃ r : ℝ, (x - p) / (q - p) = (r : ℂ) :=
    ⟨((x - p) / (q - p)).re, Complex.ext (by simp) (by simp [him])⟩
  have e0 : Complex.exp (((0 : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  have hXp : x - p = (q - p) * ((r : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) := by
    rw [e0, mul_one, ← hw]; field_simp
  have hD : q - p = (q - p) * (((1 : ℝ) : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) := by
    rw [e0]; push_cast; ring
  have hXq : x - q =
      (q - p) * (((r - 1 : ℝ) : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) := by
    have h : x - q = (x - p) - (q - p) := by ring
    rw [h, hXp, e0]; push_cast; ring
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply hxp
    have h : x - p = 0 := by rw [hXp]; simp
    exact sub_eq_zero.mp h
  have hr1 : r - 1 ≠ 0 := by
    intro h0
    apply hxq
    have h : x - q = 0 := by rw [hXq, h0]; simp
    exact sub_eq_zero.mp h
  have hpx := lift_neg hXp
  have hqx := lift_neg hXq
  have hPq := lift_neg hD
  rw [neg_sub] at hpx hqx hPq
  have h1 := hB x hx p hp q hq hxp hpq.symm hxq
  have h2 := hB x hx q hq p hp hxq hpq hxp
  have h3 := hB p hp x hx q hq hxp.symm hxq.symm hpq
  have hz1 : -π ≤ (0 : ℝ) - 0 := by linarith
  have hz2 : (0 : ℝ) - 0 ≤ π := by linarith
  rw [angle_eq_abs_arg_div hxp hpq.symm,
    abs_arg_div_lifts hd hr0 one_ne_zero hXp hD hz1 hz2] at h1
  rw [angle_eq_abs_arg_div hxq hpq,
    abs_arg_div_lifts hd hr1 (neg_ne_zero.mpr one_ne_zero) hXq hPq hz1 hz2] at h2
  rw [angle_eq_abs_arg_div hxp.symm hxq.symm,
    abs_arg_div_lifts hd (neg_ne_zero.mpr hr0) (neg_ne_zero.mpr hr1) hpx hqx hz1 hz2] at h3
  simp only [sub_self, abs_zero, sub_zero] at h1 h2 h3
  by_cases c1 : 0 < r / 1
  · by_cases c2 : 0 < (r - 1) / -1
    · rw [div_one] at c1
      rw [div_neg, div_one] at c2
      have c3 : ¬ 0 < -r / -(r - 1) := by
        rw [neg_div_neg_eq]
        exact not_lt.mpr (div_nonpos_iff.mpr (Or.inl ⟨c1.le, by linarith⟩))
      rw [if_neg c3] at h3
      linarith
    · rw [if_neg c2] at h2
      linarith
  · rw [if_neg c1] at h1
    linarith

/-- Two residual sites on opposite sides of the base `pq` of two sharp sites are impossible. -/
private lemma opposite_false {n : ℕ} (hn : 4 ≤ n) {Q : Finset ℂ}
    (hB : Crossing.StrictAngleBound (π / n) Q) {p q x y : ℂ} (hpq : p ≠ q)
    (hp : isSharp n Q p) (hq : isSharp n Q q)
    (hx : x ∈ Q) (hxp : x ≠ p) (hxq : x ≠ q) (hy : y ∈ Q) (hyp : y ≠ p) (hyq : y ≠ q)
    (hxy : x ≠ y)
    (hxim : 0 < ((x - p) / (q - p)).im) (hyim : 0 < ((y - q) / (p - q)).im) : False := by
  have hn3 : 3 ≤ n := by omega
  obtain ⟨hu, h2u⟩ := two_u_lt_pi hn
  have hd : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  obtain ⟨ρ, σ, a, g, hρ, hσ, hP, hQ, ha, hau, hgu, hg⟩ :=
    point_lifts hn hB hpq hp hq hx hxp hxq hxim
  obtain ⟨ρ', σ', a', g', hρ', hσ', hP', hQ', ha', hau', hgu', hg'⟩ :=
    point_lifts hn hB hpq.symm hq hp hy hyq hyp hyim
  have hYq : y - q = (q - p) * (((-ρ' : ℝ) : ℂ) * Complex.exp ((a' : ℂ) * Complex.I)) := by
    rw [hP']; push_cast; ring
  have hYp : y - p = (q - p) * (((-σ' : ℝ) : ℂ) * Complex.exp ((g' : ℂ) * Complex.I)) := by
    rw [hQ']; push_cast; ring
  have hpx := lift_neg hP
  have hqx := lift_neg hQ
  have hpy := lift_neg hYp
  have hqy := lift_neg hYq
  rw [neg_sub] at hpx hqx hpy hqy
  have h1 := angle_le_of_isSharp hn3 hB hp hy hx hyp hxp hxy.symm
  have h2 := angle_le_of_isSharp hn3 hB hq hy hx hyq hxq hxy.symm
  have h3 := hB p hp.1 x hx q hq.1 hxp.symm hxq.symm hpq
  have h4 := hB p hp.1 y hy q hq.1 hyp.symm hyq.symm hpq
  rw [angle_eq_abs_arg_div hxp hyp, abs_arg_div_lifts hd hρ.ne' (neg_ne_zero.mpr hσ'.ne') hP
    hYp (by linarith) (by linarith),
    if_neg (not_lt.mpr (div_nonpos_iff.mpr (Or.inl ⟨hρ.le, by linarith⟩))),
    abs_of_neg (by linarith)] at h1
  rw [angle_eq_abs_arg_div hxq hyq, abs_arg_div_lifts hd hσ.ne' (neg_ne_zero.mpr hρ'.ne') hQ
    hYq (by linarith) (by linarith),
    if_neg (not_lt.mpr (div_nonpos_iff.mpr (Or.inl ⟨hσ.le, by linarith⟩))),
    abs_of_pos (by linarith)] at h2
  rw [angle_eq_abs_arg_div hxp.symm hxq.symm, abs_arg_div_lifts hd (neg_ne_zero.mpr hρ.ne')
    (neg_ne_zero.mpr hσ.ne') hpx hqx (by linarith) (by linarith),
    if_pos (div_pos_of_neg_of_neg (by linarith) (by linarith)),
    abs_of_neg (by linarith)] at h3
  rw [angle_eq_abs_arg_div hyp.symm hyq.symm, abs_arg_div_lifts hd
    (neg_ne_zero.mpr (neg_ne_zero.mpr hσ'.ne')) (neg_ne_zero.mpr (neg_ne_zero.mpr hρ'.ne'))
    hpy hqy (by linarith) (by linarith),
    if_pos (div_pos (by linarith) (by linarith)), abs_of_pos (by linarith)] at h4
  linarith

/-- **Two-sharp cap.** For `n ≥ 4`, a valid set with two sharp sites has site weight at most
`5 * 2 ^ (n - 3)`. -/
theorem two_sharp_cap {n : ℕ} (hn : 4 ≤ n) (Q : Finset ℂ)
    (hB : Crossing.StrictAngleBound (π / n) Q) {p q : ℂ} (hp : isSharp n Q p)
    (hq : isSharp n Q q) (hpq : p ≠ q) : siteWeight n Q ≤ 5 * 2 ^ (n - 3) := by
  have hd : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  have hd' : p - q ≠ 0 := sub_ne_zero.mpr hpq
  have hflip : ∀ x : ℂ, ((x - q) / (p - q)).im = -((x - p) / (q - p)).im := by
    intro x
    have e : (x - q) / (p - q) = 1 - (x - p) / (q - p) := by field_simp; ring
    rw [e]; simp
  have hmem : ∀ x ∈ (Q.erase p).erase q, x ∈ Q ∧ x ≠ p ∧ x ≠ q := fun x hx =>
    ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx),
      (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1, (Finset.mem_erase.mp hx).1⟩
  have hne0 : ∀ x ∈ (Q.erase p).erase q, ((x - p) / (q - p)).im ≠ 0 := fun x hx h =>
    collinear_false hn hB hpq hp.1 hq.1 (hmem x hx).1 (hmem x hx).2.1 (hmem x hx).2.2 h
  by_cases hall : ∀ x ∈ (Q.erase p).erase q, 0 < ((x - p) / (q - p)).im
  · exact two_sharp_cap_upper hn hB hpq hp hq hall
  · push Not at hall
    obtain ⟨y, hy, hyim⟩ := hall
    have hyneg : ((y - p) / (q - p)).im < 0 := lt_of_le_of_ne hyim (hne0 y hy)
    apply two_sharp_cap_upper hn hB hpq.symm hq hp
    intro x hx
    have hx' : x ∈ (Q.erase p).erase q := by
      simp only [Finset.mem_erase] at hx ⊢
      tauto
    rw [hflip]
    by_contra hc
    have hxpos : 0 < ((x - p) / (q - p)).im :=
      lt_of_le_of_ne (by linarith) (Ne.symm (hne0 x hx'))
    have hxy : x ≠ y := by
      rintro rfl
      linarith
    obtain ⟨hxQ, hxp, hxq⟩ := hmem x hx'
    obtain ⟨hyQ, hyp, hyq⟩ := hmem y hy
    exact opposite_false hn hB hpq hp hq hxQ hxp hxq hyQ hyp hyq hxy hxpos
      (by rw [hflip]; linarith)

/-- Every nonzero direction has a line lift in `(-π / 2, π / 2]` relative to `d`. -/
private lemma line_lift {d z : ℂ} (hd : d ≠ 0) (hz : z ≠ 0) :
    ∃ r β : ℝ, r ≠ 0 ∧ -(π / 2) < β ∧ β ≤ π / 2 ∧
      z = d * (r * Complex.exp ((β : ℂ) * Complex.I)) := by
  have hpi := Real.pi_pos
  have hpol := polar hd z
  have hpos : 0 < ‖z / d‖ := norm_pos_iff.mpr (div_ne_zero hz hd)
  have h1 := Complex.neg_pi_lt_arg (z / d)
  have h2 := Complex.arg_le_pi (z / d)
  rcases lt_or_ge (π / 2) (Complex.arg (z / d)) with h | h
  · refine ⟨-‖z / d‖, Complex.arg (z / d) - π, neg_ne_zero.mpr hpos.ne', by linarith,
      by linarith, ?_⟩
    rw [exp_sub_pi]; push_cast
    rw [neg_mul_neg]; exact hpol
  · rcases le_or_gt (Complex.arg (z / d)) (-(π / 2)) with h' | h'
    · refine ⟨-‖z / d‖, Complex.arg (z / d) + π, neg_ne_zero.mpr hpos.ne', by linarith,
        by linarith, ?_⟩
      rw [exp_add_pi]; push_cast
      rw [neg_mul_neg]; exact hpol
    · exact ⟨_, _, hpos.ne', h', h, hpol⟩

/-- **Wedge normal form of a sharp site.** For `n ≥ 4`, the pencil lines at a sharp site have
lifts in the closed wedge `[0, π / n]` relative to one base direction `d`. -/
theorem exists_sharp_wedge {n : ℕ} (hn : 4 ≤ n) {Q : Finset ℂ} {v : ℂ} (hv : isSharp n Q v) :
    ∃ d : ℂ, d ≠ 0 ∧ ∀ x ∈ Q, x ≠ v → ∃ r α : ℝ, r ≠ 0 ∧ 0 ≤ α ∧ α ≤ π / n ∧
      x - v = d * (r * Complex.exp ((α : ℂ) * Complex.I)) := by
  have hn3 : 3 ≤ n := by omega
  obtain ⟨hu, h2u⟩ := two_u_lt_pi hn
  have h4u : 4 * (π / n) ≤ π := by
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have e : (n : ℝ) * (π / n) = π := by field_simp
    have h := mul_le_mul_of_nonneg_right hn4 hu.le
    rwa [e] at h
  rcases Finset.eq_empty_or_nonempty (Q.erase v) with hE | hE
  · refine ⟨1, one_ne_zero, fun x hx hxv => ?_⟩
    have hmem : x ∈ Q.erase v := Finset.mem_erase.mpr ⟨hxv, hx⟩
    rw [hE] at hmem
    exact absurd hmem (Finset.notMem_empty x)
  obtain ⟨x₁, hx₁⟩ := hE
  obtain ⟨hx₁v, hx₁Q⟩ := Finset.mem_erase.mp hx₁
  have hd₁ : x₁ - v ≠ 0 := sub_ne_zero.mpr hx₁v
  have hbase : x₁ - v = (x₁ - v) * (((1 : ℝ) : ℂ) *
      Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) := by
    rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero]; push_cast; ring
  have hdata : ∀ x ∈ Q.erase v, ∃ r β : ℝ, r ≠ 0 ∧ -(π / n) ≤ β ∧ β ≤ π / n ∧
      x - v = (x₁ - v) * (r * Complex.exp ((β : ℂ) * Complex.I)) := by
    intro x hx
    obtain ⟨hxv, hxQ⟩ := Finset.mem_erase.mp hx
    obtain ⟨r, β, hr, hβ1, hβ2, hl⟩ := line_lift hd₁ (sub_ne_zero.mpr hxv)
    have hnf := not_far_of_isSharp hn3 hv hx₁Q hxQ hx₁v hxv
    rw [far_iff_lifts hd₁ hr one_ne_zero hl hbase (by linarith) (by linarith), sub_zero]
      at hnf
    refine ⟨r, β, hr, ?_, ?_, hl⟩
    · by_contra hc
      apply hnf
      rw [abs_of_neg (by linarith)]
      constructor <;> linarith
    · by_contra hc
      apply hnf
      rw [abs_of_pos (by linarith)]
      constructor <;> linarith
  choose! r β hdata using hdata
  obtain ⟨x₀, hx₀, hmin⟩ := Finset.exists_min_image (Q.erase v) β ⟨x₁, hx₁⟩
  refine ⟨(x₁ - v) * Complex.exp ((β x₀ : ℂ) * Complex.I),
    mul_ne_zero hd₁ (Complex.exp_ne_zero _), fun x hxQ hxv => ?_⟩
  have hx : x ∈ Q.erase v := Finset.mem_erase.mpr ⟨hxv, hxQ⟩
  obtain ⟨hr, hb1, hb2, hl⟩ := hdata x hx
  obtain ⟨hr0, hb01, hb02, hl0⟩ := hdata x₀ hx₀
  refine ⟨r x, β x - β x₀, hr, by linarith [hmin x hx], ?_, ?_⟩
  · have hnf := not_far_of_isSharp hn3 hv (Finset.mem_erase.mp hx₀).2 hxQ
      (Finset.mem_erase.mp hx₀).1 hxv
    rw [far_iff_lifts hd₁ hr hr0 hl hl0 (by linarith) (by linarith)] at hnf
    by_contra hc
    apply hnf
    rw [abs_of_pos (by linarith)]
    constructor <;> linarith
  · have he := Complex.exp_ne_zero ((β x₀ : ℂ) * Complex.I)
    rw [hl, show ((β x - β x₀ : ℝ) : ℂ) * Complex.I = β x * Complex.I - β x₀ * Complex.I by
      push_cast; ring, Complex.exp_sub]
    field_simp

/-- A pencil with two lines at distance exactly `π / n` has at most `n - 3` slots. -/
private lemma card_le_of_boundary_pair {n : ℕ} (hn : 4 ≤ n) {D F : Finset ℂ} {b c : ℂ} {ρ : ℝ}
    (hb0 : b ≠ 0) (hρ : ρ ≠ 0) (hb : b ∈ D) (hc : c ∈ D)
    (hcb : c = b * (ρ * Complex.exp (((π / n : ℝ) : ℂ) * Complex.I)))
    (hF : pencilSlots (π / n) D F) : F.card ≤ n - 3 := by
  obtain ⟨hu, h2u⟩ := two_u_lt_pi hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnu : (n : ℝ) * (π / n) = π := by field_simp
  have hbase : b = b * (((1 : ℝ) : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) := by
    rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero]; push_cast; ring
  have hdata : ∀ f ∈ F, ∃ κ φ : ℝ, κ ≠ 0 ∧
      f = b * (κ * Complex.exp ((φ : ℂ) * Complex.I)) ∧ 2 * (π / n) < φ ∧ φ < π - π / n := by
    intro f hf
    obtain ⟨κ, φ, hκ, hφ1, hφ2, hl⟩ := line_lift_pos hb0 (hF.1 f hf)
    have h1 := hF.2.2 f hf b hb
    have h2 := hF.2.2 f hf c hc
    rw [far_iff_lifts hb0 hκ one_ne_zero hl hbase (by linarith) (by linarith), sub_zero,
      abs_of_pos hφ1] at h1
    rw [far_iff_lifts hb0 hκ hρ hl hcb (by linarith) (by linarith)] at h2
    refine ⟨κ, φ, hκ, hl, ?_, h1.2⟩
    rcases lt_abs.mp h2.1 with h | h <;> linarith
  choose! κ φ hdata using hdata
  have hpair : ∀ f ∈ F, ∀ g ∈ F, f ≠ g → π / n < |φ f - φ g| := by
    intro f hf g hg hfg
    obtain ⟨hκf, hlf, hf1, hf2⟩ := hdata f hf
    obtain ⟨hκg, hlg, hg1, hg2⟩ := hdata g hg
    have h := hF.2.1 f hf g hg hfg
    rw [far_iff_lifts hb0 hκf hκg hlf hlg (by linarith) (by linarith)] at h
    exact h.1
  have hcast : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hmaps : ∀ f ∈ F, ⌊(φ f - 2 * (π / n)) / (π / n)⌋₊ ∈ Finset.range (n - 3) := by
    intro f hf
    obtain ⟨-, -, hf1, hf2⟩ := hdata f hf
    rw [Finset.mem_range, Nat.floor_lt (div_nonneg (by linarith) hu.le), hcast, div_lt_iff₀ hu]
    nlinarith
  have hinj : Set.InjOn (fun f => ⌊(φ f - 2 * (π / n)) / (π / n)⌋₊) (F : Set ℂ) := by
    intro f hf g hg hk
    by_contra hfg
    obtain ⟨-, -, hf1, -⟩ := hdata f hf
    obtain ⟨-, -, hg1, -⟩ := hdata g hg
    have hfa := Nat.floor_le (div_nonneg (by linarith : 0 ≤ φ f - 2 * (π / n)) hu.le)
    have hfb := Nat.lt_floor_add_one ((φ f - 2 * (π / n)) / (π / n))
    have hga := Nat.floor_le (div_nonneg (by linarith : 0 ≤ φ g - 2 * (π / n)) hu.le)
    have hgb := Nat.lt_floor_add_one ((φ g - 2 * (π / n)) / (π / n))
    have hk' : (⌊(φ f - 2 * (π / n)) / (π / n)⌋₊ : ℝ) = ⌊(φ g - 2 * (π / n)) / (π / n)⌋₊ := by
      exact_mod_cast hk
    have hgap := hpair f hf g hg hfg
    rw [le_div_iff₀ hu] at hfa hga
    rw [div_lt_iff₀ hu] at hfb hgb
    rw [hk'] at hfa hfb
    rcases lt_abs.mp hgap with h | h <;> nlinarith
  have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
  rwa [Finset.card_range] at hcard

/-- At a sharp site of a valid set, two pencil lines make an angle strictly below `π / n`. -/
theorem angle_lt_of_isSharp {n : ℕ} (hn : 4 ≤ n) {Q : Finset ℂ}
    (hB : Crossing.StrictAngleBound (π / n) Q) {v x y : ℂ}
    (hv : isSharp n Q v) (hx : x ∈ Q) (hy : y ∈ Q) (hxv : x ≠ v) (hyv : y ≠ v) (hxy : x ≠ y) :
    EuclideanGeometry.angle y v x < π / n := by
  have hn3 : 3 ≤ n := by omega
  refine lt_of_le_of_ne (angle_le_of_isSharp hn3 hB hv hx hy hxv hyv hxy) fun heq => ?_
  rw [angle_eq_abs_arg_div hyv hxv] at heq
  have hs := hv.2
  unfold siteSlotCount at hs
  have hcard : 2 ≤ Q.card := by
    by_contra h
    rw [if_neg h] at hs
    omega
  rw [if_pos hcard] at hs
  have hxd : x - v ≠ 0 := sub_ne_zero.mpr hxv
  have hyd : y - v ≠ 0 := sub_ne_zero.mpr hyv
  have hxm : x - v ∈ pencil Q v := mem_pencil.mpr ⟨x, hx, hxv, rfl⟩
  have hym : y - v ∈ pencil Q v := mem_pencil.mpr ⟨y, hy, hyv, rfl⟩
  have hle : pencilSlotCount n (pencil Q v) ≤ n - 3 := by
    apply pencilSlotCount_le_of
    intro F hF
    obtain ⟨ρ, hρ, hpol⟩ : ∃ ρ : ℝ, 0 < ρ ∧ y - v = (x - v) *
        (ρ * Complex.exp ((Complex.arg ((y - v) / (x - v)) : ℂ) * Complex.I)) :=
      ⟨_, norm_pos_iff.mpr (div_ne_zero hyd hxd), polar hxd (y - v)⟩
    rcases (abs_eq (two_u_lt_pi hn).1.le).mp heq with h | h
    · rw [h] at hpol
      exact card_le_of_boundary_pair hn hxd hρ.ne' hxm hym hpol hF
    · rw [h] at hpol
      have hx' : x - v = (y - v) * (((ρ⁻¹ : ℝ) : ℂ) *
          Complex.exp (((π / n : ℝ) : ℂ) * Complex.I)) := by
        have he := Complex.exp_ne_zero (((π / n : ℝ) : ℂ) * Complex.I)
        have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
        rw [hpol, show ((-(π / n) : ℝ) : ℂ) * Complex.I =
          -(((π / n : ℝ) : ℂ) * Complex.I) by push_cast; ring, Complex.exp_neg]
        push_cast
        field_simp
      exact card_le_of_boundary_pair hn hyd (inv_ne_zero hρ.ne') hym hxm hx' hF
  omega

/-! ## Inherited-weight cap from window witnesses -/

private lemma far_right_ne_zero {u : ℝ} {t e : ℂ} (hu : 0 < u) (h : projectiveFar u t e) :
    e ≠ 0 := by
  rintro rfl
  have h1 := h.1
  rw [div_zero, Complex.arg_zero, abs_zero] at h1
  linarith

private lemma phase_mem (d z : ℂ) : 0 ≤ phase d z ∧ phase d z ≤ π := by
  have h1 := Complex.neg_pi_lt_arg (z / d)
  have h2 := Complex.arg_le_pi (z / d)
  unfold phase
  split_ifs with h
  · exact ⟨h, h2⟩
  · exact ⟨by linarith, by linarith⟩

/-- A nonzero direction as a lift at its `phase`; the radius is positive exactly when
`arg (z / d)` is nonnegative. -/
private lemma phase_lift {d z : ℂ} (hd : d ≠ 0) (hz : z ≠ 0) :
    ∃ κ : ℝ, κ ≠ 0 ∧ z = d * (κ * Complex.exp ((phase d z : ℂ) * Complex.I)) ∧
      (0 < κ ↔ 0 ≤ Complex.arg (z / d)) := by
  have hpos : 0 < ‖z / d‖ := norm_pos_iff.mpr (div_ne_zero hz hd)
  have hpol := polar hd z
  unfold phase
  split_ifs with h
  · exact ⟨_, hpos.ne', hpol, fun _ => h, fun _ => hpos⟩
  · refine ⟨-‖z / d‖, neg_ne_zero.mpr hpos.ne', ?_,
      fun hc => absurd hc (not_lt.mpr (by linarith)), fun hc => absurd hc h⟩
    rw [exp_add_pi]; push_cast
    rw [neg_mul_neg]; exact hpol

/-- `arg` of a nonzero real multiple of a unit vector with angle in `(0, π)`. -/
private lemma arg_lift {κ φ : ℝ} (hκ : κ ≠ 0) (h1 : 0 < φ) (h2 : φ < π) :
    Complex.arg ((κ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) =
      if 0 < κ then φ else φ - π := by
  split_ifs with hpos
  · rw [Complex.arg_real_mul _ hpos, arg_exp_of_mem (by linarith) h2.le]
  · have hneg : 0 < -κ := by
      have := lt_of_le_of_ne (not_lt.mp hpos) hκ
      linarith
    have e : (κ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) =
        ((-κ : ℝ) : ℂ) * Complex.exp (((φ - π : ℝ) : ℂ) * Complex.I) := by
      rw [exp_sub_pi]; push_cast; ring
    rw [e, Complex.arg_real_mul _ hneg, arg_exp_of_mem (by linarith) (by linarith)]

/-- Reversing a direction with phase in `(0, π)` keeps the phase and flips the sign. -/
private lemma phase_neg_of_pos {d z : ℂ} (hd : d ≠ 0) (hz : z ≠ 0) (h1 : 0 < phase d z)
    (h2 : phase d z < π) :
    phase d (-z) = phase d z ∧
      (0 ≤ Complex.arg (-z / d) ↔ ¬ 0 ≤ Complex.arg (z / d)) := by
  obtain ⟨κ, hκ, hl, hsg⟩ := phase_lift hd hz
  generalize phase d z = φ at hl h1 h2 ⊢
  have e : -z / d = ((-κ : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
    rw [hl]; push_cast; field_simp
  have harg := arg_lift (neg_ne_zero.mpr hκ) h1 h2
  rw [← e] at harg
  by_cases hk : 0 < κ
  · rw [if_neg (not_lt.mpr (by linarith))] at harg
    refine ⟨?_, ?_⟩
    · unfold phase
      rw [harg, if_neg (not_le.mpr (by linarith))]
      ring
    · rw [harg]
      exact ⟨fun h => absurd h (not_le.mpr (by linarith)), fun h => absurd (hsg.mp hk) h⟩
  · have hk' : 0 < -κ := by
      have := lt_of_le_of_ne (not_lt.mp hk) hκ
      linarith
    rw [if_pos hk'] at harg
    refine ⟨?_, ?_⟩
    · unfold phase
      rw [harg, if_pos h1.le]
    · rw [harg]
      exact ⟨fun _ h => hk (hsg.mpr h), fun _ => h1.le⟩

/-- Bin index in `1, …, n - 3` of a phase in the closed window `[2u, π - u]`, `u = π / n`. -/
private noncomputable def bin (n : ℕ) (d z : ℂ) : ℕ :=
  min (⌊(phase d z - 2 * (π / n)) / (π / n)⌋₊ + 1) (n - 3)

private lemma bin_bounds {n : ℕ} (hn : 4 ≤ n) {d z : ℂ} (h1 : 2 * (π / n) ≤ phase d z)
    (h2 : phase d z ≤ π - π / n) :
    1 ≤ bin n d z ∧ bin n d z ≤ n - 3 ∧
      ((bin n d z : ℝ) - 1) * (π / n) ≤ phase d z - 2 * (π / n) ∧
      phase d z - 2 * (π / n) ≤ (bin n d z : ℝ) * (π / n) := by
  obtain ⟨hu, -⟩ := two_u_lt_pi hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnu : (n : ℝ) * (π / n) = π := by field_simp
  have hcast : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have ht0 : 0 ≤ (phase d z - 2 * (π / n)) / (π / n) := div_nonneg (by linarith) hu.le
  have hfa := Nat.floor_le ht0
  have hfb := Nat.lt_floor_add_one ((phase d z - 2 * (π / n)) / (π / n))
  rw [le_div_iff₀ hu] at hfa
  rw [div_lt_iff₀ hu] at hfb
  unfold bin
  rcases le_total (⌊(phase d z - 2 * (π / n)) / (π / n)⌋₊ + 1) (n - 3) with h | h
  · rw [min_eq_left h]
    refine ⟨by omega, h, ?_, ?_⟩
    · push_cast; linarith
    · push_cast; linarith
  · rw [min_eq_right h]
    have h' : ((n - 3 : ℕ) : ℝ) ≤ (⌊(phase d z - 2 * (π / n)) / (π / n)⌋₊ : ℝ) + 1 := by
      exact_mod_cast h
    rw [hcast] at h' ⊢
    refine ⟨by omega, le_refl _, ?_, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_right h' hu.le]
    · nlinarith

private lemma bin_near {n : ℕ} (hn : 4 ≤ n) {d z w : ℂ} (hz1 : 2 * (π / n) ≤ phase d z)
    (hz2 : phase d z ≤ π - π / n) (hw1 : 2 * (π / n) ≤ phase d w)
    (hw2 : phase d w ≤ π - π / n) (h : bin n d z = bin n d w) :
    |phase d z - phase d w| ≤ π / n := by
  obtain ⟨-, -, a1, a2⟩ := bin_bounds hn hz1 hz2
  obtain ⟨-, -, b1, b2⟩ := bin_bounds hn hw1 hw2
  rw [h] at a1 a2
  rw [abs_le]
  constructor <;> linarith

/-- **Inherited-weight cap from window witnesses.** Let `Q` be valid, `n ≥ 4`, and measure
phases from a base direction `d`. Let `C ⊆ Q` be a set of sites such that the pencil at each
site of `C` has a line with phase at most `u = π / n` (the anchor line), a line with phase in
the open window `(u, 2u)` and a line with phase above `π - u`, and such that every chord of
`C` has phase in the closed window `[2u, π - u]`. Then `∑ v ∈ C, 2 ^ a_v(Q) ≤ 2 ^ (n - 3)`. -/
theorem inherited_cap_of_windows {n : ℕ} (hn : 4 ≤ n) {Q C : Finset ℂ} {d : ℂ} (hd : d ≠ 0)
    (hB : Crossing.StrictAngleBound (π / n) Q) (hCQ : C ⊆ Q)
    (hanchor : ∀ v ∈ C, ∃ a ∈ pencil Q v, phase d a ≤ π / n)
    (hlow : ∀ v ∈ C, ∃ l ∈ pencil Q v, π / n < phase d l ∧ phase d l < 2 * (π / n))
    (hhigh : ∀ v ∈ C, ∃ h ∈ pencil Q v, π - π / n < phase d h)
    (hchord : ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
      2 * (π / n) ≤ phase d (y - x) ∧ phase d (y - x) ≤ π - π / n) :
    ∑ v ∈ C, 2 ^ siteSlotCount n Q v ≤ 2 ^ (n - 3) := by
  have hn3 : 3 ≤ n := by omega
  obtain ⟨hu, h2u⟩ := two_u_lt_pi hn
  choose F hF using fun y : ℂ => exists_pencilSlots_card_eq hn3 (pencil Q y)
  have hfar : ∀ {z w : ℂ}, projectiveFar (π / n) z w → π / n < |phase d z - phase d w| := by
    intro z w h
    obtain ⟨κ, hκ, hl, -⟩ := phase_lift hd (far_left_ne_zero hu h)
    obtain ⟨κ', hκ', hl', -⟩ := phase_lift hd (far_right_ne_zero hu h)
    have p := phase_mem d z
    have q := phase_mem d w
    exact ((far_iff_lifts hd hκ hκ' hl hl' (by linarith) (by linarith)).mp h).1
  have hslot : ∀ y ∈ C, ∀ f ∈ F y, 2 * (π / n) < phase d f ∧ phase d f < π - π / n := by
    intro y hy f hf
    obtain ⟨a, ha, hau⟩ := hanchor y hy
    obtain ⟨l, hl, hl1, hl2⟩ := hlow y hy
    obtain ⟨h, hh, hh1⟩ := hhigh y hy
    have fa := hfar ((hF y).1.2.2 f hf a ha)
    have fl := hfar ((hF y).1.2.2 f hf l hl)
    have fh := hfar ((hF y).1.2.2 f hf h hh)
    have pf := phase_mem d f
    have pa := phase_mem d a
    have ph := phase_mem d h
    rcases lt_abs.mp fa with h1 | h1 <;> rcases lt_abs.mp fl with h3 | h3 <;>
      rcases lt_abs.mp fh with h4 | h4 <;> constructor <;> linarith
  have hk := kraft (C := C) (m := n - 3) (F := F) (r := bin n d)
    (sg := fun z => 0 ≤ Complex.arg (z / d))
    (fun y hy f hf => Finset.mem_Icc.mpr
      ⟨(bin_bounds hn (hslot y hy f hf).1.le (hslot y hy f hf).2.le).1,
        (bin_bounds hn (hslot y hy f hf).1.le (hslot y hy f hf).2.le).2.1⟩)
    (fun y hy x hx hxy => Finset.mem_Icc.mpr
      ⟨(bin_bounds hn (hchord y hy x hx hxy.symm).1 (hchord y hy x hx hxy.symm).2).1,
        (bin_bounds hn (hchord y hy x hx hxy.symm).1 (hchord y hy x hx hxy.symm).2).2.1⟩)
    (fun y hy f hf g hg hr => by
      by_contra hne
      have h1 := hfar ((hF y).1.2.1 f hf g hg hne)
      have h2 := bin_near hn (hslot y hy f hf).1.le (hslot y hy f hf).2.le
        (hslot y hy g hg).1.le (hslot y hy g hg).2.le hr
      linarith)
    (fun y hy f hf x hx hxy hr => by
      have hc := hchord y hy x hx hxy.symm
      have h1 := hfar ((hF y).1.2.2 f hf (x - y) (mem_pencil.mpr ⟨x, hCQ hx, hxy, rfl⟩))
      have h2 := bin_near hn (hslot y hy f hf).1.le (hslot y hy f hf).2.le hc.1 hc.2 hr
      linarith)
    (fun y hy x hx x' hx' hxy hx'y hr hs => by
      by_contra hns
      have hxx' : x ≠ x' := fun h => hns (h ▸ hs)
      have hc := hchord y hy x hx hxy.symm
      have hc' := hchord y hy x' hx' hx'y.symm
      have hnear := bin_near hn hc.1 hc.2 hc'.1 hc'.2 hr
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
      have hc := hchord y hy x hx hxy.symm
      have hneg := phase_neg_of_pos hd (sub_ne_zero.mpr hxy) (by linarith) (by linarith)
      rw [neg_sub] at hneg
      refine ⟨?_, fun h h' => (hneg.2.mp h') h, fun h => by_contra fun h' => h (hneg.2.mpr h')⟩
      unfold bin
      rw [hneg.1])
  have hle : ∀ v ∈ C, 2 ^ siteSlotCount n Q v ≤ 2 ^ (F v).card := fun v _ =>
    Nat.pow_le_pow_right (by norm_num) (by
      rw [(hF v).2]
      unfold siteSlotCount
      split_ifs
      · exact le_refl _
      · exact Nat.zero_le _)
  exact (Finset.sum_le_sum hle).trans hk

end SiteWeight

end Erdos504
