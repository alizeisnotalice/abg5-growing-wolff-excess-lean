module

public import ABG5.CapArrays
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Affine.AddTorsor

@[expose] public section
namespace ABG5
open Harmonic Set Metric AffineMap

private theorem homothety_add_center {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c u : E) (s : ℝ) : homothety c s (c+u) = c+s • u := by
  change s • (c+u-c)+c = _
  rw [add_sub_cancel_left, add_comm]

private theorem homothety_inv_cancel {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c u : E) {s : ℝ} (hs : s ≠ 0) : homothety c s (homothety c s⁻¹ u) = u := by
  rw [← homothety_mul_apply, mul_inv_cancel₀ hs, homothety_one]
  rfl

private theorem homothety_preserves_height {n : ℕ} (c u : Ambient (n+1))
    (hc : c (Fin.last n) = 0) (s : ℝ) :
    homothety c s u (Fin.last n) = s * u (Fin.last n) := by
  change (s • (u-c)+c) (Fin.last n) = _
  simp [hc]

/-- Shrinking toward an internal point of a convex footprint preserves
membership and shrinks the certified distance from the wall by at most the
scale factor. The wall of each full site can serve for all cap heights. -/
theorem convex_wall_distance_shrink {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Set E} (hQ : Convex ℝ Q) {c : E} (hc : c ∈ Q) {s : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1) (x : E) :
    s * infDist x Qᶜ ≤ infDist (homothety c s x) Qᶜ := by
  by_cases hne : (Qᶜ).Nonempty
  · apply (le_infDist hne).mpr
    intro y hy
    let v := homothety c s⁻¹ y
    have hv : v ∈ Qᶜ := by
      intro hv
      apply hy
      have h := hQ.lineMap_mem hc hv ⟨hs.le, hs'⟩
      rwa [← homothety_eq_lineMap, homothety_inv_cancel c y hs.ne'] at h
    calc
      _ ≤ s * dist x v := mul_le_mul_of_nonneg_left (infDist_le_dist_of_mem hv) hs.le
      _ = dist (homothety c s x) (homothety c s v) := by
        rw [dist_homothety, Real.norm_eq_abs, abs_of_pos hs]
      _ = _ := by rw [homothety_inv_cancel c y hs.ne']
  · have hempty := Set.not_nonempty_iff_eq_empty.mp hne
    simp [hempty]

/-- Exterior balls for one full site transport under genuine Euclidean
homotheties. The upper half-space is preserved because the centre is on
the supporting plane. -/
theorem homothetic_site_hole {n : ℕ} (c : Ambient (n+1)) (K : Set (Ambient (n+1)))
    (hc : c (Fin.last n) = 0) {s a : ℝ} (hs : 0 < s)
    (hmodel : ∀ u ∈ frontier (upperHalfSpace n ∪ (fun v => c+v) '' K),
      u (Fin.last n) ≤ 0 → ∀ r > 0, ∃ z, dist z u ≤ r ∧
        ball z (a*r) ⊆ (upperHalfSpace n ∪ (fun v => c+v) '' K)ᶜ)
    (x : Ambient (n+1))
    (hx : x ∈ frontier (upperHalfSpace n ∪ (fun v => c+s • v) '' K))
    (hheight : x (Fin.last n) ≤ 0) {r : ℝ} (hr : 0 < r) :
    ∃ z, dist z x ≤ r ∧ ball z (a*r) ⊆ (upperHalfSpace n ∪ (fun v => c+s • v) '' K)ᶜ := by
  let S := upperHalfSpace n ∪ (fun v => c+v) '' K
  let T := upperHalfSpace n ∪ (fun v => c+s • v) '' K
  let f := homothety c s
  let u := homothety c s⁻¹ x
  have hfu : f u = x := homothety_inv_cancel c x hs.ne'
  have hpre : f ⁻¹' T = S := by
    ext w
    apply or_congr
    · change 0 < homothety c s w (Fin.last n) ↔ 0 < w (Fin.last n)
      rw [homothety_preserves_height c w hc s, mul_pos_iff_of_pos_left hs]
    · change (∃ v ∈ K, c+s • v = f w) ↔ ∃ v ∈ K, c+v = w
      simp only [f, ← homothety_add_center c _ s, homothety_inj c hs.ne']
  have hu : u ∈ frontier S := by
    have heq := (homothety_isOpenMap c s hs.ne').preimage_frontier_eq_frontier_preimage
      (homothety_continuous c s) (s := T)
    rw [show (homothety c s) ⁻¹' T = S from hpre] at heq
    rw [← heq]
    change f u ∈ frontier T
    rwa [hfu]
  have huheight : u (Fin.last n) ≤ 0 := by
    have ht : s * u (Fin.last n) ≤ s*0 := by
      rw [mul_zero, ← homothety_preserves_height c u hc s]
      exact hfu.symm ▸ hheight
    exact (mul_le_mul_iff_of_pos_left hs).mp ht
  obtain ⟨z, hz, hh⟩ := hmodel u hu huheight (r/s) (div_pos hr hs)
  refine ⟨f z, ?_, ?_⟩
  · rw [← hfu, show dist (f z) (f u) = s*dist z u by simp [f, Real.norm_of_nonneg hs.le]]
    nlinarith [mul_le_mul_of_nonneg_left hz hs.le, div_mul_cancel₀ r hs.ne']
  · have hball : f '' ball z (a*(r/s)) = ball (f z) (a*r) := by
      rw [image_homothety_ball z c _ hs.ne', Real.norm_of_nonneg hs.le]
      congr 1
      field_simp
    rw [← hball]
    rintro y ⟨w, hw, rfl⟩ hwT
    apply hh hw
    have : w ∈ f ⁻¹' T := hwT
    rwa [hpre] at this

private theorem dropLast_center_add {n : ℕ} (c v : Ambient (n+1)) (s : ℝ) :
    dropLast (c+s • v) = dropLast c + s • dropLast v := by
  apply WithLp.ofLp_injective 2
  funext j
  rfl

private theorem dropLast_scaled_site {n : ℕ} (c v : Ambient (n+1)) (s : ℝ) :
    dropLast (c+s • v) = homothety (dropLast c) s (dropLast (c+v)) := by
  rw [show dropLast (c+v) = dropLast c+dropLast v by simpa using dropLast_center_add c v 1,
    homothety_add_center, dropLast_center_add]

/-- Construct the full frozen cap array from its unswept predecessor
sites. A single system of convex footprints works at all cap heights.
The aperture of each full site gives the same aperture at positive
amplitude, and the zero-amplitude site is the flat upper half-space. -/
noncomputable def FrozenCapArray.ofPredecessors {n : ℕ} {ι : Type*} {a C : ℝ}
    (ha : a ≤ 1) (c : ι → Ambient (n+1)) (K : ι → Set (Ambient (n+1)))
    (Q : ι → Set (Ambient n)) (lo hi width R : ℝ)
    (hw : 0 < width) (hR : 0 ≤ R) (hC : R/width ≤ C)
    (hc : ∀ i, c i (Fin.last n) = 0)
    (hKo : ∀ i, IsOpen (K i)) (hK : ∀ i v, v ∈ K i → ‖v‖ ≤ R)
    (hconv : ∀ i, Convex ℝ (Q i)) (hcentre : ∀ i, dropLast (c i) ∈ Q i)
    (hdis : Pairwise (fun i j => Disjoint (Q i) (Q j)))
    (hsupp : ∀ i v, v ∈ K i → dropLast (c i+v) ∈ Q i)
    (hdepth : ∀ i v, v ∈ K i →
      -(infDist (dropLast (c i+v)) (Q i)ᶜ / 8) ≤ (c i+v) (Fin.last n))
    (hmodel : ∀ i u, u ∈ frontier (upperHalfSpace n ∪ (fun v => c i+v) '' K i) →
      u (Fin.last n) ≤ 0 → ∀ r > 0,
      ∃ z, dist z u ≤ r ∧ ball z (a*r) ⊆ (upperHalfSpace n ∪ (fun v => c i+v) '' K i)ᶜ) :
    FrozenCapArray n ι a C where
  centers := c
  prototypes := K
  footprint := fun _ => Q
  lo := lo
  hi := hi
  width := width
  radius := R
  width_pos := hw
  radius_nonneg := hR
  slope_bound := hC
  center_height := hc
  prototype_open := hKo
  prototype_radius := hK
  disjoint := fun _ => hdis
  supported := by
    rintro t i x ⟨hs, v, hv, rfl⟩
    have hs' : capAmplitude lo hi width t ≤ 1 := max_le (min_le_right _ _) zero_le_one
    rw [dropLast_scaled_site, homothety_eq_lineMap]
    exact (hconv i).lineMap_mem (hcentre i) (hsupp i v hv) ⟨hs.le, hs'⟩
  wall_depth := by
    rintro t i x ⟨hs, v, hv, rfl⟩
    let s := capAmplitude lo hi width t
    have hs' : s ≤ 1 := max_le (min_le_right _ _) zero_le_one
    have hwall := convex_wall_distance_shrink (hconv i) (hcentre i) hs hs' (dropLast (c i+v))
    have hvertical : (c i+s • v) (Fin.last n) = s*(c i+v) (Fin.last n) := by
      rw [← homothety_add_center, homothety_preserves_height (c i) _ (hc i)]
    change -(infDist (dropLast (c i+s • v)) (Q i)ᶜ / 8) ≤ _
    rw [hvertical, dropLast_scaled_site]
    linarith [mul_le_mul_of_nonneg_left (hdepth i v hv) hs.le]
  isolated_hole := by
    intro t i x hx hheight r hr
    let s := capAmplitude lo hi width t
    by_cases hs : 0 < s
    · have hsite : physicalCapSite c K (capAmplitude lo hi width) t i =
          (fun v => c i+s • v) '' K i := by
        ext y
        exact ⟨fun ⟨_,v,hv,he⟩ => ⟨v,hv,he.symm⟩, fun ⟨v,hv,he⟩ => ⟨hs,v,hv,he.symm⟩⟩
      rw [hsite] at hx ⊢
      exact homothetic_site_hole (c i) (K i) (hc i) hs (hmodel i) x hx hheight hr
    · have hsite : physicalCapSite c K (capAmplitude lo hi width) t i = ∅ :=
        eq_empty_iff_forall_notMem.mpr (fun _ hy => hs hy.1)
      rw [hsite, union_empty]
      refine ⟨down x r, (down_dist x r hr.le).le, ?_⟩
      intro y hy hyH
      have hcoord : y (Fin.last n) - down x r (Fin.last n) ≤ dist y (down x r) :=
        (le_abs_self _).trans (by
          simpa only [Real.dist_eq] using PiLp.dist_apply_le y (down x r) (Fin.last n))
      have hd : dist y (down x r) < a*r := hy
      change 0 < y (Fin.last n) at hyH
      rw [down_last] at hcoord
      linarith [mul_le_mul_of_nonneg_right ha hr.le]

end ABG5
