module

public import ABG5.CapAnchors
public import Harmonic.PlaneEntrance

@[expose] public section
namespace ABG5
open Harmonic Set Metric

/-- A single cut-off site in a physical swept slice. -/
def physicalCapSite {n : ℕ} {ι : Type*} (c : ι → Ambient n) (K : ι → Set (Ambient n))
    (p : ℝ → ℝ) (t : ℝ) (i : ι) : Set (Ambient n) :=
  {u | 0 < p t ∧ ∃ v, v ∈ K i ∧ u = c i + p t • v}

theorem physicalCapSlice_eq_sliceFluid {n : ℕ} {ι : Type*} (H : Set (Ambient n))
    (c : ι → Ambient n) (K : ι → Set (Ambient n)) (p : ℝ → ℝ) (t : ℝ) :
    physicalCapSlice H c K p t = sliceFluid H (physicalCapSite c K p t) := by
  ext u
  apply or_congr_right
  constructor
  · rintro ⟨hp, i, v, hv, rfl⟩
    exact mem_iUnion.mpr ⟨i, hp, v, hv, rfl⟩
  · intro hu
    obtain ⟨i, hp, v, hv, rfl⟩ := mem_iUnion.mp hu
    exact ⟨hp, i, v, hv, rfl⟩

private theorem capAmplitude_nonneg (lo hi width t : ℝ) : 0 ≤ capAmplitude lo hi width t :=
  le_max_right _ _

private theorem capAmplitude_le_one (lo hi width t : ℝ) : capAmplitude lo hi width t ≤ 1 :=
  max_le (min_le_right _ _) zero_le_one

private theorem mem_upperHalfSpace_closure_of_zero {n : ℕ} {x : Ambient (n+1)}
    (hx : x (Fin.last n) = 0) : x ∈ closure (upperHalfSpace n) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  refine ⟨down x (-ε/2), ?_, ?_⟩
  · change 0 < down x (-ε/2) (Fin.last n)
    rw [down_last, hx]
    linarith
  · rw [dist_comm, EuclideanSpace.dist_eq, Fin.sum_univ_castSucc]
    simp [down, dropLast, abs_of_pos hε, Real.sqrt_sq (show 0 ≤ ε/2 by positivity)]
    linarith

/-- A frozen open cap with supported predecessor sites. The assumptions on
the slices concern disjoint supports, depth from the walls, and exterior
balls for the isolated predecessor sites. -/
structure FrozenCapArray (n : ℕ) (ι : Type*) (a C : ℝ) where
  centers : ι → Ambient (n+1)
  prototypes : ι → Set (Ambient (n+1))
  footprint : ℝ → ι → Set (Ambient n)
  lo : ℝ
  hi : ℝ
  width : ℝ
  radius : ℝ
  width_pos : 0 < width
  radius_nonneg : 0 ≤ radius
  slope_bound : radius / width ≤ C
  center_height : ∀ i, centers i (Fin.last n) = 0
  prototype_open : ∀ i, IsOpen (prototypes i)
  prototype_radius : ∀ i u, u ∈ prototypes i → ‖u‖ ≤ radius
  disjoint : ∀ t, Pairwise (fun i j => Disjoint (footprint t i) (footprint t j))
  supported : ∀ t i u, u ∈ physicalCapSite centers prototypes (capAmplitude lo hi width) t i →
    dropLast u ∈ footprint t i
  wall_depth : ∀ t i u, u ∈ physicalCapSite centers prototypes (capAmplitude lo hi width) t i →
    -(infDist (dropLast u) (footprint t i)ᶜ / 8) ≤ u (Fin.last n)
  isolated_hole : ∀ t i u, u ∈ frontier
      (upperHalfSpace n ∪ physicalCapSite centers prototypes (capAmplitude lo hi width) t i) →
    u (Fin.last n) ≤ 0 → ∀ r > 0,
      ∃ z, dist z u ≤ r ∧ ball z (a*r) ⊆
        (upperHalfSpace n ∪ physicalCapSite centers prototypes (capAmplitude lo hi width) t i)ᶜ

namespace FrozenCapArray

noncomputable def domain {n : ℕ} {ι : Type*} {a C : ℝ} (F : FrozenCapArray n ι a C) :
    Set (Ambient ((n+1)+1)) :=
  sweptCap (upperHalfSpace n) F.centers F.prototypes (capAmplitude F.lo F.hi F.width)

theorem isOpen_domain {n : ℕ} {ι : Type*} {a C : ℝ} (F : FrozenCapArray n ι a C) :
    IsOpen F.domain := by
  apply sweptCap_open _ _ _ _ (isOpen_upperHalfSpace n) F.prototype_open
  exact ((continuous_id.sub continuous_const).min (continuous_const.sub continuous_id) |>.div_const
      F.width |>.min continuous_const |>.max continuous_const)

/-- The old vertical coordinate is bounded below independently of the
transverse location and the number of predecessor sites. -/
theorem lower_coordinate {n : ℕ} {ι : Type*} {a C : ℝ} (F : FrozenCapArray n ι a C)
    (x : Ambient ((n+1)+1)) (hx : x ∈ F.domain) :
    -F.radius ≤ x (Fin.castSucc (Fin.last n)) := by
  rcases hx with h | ⟨_, i, v, hv, heq⟩
  · have hpos : 0 < x (Fin.castSucc (Fin.last n)) := h
    linarith [F.radius_nonneg]
  · let α := capAmplitude F.lo F.hi F.width (x (Fin.last (n+1)))
    have ha₀ : 0 ≤ α := capAmplitude_nonneg ..
    have ha₁ : α ≤ 1 := capAmplitude_le_one ..
    have hvcoord : ‖v (Fin.last n)‖ ≤ ‖v‖ := PiLp.norm_apply_le v _
    have hvabs : |v (Fin.last n)| ≤ F.radius :=
      (Real.norm_eq_abs _ ▸ hvcoord).trans (F.prototype_radius i v hv)
    have hcoord : x (Fin.castSucc (Fin.last n)) = α * v (Fin.last n) := by
      change dropLast x (Fin.last n) = _
      simp [heq, F.center_height, α]
    rw [hcoord]
    have hvlo : -F.radius ≤ v (Fin.last n) := by
      linarith [neg_abs_le (v (Fin.last n))]
    calc
      -F.radius ≤ α * -F.radius := by
        simpa using mul_le_mul_of_nonpos_right ha₁ (neg_nonpos.mpr F.radius_nonneg)
      _ ≤ α * v (Fin.last n) := mul_le_mul_of_nonneg_left hvlo ha₀

/-- Supported slices, including the flat tips, supply frozen exterior
balls simultaneously on all the Brownian test shells. -/
theorem hole_scales {n : ℕ} {ι : Type*} {a C : ℝ} (F : FrozenCapArray n ι a C)
    (ha : 0 ≤ a) (ha₁ : a ≤ 1) (x : Ambient ((n+1)+1)) (hx : x ∈ frontier F.domain)
    {r L : ℝ} (hr : 0 < r) (hL : 1 ≤ L) (N : ℕ) :
    HoleScales F.domain x (min a (2/9)/(1+C)) r L N := by
  let H := upperHalfSpace n
  let p := capAmplitude F.lo F.hi F.width
  let t := x (Fin.last (n+1))
  have hc : ∀ i, (F.prototypes i).Nonempty → F.centers i ∈ closure H :=
    fun i _ => mem_upperHalfSpace_closure_of_zero (F.center_height i)
  have htag : dropLast x ∈ frontier (physicalCapSlice H F.centers F.prototypes p t) :=
    sweptCap_frontier_tag H F.centers F.prototypes F.radius_nonneg F.prototype_radius hc
      (isOpen_upperHalfSpace n) F.prototype_open F.lo F.hi F.width_pos hx
  have hheight : dropLast x (Fin.last n) ≤ 0 :=
    le_of_not_gt (fun hp => hx.2 (by
      rw [F.isOpen_domain.interior_eq]
      exact Or.inl hp))
  have hfixed : HoleScales (capSlice H F.centers F.prototypes p t) (dropLast x)
      (min a (2/9)) r L N := by
    rw [physicalCapSlice_eq_sliceFluid] at htag
    intro j _
    have hscale : 0 < r*L^j := mul_pos hr (pow_pos (zero_lt_one.trans_le hL) _)
    obtain ⟨z, hz, hh⟩ := disjoint_array_hole H (physicalCapSite F.centers F.prototypes p t)
      (F.footprint t) (fun _ h => le_of_lt h) (F.disjoint t) (F.supported t) (F.wall_depth t)
      (dropLast x) htag hheight hscale ha₁
      (fun i hi => F.isolated_hole t i _ hi hheight _ hscale)
    refine ⟨z, hz, ?_⟩
    have hphysical : ball z (min a (2/9)*(r*L^j)) ⊆
        (physicalCapSlice H F.centers F.prototypes p t)ᶜ := by
      rw [physicalCapSlice_eq_sliceFluid]
      exact hh
    have hclosure : Disjoint (ball z (min a (2/9)*(r*L^j)))
        (closure (physicalCapSlice H F.centers F.prototypes p t)) :=
      (disjoint_left.mpr (fun _ h h' => hphysical h h')).closure_right isOpen_ball
    rw [physicalCapSlice_closure H _ _ _ _ (capAmplitude_nonneg ..) hc] at hclosure
    exact hclosure.subset_compl_right.trans (compl_subset_compl.mpr subset_closure)
  have hswept := cap_hole_scales H F.centers F.prototypes F.radius_nonneg F.prototype_radius
    F.lo F.hi F.width F.width_pos F.domain
    (by
      intro y hy
      rcases hy with hy | ⟨_, hy⟩
      · exact Or.inl hy
      · exact Or.inr hy)
    x (min a (2/9)) r L N hfixed
  intro j hj
  obtain ⟨z, hz, hh⟩ := hswept j hj
  refine ⟨z, hz, (ball_subset_ball ?_).trans hh⟩
  have hden : 0 < 1 + F.radius/F.width :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg F.radius_nonneg F.width_pos.le)
  have hle : min a (2/9)/(1+C) ≤ min a (2/9)/(1+F.radius/F.width) :=
    div_le_div_of_nonneg_left (le_min ha (by norm_num)) hden (add_le_add_right F.slope_bound 1)
  exact mul_le_mul_of_nonneg_right hle (by positivity)

end FrozenCapArray
end ABG5
