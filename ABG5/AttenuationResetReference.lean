module

public import ABG5.TiltedAttenuationRootLaw
public import ABG5.OutwardReferenceScore

/-!
# Geometry of a mounted unit-root attenuation

The frozen cap and the first-generation maps preserve the same thin root.
Nesting then confines the whole lower support. The closed wall inequality
forces the frontier at every omitted projection to lie on the plane.
-/

@[expose] public section

namespace ABG5

open Filter Harmonic MeasureTheory Metric Set
open scoped ENNReal Topology

noncomputable section

namespace ResetMotion

variable {n : ℕ} {X I : Type*} [TopologicalSpace X]
  (G : ResetMotion ((n+1)+1) X I)

/-- The frozen insertion and positive first-generation maps preserve the
root with thinner aperture. These are tests on the mounted prototype and
its site placements. -/
structure UnitRootGeometry (η : ℝ) : Prop where
  base : G.base = upperHalfSpace (n+1)
  mounted : G.Mounted
  frozen_inside : ∀ t, G.piece t [] ⊆ resetDoublePyramid (frameUnitOpenCube (n+1)) η
  child_inside : ∀ t i, 0 < G.ratio t i →
    G.wordMap t [i] '' resetDoublePyramid (frameUnitOpenCube (n+1)) η ⊆
      resetDoublePyramid (frameUnitOpenCube (n+1)) η

theorem base_subset_fluid (t : X) : G.base ⊆ G.fluid t := by
  intro z hz
  rw [G.fluid_eq_motionDomain]
  exact Or.inl hz

/-- The entire infinite lower domain is in the thin root, using only
the first-generation placements and the frozen insertion. -/
theorem UnitRootGeometry.lower_subset {η : ℝ} (h : G.UnitRootGeometry η) (t : X) :
    G.fluid t \ upperHalfSpace (n+1) ⊆ resetDoublePyramid (frameUnitOpenCube (n+1)) η := by
  intro z hz
  by_cases hzP : z ∈ G.piece t []
  · exact h.frozen_inside t hzP
  have hzF : z ∉ G.base ∪ G.piece t [] := by
    rw [h.base]
    exact fun hz' => hz'.elim hz.2 hzP
  obtain ⟨i, hi⟩ := mem_iUnion.mp
    (G.fluid_diff_frozen_subset_first_apertures t _ (h.frozen_inside t) (h.child_inside t) ⟨hz.1, hzF⟩)
  exact G.wordAperture_subset t _ (h.child_inside t) [i] hi

/-- The uniform lower support is compact inside a single closed coordinate
box, since the mounted shadow gives a common lower height. -/
theorem UnitRootGeometry.compact_lower {η : ℝ} (h : G.UnitRootGeometry η) (t : X) :
    IsCompact (closure (G.fluid t \ upperHalfSpace (n+1))) := by
  let H := G.heightBound / (1-G.contraction)
  let coord : Fin ((n+1)+1) → Set ℝ :=
    Fin.lastCases (Icc (-H) 0) (fun _ => Icc 0 1)
  let B : Set (Ambient ((n+1)+1)) := WithLp.toLp 2 '' Set.pi univ coord
  have hB : IsCompact B := by
    apply IsCompact.image _ (PiLp.continuous_toLp 2 _)
    refine isCompact_univ_pi fun j => ?_
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa [coord] using (isCompact_Icc (a := -H) (b := 0))
    · simpa [coord] using (isCompact_Icc (a := (0:ℝ)) (b := 1))
  have hLower : G.fluid t \ upperHalfSpace (n+1) ⊆ B := by
    intro z hz
    have hzP := h.lower_subset G t hz
    have hzQ : dropLast z ∈ frameUnitOpenCube (n+1) := by
      have hh := resetDoublePyramid_subset_resetWallCylinder (frameUnitOpenCube (n+1))
        (IsometryEquiv.refl _) η ⟨z, hzP, rfl⟩
      change z ∈ id '' (dropLast ⁻¹' frameUnitOpenCube (n+1)) at hh
      rwa [image_id] at hh
    refine ⟨z.ofLp, fun j _ => ?_, WithLp.toLp_ofLp 2 z⟩
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [coord, Fin.lastCases_last]
      exact ⟨G.lower_height_of_planar_base h.base h.mounted t hz.1, le_of_not_gt hz.2⟩
    · simp only [coord, Fin.lastCases_castSucc]
      exact ⟨(hzQ i).1.le, (hzQ i).2.le⟩
  exact hB.of_isClosed_subset isClosed_closure (closure_minimal hLower hB.isClosed)

/-- The wall inequality on the lower perturbation persists under closure. -/
theorem UnitRootGeometry.closed_lower_thin {η : ℝ} (h : G.UnitRootGeometry η) (t : X) :
    closure (G.fluid t \ upperHalfSpace (n+1)) ⊆
      {z | |z (Fin.last (n+1))| ≤ η * resetWall (frameUnitOpenCube (n+1)) z} := by
  refine closure_minimal ?_ ?_
  · intro z hz
    change |z (Fin.last (n+1))| ≤ η * resetWall (frameUnitOpenCube (n+1)) z
    exact le_of_lt (show |z (Fin.last (n+1))| < η * resetWall (frameUnitOpenCube (n+1)) z
      from h.lower_subset G t hz)
  exact isClosed_le (PiLp.continuous_apply 2 _ _).abs
    (continuous_const.mul ((continuous_infDist_pt _).comp (continuous_dropLast (n+1))))

/-- A frontier point strictly below the plane comes from the closure of the
lower perturbation, where the open flat fluid contributes no points. -/
theorem lower_frontier_mem_closure_diff (t : X) {z : Ambient ((n+1)+1)}
    (hz : z ∈ frontier (G.fluid t)) (hNeg : z (Fin.last (n+1)) < 0) :
    z ∈ closure (G.fluid t \ upperHalfSpace (n+1)) := by
  let S : Set (Ambient ((n+1)+1)) := {w | w (Fin.last (n+1)) < 0}
  have hS : IsOpen S := isOpen_lt (PiLp.continuous_apply 2 _ _) continuous_const
  have he : S ∩ G.fluid t ⊆ G.fluid t \ upperHalfSpace (n+1) :=
    fun y hx => ⟨hx.2, fun hp => (not_lt_of_ge (show y (Fin.last (n+1)) ≤ 0 from hx.1.le)) hp⟩
  exact closure_mono he (hS.inter_closure ⟨hNeg, frontier_subset_closure hz⟩)

/-- Every boundary point outside the root observation cylinder is on the
flat base plane. In particular no vertical wall of the root acquires
extra nonplanar frontier. -/
theorem UnitRootGeometry.frontier_subset_root_or_plane {η : ℝ}
    (h : G.UnitRootGeometry η) (t : X) :
    frontier (G.fluid t) ⊆ frameCylinder (initialRootBox (n+1)) ∪
      {z | z.ofLp (Fin.last (n+1)) = 0} := by
  intro z hz
  have hNonpos : z (Fin.last (n+1)) ≤ 0 := by
    apply le_of_not_gt
    intro hpos
    have hz' := hz
    rw [frontier, (G.open_fluid t).interior_eq] at hz'
    have hBase : z ∈ G.base := by rw [h.base]; exact hpos
    exact hz'.2 (G.base_subset_fluid t hBase)
  rcases eq_or_lt_of_le hNonpos with he | hNeg
  · exact Or.inr he
  · left
    have hWall := h.closed_lower_thin G t (G.lower_frontier_mem_closure_diff t hz hNeg)
    rw [attenuationRootCylinder_eq_resetWallCylinder]
    refine ⟨z, ?_, rfl⟩
    change dropLast z ∈ frameUnitOpenCube (n+1)
    by_contra hzOut
    have hZero : resetWall (frameUnitOpenCube (n+1)) z = 0 := infDist_zero_of_mem hzOut
    change |z (Fin.last (n+1))| ≤ η * resetWall (frameUnitOpenCube (n+1)) z at hWall
    rw [hZero, mul_zero] at hWall
    exact (abs_pos.mpr hNeg.ne).not_ge hWall

end ResetMotion

section Reference

local notation "Amplitude" => Icc (0 : ℝ) 1

/-- An outward physical family in its chosen coordinates defines the
reference used by the marked forward recursion. -/
def OutwardReference.of_physical_attenuation {k : ℕ} (D : Amplitude → Set (Space k))
    (hOpen : ∀ t, IsOpen (D t)) (hConn : ∀ t, IsPreconnected (D t))
    (hUpper : ∀ t, upperHalfSpace (k+2) ⊆ D t)
    (hCompact : ∀ t, IsCompact (closure (D t \ upperHalfSpace (k+2))))
    (hZero : D ⟨0, by simp⟩ = upperHalfSpace (k+2))
    (p : Space k) (hp : p ∈ upperHalfSpace (k+2))
    (hScore : Continuous (fun t : Amplitude => wolff (D t) p)) :
    OutwardReference k (Fin.last (k+2)) where
  domain t := if ht : t ∈ Icc (0:ℝ) 1 then D ⟨t,ht⟩ else upperHalfSpace (k+2)
  pole _ := p
  geometry t ht := by
    rw [dite_eq_left ht]
    exact ⟨hOpen ⟨t,ht⟩, hConn ⟨t,ht⟩, hUpper ⟨t,ht⟩, hCompact ⟨t,ht⟩, hp⟩
  continuous_score := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine hScore.congr fun t => ?_
    change wolff (D t) p =
      wolff (if ht : t.val ∈ Icc (0:ℝ) 1 then D ⟨t.val,ht⟩ else upperHalfSpace (k+2)) p
    rw [dite_eq_left t.property]
  score_zero := by
    rw [dite_eq_left (show (0:ℝ) ∈ Icc 0 1 by simp), hZero]
    exact wolff_coordinate_halfSpace_zero (Fin.last (k+2)) hp

/-- Mounting supplies the physical reference, with all caps vanishing at
zero amplitude. -/
def OutwardReference.of_mounted_unit_attenuation {k : ℕ} {I : Type*}
    (G : ResetMotion ((k+2)+1) Amplitude I) {η : ℝ} (hRoot : G.UnitRootGeometry η)
    (hZero : G.amplitude ⟨0, by simp⟩ = 0)
    (hConn : ∀ t, IsPreconnected (G.fluid t)) (p : Space k) (hp : p ∈ upperHalfSpace (k+2))
    (hScore : Continuous (fun t : Amplitude => wolff (G.fluid t) p)) :
    OutwardReference k (Fin.last (k+2)) :=
  OutwardReference.of_physical_attenuation G.fluid G.open_fluid hConn
    (fun t => hRoot.base ▸ G.base_subset_fluid t) (hRoot.compact_lower G)
    ((G.fluid_eq_base_of_amplitude_zero hZero).trans hRoot.base) p hp hScore

end Reference

end
end ABG5
