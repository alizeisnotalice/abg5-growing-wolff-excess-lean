module

public import ABG5.FramePlanarFlux
public import ABG5.FrameResidualFlux

/-!
# Zero planar flux on the clipped frame cuts

At a grid cut inside its call box, the projected point lies in no emitted
open cube. The distance to that point bounds the depth in each placed
thin reset. The frontier over each cut is therefore a flat codimension-two
edge, which is null for the actual outward planar flux.
-/

@[expose] public section

namespace ABG5

open Harmonic MeasureTheory Metric Set Filter
open scoped ENNReal Topology

noncomputable section

private theorem frameCut_pitch_pos_of_mem {ι : Type*} [Fintype ι] [Nonempty ι]
    {b : Box ι} {x : ι → ℝ} (hx : x ∈ frameInterior b) : 0 < pitch b := by
  refine (Finset.lt_inf'_iff _).2 fun i _ => ?_
  linarith [(hx i).1, (hx i).2]

private theorem frameCut_subdivide_not_mem {ι : Type*} [Fintype ι] [Nonempty ι]
    {b : Box ι} (hb : ∀ i, 0 ≤ b.width i) {j : ι → ℕ} {x : ι → ℝ}
    (hx : x ∈ frameInterior (subdivide b j)) : x ∉ frameCoordinatePlanes b := by
  have hs := frameCut_pitch_pos_of_mem (frameInterior_subdivide_subset hb j hx)
  have hj := frameCut_pitch_pos_of_mem hx
  have h : x ∈ frameInterior b \ frameCoordinatePlanes b := by
    rw [frameInterior_sdiff_coordinatePlanes_eq_positive_children b hs]
    exact mem_iUnion.mpr ⟨⟨j, hj⟩, hx⟩
  exact h.2

private theorem frameCutAt_disjoint_cube {ι : Type*} [Fintype ι] [Nonempty ι]
    {b : Box ι} (hb : ∀ i, 0 ≤ b.width i) (w v : FrameWord ι) :
    Disjoint (frameInterior (frameBoxAt b w) ∩ frameCoordinatePlanes (frameBoxAt b w))
      (frameInterior (frameCubeAt b v)) := by
  induction w generalizing b v with
  | nil =>
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    have hchild : ∃ j, x ∈ frameInterior (subdivide b j) := by
      cases v with
      | nil =>
        rw [frameCubeAt_nil_eq_zero_cell hb] at hy
        exact ⟨0, hy⟩
      | cons j v =>
        have hb' : ∀ i, 0 ≤ (subdivide b j.val).width i := fun i => le_max_left _ _
        exact ⟨j.val, frameInterior_cube_subset hb' v hy⟩
    obtain ⟨j, hj⟩ := hchild
    exact frameCut_subdivide_not_mem hb hj hx.2
  | cons j w ih =>
    have hb' (i) : 0 ≤ (subdivide b j.val).width i := le_max_left _ _
    cases v with
    | nil =>
      refine Set.disjoint_left.mpr fun x hx hy => ?_
      rw [frameCubeAt_nil_eq_zero_cell hb] at hy
      have hxJ := frameInterior_boxAt_subset hb' w hx.1
      have hs := frameCut_pitch_pos_of_mem (frameInterior_subdivide_subset hb j.val hxJ)
      exact Set.disjoint_left.mp (framePositiveChildren_pairwise_disjoint hs j.property) hxJ hy
    | cons k v =>
      by_cases hjk : j = k
      · subst k
        exact ih hb' v
      · refine Set.disjoint_left.mpr fun x hx hy => ?_
        have hb'' (i) : 0 ≤ (subdivide b k.val).width i := le_max_left _ _
        have hxJ := frameInterior_boxAt_subset hb' w hx.1
        have hxK := frameInterior_cube_subset hb'' v hy
        have hs := frameCut_pitch_pos_of_mem (frameInterior_subdivide_subset hb j.val hxJ)
        have hne : j.val ≠ k.val := fun h => hjk (Subtype.ext h)
        exact Set.disjoint_left.mp (framePositiveChildren_pairwise_disjoint hs hne) hxJ hxK

/-- A clipped cut avoids every emitted open cube, including emissions at
ancestor, descendant and incomparable calls. -/
theorem frameAllCoordinatePlanes_disjoint_cube {ι : Type*} [Fintype ι] [Nonempty ι]
    {b : Box ι} (hb : ∀ i, 0 ≤ b.width i) (v : FrameWord ι) :
    Disjoint (frameAllCoordinatePlanes b) (frameInterior (frameCubeAt b v)) := by
  refine Set.disjoint_left.mpr fun x hx hv => ?_
  obtain ⟨w, hw⟩ := mem_iUnion.mp hx
  exact Set.disjoint_left.mp (frameCutAt_disjoint_cube hb w v) hw hv

private theorem frameCutAll_subset_interior {ι : Type*} [Fintype ι] [Nonempty ι]
    {b : Box ι} (hb : ∀ i, 0 ≤ b.width i) :
    frameAllCoordinatePlanes b ⊆ frameInterior b := by
  intro x hx
  obtain ⟨w, hw⟩ := mem_iUnion.mp hx
  exact frameInterior_boxAt_subset hb w hw.1

variable {d : ℕ}

/-- The physical cylinder over the countable clipped cuts of the frame. -/
def frameCutCylinder [NeZero d] (b : Box (Fin d)) : Set (Ambient (d+1)) :=
  {z | (dropLast z).ofLp ∈ frameAllCoordinatePlanes b}

/-- Coverage by placed thin reset supports at subzero fluid points
of the root frame. -/
def FrameThinResetSources [NeZero d] (F D : Set (Ambient (d+1))) (η : ℝ)
    (b : Box (Fin d)) : Prop :=
  ∀ z ∈ D ∩ frameCylinder b, planarHeight z < 0 →
    z ∉ F ∧ ∃ (word : FrameWord (Fin d)) (support : Set (Ambient (d+1))) (β : ℝ)
      (chart : ThinOutwardResetChart F D support β η),
      z ∈ support ∧
      (∀ u, planarHeight (chart.pose u) = planarHeight u) ∧
      (fun p : Ambient d => dropLast (chart.pose (horizontalLayer 0 p))) '' chart.base ⊆
        {p | p.ofLp ∈ frameInterior (frameCubeAt b word)}

private theorem frameCut_dist_sq (x y : Ambient (d+1)) :
    dist x y ^ 2 = dist (dropLast x) (dropLast y) ^ 2 +
      (planarHeight x - planarHeight y) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_castSucc, EuclideanSpace.dist_sq_eq]
  simp only [Real.dist_eq, sq_abs, planarHeight]
  rfl

private theorem frameCut_pose_foot_dropLast
    (pose : Ambient (d+1) ≃ᵢ Ambient (d+1))
    (hp : ∀ u, planarHeight (pose u) = planarHeight u) (u : Ambient (d+1)) :
    dropLast (pose (horizontalLayer 0 (dropLast u))) = dropLast (pose u) := by
  let foot := horizontalLayer 0 (dropLast u)
  have hFlat : planarHeight foot = 0 := horizontalLayer_height _ _
  have hProj : dropLast foot = dropLast u := dropLast_horizontalLayer _ _
  have h := frameCut_dist_sq (pose foot) (pose u)
  rw [pose.dist_eq, hp, hp, hFlat] at h
  have h' := frameCut_dist_sq foot u
  rw [hFlat, hProj, dist_self, zero_pow (by norm_num : (2:ℕ) ≠ 0), zero_add] at h'
  rw [h'] at h
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))

private theorem frameCut_resetWall_le_dist {Q : Set (Ambient d)}
    (pose : Ambient (d+1) ≃ᵢ Ambient (d+1))
    (hPose : ∀ u, planarHeight (pose u) = planarHeight u)
    (p : Ambient d)
    (hpOutside : p ∉ (fun q : Ambient d => dropLast (pose (horizontalLayer 0 q))) '' Q)
    (u : Ambient (d+1)) :
    resetWall Q u ≤ dist (dropLast (pose u)) p := by
  let w := pose.symm (horizontalLayer 0 p)
  have hwPose : pose w = horizontalLayer 0 p := pose.apply_symm_apply _
  have hwProj : dropLast (pose w) = p := by
    rw [hwPose]
    exact dropLast_horizontalLayer _ _
  have hwOutside : dropLast w ∉ Q := by
    intro hw
    apply hpOutside
    exact ⟨dropLast w, hw, (frameCut_pose_foot_dropLast pose hPose w).trans hwProj⟩
  let foot := horizontalLayer 0 (dropLast u)
  have hfProj : dropLast foot = dropLast u := dropLast_horizontalLayer _ _
  have hfZero : planarHeight (pose foot) = 0 := (hPose foot).trans (horizontalLayer_height _ _)
  have hfPoseProj : dropLast (pose foot) = dropLast (pose u) :=
    frameCut_pose_foot_dropLast pose hPose u
  calc
    resetWall Q u ≤ dist (dropLast u) (dropLast w) := infDist_le_dist_of_mem hwOutside
    _ = dist (dropLast foot) (dropLast w) := by rw [hfProj]
    _ ≤ dist foot w := dropLast_dist_le _ _
    _ = dist (pose foot) (horizontalLayer 0 p) := by rw [← hwPose, pose.dist_eq]
    _ = dist (dropLast (pose u)) p := by
      have h := frameCut_dist_sq (pose foot) (horizontalLayer 0 p)
      have hpHeight : planarHeight (horizontalLayer 0 p) = 0 := horizontalLayer_height _ _
      have hpProj : dropLast (horizontalLayer 0 p) = p := dropLast_horizontalLayer _ _
      rw [hfZero, hpHeight, hpProj, hfPoseProj, sub_self, zero_pow (by norm_num : (2:ℕ) ≠ 0),
        add_zero] at h
      exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp h

/-- At every frame cut, the depth of nearby perturbed fluid is bounded
by its horizontal distance to that fixed cut point. -/
theorem frameCut_lower_height_of_placed_thin_reset_charts [NeZero d]
    {F D : Set (Ambient (d+1))} {η : ℝ} (hη : 0 ≤ η)
    {b : Box (Fin d)} (hb : ∀ i, 0 ≤ b.width i)
    (hSources : FrameThinResetSources F D η b) {p : Ambient d}
    (hp : p.ofLp ∈ frameAllCoordinatePlanes b) {z : Ambient (d+1)}
    (hz : z ∈ D ∩ frameCylinder b) :
    -(η * dist (dropLast z) p) ≤ planarHeight z := by
  by_cases hzNeg : planarHeight z < 0
  · obtain ⟨hzF, word, support, β, chart, hzS, hPose, hBase⟩ := hSources z hz hzNeg
    have hpOutside : p ∉ (fun q : Ambient d =>
        dropLast (chart.pose (horizontalLayer 0 q))) '' chart.base := by
      intro hpImage
      exact Set.disjoint_left.mp (frameAllCoordinatePlanes_disjoint_cube hb word) hp
        (hBase hpImage)
    rw [chart.support_eq] at hzS
    obtain ⟨u, hu, rfl⟩ := hzS
    have hWall := frameCut_resetWall_le_dist chart.pose hPose p hpOutside u
    rw [hPose]
    exact (neg_le_neg (mul_le_mul_of_nonneg_left hWall hη)).trans (chart.thin u hu hz.1 hzF)
  · exact (neg_nonpos.mpr (mul_nonneg hη dist_nonneg)).trans (le_of_not_gt hzNeg)

/-- On the projected cuts the frontier of the outward domain is flat. -/
theorem planarHeight_eq_zero_on_frameCut_frontier [NeZero d]
    {F D : Set (Ambient (d+1))} (hD : IsOpen D) (hUpper : upperHalfSpace d ⊆ D)
    {η : ℝ} (hη : 0 ≤ η) {b : Box (Fin d)} (hb : ∀ i, 0 ≤ b.width i)
    (hSources : FrameThinResetSources F D η b)
    {z : Ambient (d+1)} (hz : z ∈ frameCutCylinder b ∩ frontier D) :
    planarHeight z = 0 := by
  have hFront := hz.2
  rw [frontier, hD.interior_eq] at hFront
  have hUpperHeight : planarHeight z ≤ 0 := le_of_not_gt fun h => hFront.2 (hUpper h)
  have hLowerHeight : 0 ≤ planarHeight z := by
    by_contra! hzNeg
    let p := dropLast z
    let V := frameCylinder b ∩ {x : Ambient (d+1) |
      planarHeight x < -(η * dist (dropLast x) p)}
    have hV : IsOpen V := (isOpen_frameCylinder b).inter (isOpen_lt continuous_planarHeight
      (continuous_const.mul ((continuous_dropLast d).dist continuous_const)).neg)
    have hzFrame : z ∈ frameCylinder b := frameCutAll_subset_interior hb hz.1
    have hzV : z ∈ V := ⟨hzFrame, by simpa [p] using hzNeg⟩
    obtain ⟨x, hxV, hxD⟩ := mem_closure_iff.mp hFront.1 V hV hzV
    exact (not_lt_of_ge (frameCut_lower_height_of_placed_thin_reset_charts hη hb hSources
      hz.1 ⟨hxD, hxV.1⟩)) hxV.2
  exact hUpperHeight.antisymm hLowerHeight

/-- The clipped cut set is measurable in the literal projected coordinates. -/
theorem measurableSet_frameAllCoordinatePlanes {ι : Type*} [Fintype ι] [Nonempty ι]
    (b : Box ι) : MeasurableSet (frameAllCoordinatePlanes b) := by
  classical
  unfold frameAllCoordinatePlanes
  apply MeasurableSet.iUnion
  intro word
  refine (isOpen_frameInterior _).measurableSet.inter ?_
  unfold frameCoordinatePlanes
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun k =>
    (isClosed_eq (continuous_apply i) continuous_const).measurableSet

variable {n : ℕ}

/-- Codimension-two affine planes have zero actual outward planar entrance
flux under the bilateral phase model. Pass the tube width to zero inside
each finite ball and cover the entire plane by countably many balls. -/
theorem planarEntranceMeasure_affine_codim_two_null {K M τ : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    {D : Set (Ambient ((n+1)+1))} (hD : IsOpen D)
    (hShape : OutwardPhaseModels (n+1) K M τ D)
    (V : Submodule ℝ (Ambient ((n+1)+1))) (hCodim : 2 ≤ Module.finrank ℝ Vᗮ)
    (o : Ambient ((n+1)+1)) :
    planarEntranceMeasure hD {z | z-o ∈ V} = 0 := by
  obtain ⟨C, γ, _, hγ, hTube⟩ := uniform_phase_planar_affine_tube_decay
    (n := n) hK hM hτ hτK
  obtain ⟨floor, hFloor⟩ := hShape.lower
  let μ := planarEntranceMeasure hD
  let _ := (planarEntranceMeasure_distributionalFlux hD hShape.upper
    (H := -floor) (by simpa only [neg_neg] using hFloor)).1
  let edge : Set (Ambient ((n+1)+1)) := {z | z-o ∈ V}
  have hLocal (R : ℝ) (hR : 0 < R) : μ (edge ∩ ball 0 R) = 0 := by
    have hLimit : Tendsto (fun u : ℝ => C * u ^ γ * μ.real (ball 0 (2*R)))
        (𝓝[>] 0) (𝓝 0) := by
      have h := ((Real.continuous_rpow_const hγ.le).continuousAt (x := (0:ℝ))).tendsto
      rw [Real.zero_rpow hγ.ne'] at h
      simpa only [mul_zero, zero_mul] using
        ((h.const_mul C).mul_const (μ.real (ball 0 (2*R)))).mono_left nhdsWithin_le_nhds
    have hU : ∀ᶠ u : ℝ in 𝓝[>] 0, u < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
    have hLe : μ.real (edge ∩ ball 0 R) ≤ 0 := by
      apply ge_of_tendsto hLimit
      filter_upwards [(eventually_mem_nhdsWithin (s := Ioi (0:ℝ))), hU] with u hu hu₁
      have hu' : 0 < u := hu
      have hSub : edge ∩ ball 0 R ⊆ entryTube edge (u*R) ∩ ball 0 R := by
        intro x hx
        refine ⟨?_, hx.2⟩
        change infDist x edge < u*R
        rw [infDist_zero_of_mem hx.1]
        exact mul_pos hu' hR
      exact (measureReal_mono hSub
        (measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne)).trans
        (hTube hD hShape V hCodim o 0 R hR u hu' hu₁)
    have hFin : μ (edge ∩ ball 0 R) ≠ ∞ :=
      measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne
    rw [← ofReal_measureReal hFin, le_antisymm hLe measureReal_nonneg, ENNReal.ofReal_zero]
  have hCover : edge ⊆ ⋃ k : ℕ, edge ∩ ball 0 ((k:ℝ)+1) := by
    intro x hx
    obtain ⟨k, hk⟩ := exists_nat_gt (dist x 0)
    exact mem_iUnion.mpr ⟨k, hx, hk.trans (by linarith)⟩
  exact measure_mono_null hCover (measure_iUnion_null (fun k : ℕ => hLocal ((k:ℝ)+1) (by positivity)))

private def frameCutEdgeOrigin (i : Fin (n+1)) (wall : ℝ) : Ambient ((n+1)+1) :=
  horizontalLayer 0 (EuclideanSpace.single i wall)

/-- The actual planar entrance flux has no mass on all projected clipped
coordinate cuts of the given frame. -/
theorem frameCutCylinder_planarEntranceMeasure_eq_zero {K M τ η : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    {F D : Set (Ambient ((n+1)+1))} (hD : IsOpen D)
    (hShape : OutwardPhaseModels (n+1) K M τ D) (hη : 0 ≤ η)
    {b : Box (Fin (n+1))} (hb : ∀ i, 0 ≤ b.width i)
    (hSources : FrameThinResetSources F D η b) :
    planarEntranceMeasure hD (frameCutCylinder b) = 0 := by
  obtain ⟨floor, hFloor⟩ := hShape.lower
  let μ := planarEntranceMeasure hD
  have hSupport : μ (frameCutCylinder b) = μ (frameCutCylinder b ∩ frontier D) :=
    measure_congr ((planarEntranceMeasure_ae_frontier hD hShape.upper hFloor).mono
      (fun _ hz => ⟨fun hx => ⟨hx, hz⟩, And.left⟩))
  let W := FrameWord (Fin (n+1)) × Fin (n+1) × ℕ
  let wall (q : W) : ℝ := (frameBoxAt b q.1).corner q.2.1 + (q.2.2:ℝ)*pitch (frameBoxAt b q.1)
  let edge (q : W) : Set (Ambient ((n+1)+1)) :=
    {z | z - frameCutEdgeOrigin q.2.1 (wall q) ∈ pyramidWallDirection q.2.1}
  have hCover : frameCutCylinder b ∩ frontier D ⊆ ⋃ q : W, edge q := by
    intro z hz
    have hHeight := planarHeight_eq_zero_on_frameCut_frontier hD hShape.upper hη hb hSources hz
    obtain ⟨word, hw⟩ := mem_iUnion.mp hz.1
    obtain ⟨i, hi⟩ := mem_iUnion.mp hw.2
    obtain ⟨k, hk⟩ := mem_iUnion.mp hi
    let q : W := (word, i, k)
    have hWall : z i.castSucc = wall q := hk
    have hCoord : (frameCutEdgeOrigin i (wall q)) i.castSucc = wall q := by
      simp [frameCutEdgeOrigin, horizontalLayer, EuclideanSpace.single, Fin.snoc_castSucc]
    have hLast : (frameCutEdgeOrigin i (wall q)) (Fin.last (n+1)) = 0 :=
      horizontalLayer_height _ _
    have hOrigin : pyramidWallOrigin (frameCutEdgeOrigin i (wall q)) 0 i true =
        frameCutEdgeOrigin i (wall q) := by simp [pyramidWallOrigin, EuclideanSpace.single]
    refine mem_iUnion.mpr ⟨q, ?_⟩
    change z - frameCutEdgeOrigin i (wall q) ∈ pyramidWallDirection i
    rw [← hOrigin]
    change z ∈ pyramidWallEdge (frameCutEdgeOrigin i (wall q)) 0 i true
    rw [mem_pyramidWallEdge_iff, hCoord, hLast]
    change z (Fin.last (n+1)) = 0 at hHeight
    exact ⟨by simpa using hWall, hHeight⟩
  rw [hSupport]
  exact measure_mono_null hCover (measure_iUnion_null fun q : W =>
    planarEntranceMeasure_affine_codim_two_null hK hM hτ hτK hD hShape
      (pyramidWallDirection q.2.1) (pyramidWallDirection_codim q.2.1)
      (frameCutEdgeOrigin q.2.1 (wall q)))

/-- The same null cut statement for the projected planar entrance measure
that acts on the residual-tree frame boxes. -/
theorem projected_planarEntranceMeasure_frameAllCoordinatePlanes_eq_zero {K M τ η : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    {F D : Set (Ambient ((n+1)+1))} (hD : IsOpen D)
    (hShape : OutwardPhaseModels (n+1) K M τ D) (hη : 0 ≤ η)
    {b : Box (Fin (n+1))} (hb : ∀ i, 0 ≤ b.width i)
    (hSources : FrameThinResetSources F D η b) :
    ((planarEntranceMeasure hD).map (fun z => (dropLast z).ofLp))
        (frameAllCoordinatePlanes b) = 0 := by
  have hMap : Measurable (fun z : Ambient ((n+1)+1) => (dropLast z).ofLp) :=
    ((PiLp.continuous_ofLp 2 _).comp (continuous_dropLast (n+1))).measurable
  rw [Measure.map_apply hMap (measurableSet_frameAllCoordinatePlanes b)]
  exact frameCutCylinder_planarEntranceMeasure_eq_zero hK hM hτ hτK hD hShape hη hb hSources

end

end ABG5
