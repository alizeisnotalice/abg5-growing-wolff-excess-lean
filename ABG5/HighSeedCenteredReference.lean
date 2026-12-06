module

public import ABG5.HighSeedCenteredAlignment
public import ABG5.G26PolyhedralCarving

@[expose] public section

namespace ABG5.HighSeedReference

open ABG4.PhysicalMixedLayout Harmonic Metric Set
open scoped Topology

noncomputable section

variable {t : Ambient 2 → ℝ} {B : GeneratorBounds t}

abbrev G26PositiveInitialSeed.frozenPhase (s : G26PositiveInitialSeed B) : Set (Ambient 3) :=
  initialArray B (resetOctadicSide_pos s.q) (tunableCollarWitness s.collar s.radius)
    s.signs s.flips s.depth

abbrev G26PositiveInitialSeed.worldChart (s : G26PositiveInitialSeed B) (i : s.root.panels) :
    TiltedTerminalChart 2 := initialSeed_worldChart (s.root.chart i)

abbrev G26PositiveInitialSeed.worldFrozen (s : G26PositiveInitialSeed B) : Set (Ambient 3) :=
  upperHalfSpace 2 ∪ g26WorldCap s.frozenPhase s.root.capWidth

local notation "shift" => IsometryEquiv.addLeft (attenuationUnitCenter 2)

theorem G26PositiveInitialSeed.worldFrozen_eq_image (s : G26PositiveInitialSeed B) :
    s.worldFrozen = shift '' s.frozenPhase := by
  change upperHalfSpace 2 ∪ g26WorldCap s.frozenPhase s.root.capWidth = _
  rw [← g26WorldCap_phase_eq]
  change shift '' (upperHalfSpace 2 ∪ initialTunableCap s.frozenPhase s.root.capWidth) = _
  rw [s.root.frozen_eq]

theorem initialSeed_worldChart_patch (c : TiltedTerminalChart 2) :
    (initialSeed_worldChart c).physicalPatch = shift '' c.physicalPatch := by
  rw [TiltedTerminalChart.physicalPatch,TiltedTerminalChart.physicalPatch,image_image]
  rfl

theorem G26PositiveInitialSeed.worldChart_signed (s : G26PositiveInitialSeed B) (i : s.root.panels) :
    (s.worldChart i).InsidePositive s.worldFrozen := by
  intro v hv
  obtain ⟨r,hr,hLocal⟩ := s.root.chart_signed i v hv
  refine ⟨r,hr,fun z hz => ?_⟩
  change shift ((s.root.chart i).pose z) ∈ s.worldFrozen ↔ _
  rw [s.worldFrozen_eq_image,(shift).injective.mem_set_image]
  exact hLocal z hz

theorem G26PositiveInitialSeed.worldChart_disjoint (s : G26PositiveInitialSeed B) :
    Pairwise fun i j => Disjoint (s.worldChart i).physicalPatch (s.worldChart j).physicalPatch := by
  intro i j hij
  rw [initialSeed_worldChart_patch,initialSeed_worldChart_patch]
  exact Disjoint.image (s.root.chart_disjoint hij) (shift).injective.injOn (subset_univ _) (subset_univ _)

abbrev G26PositiveInitialSeed.worldSeam (s : G26PositiveInitialSeed B)
    (j : TerminalSeamIndex s.root.test) : TerminalAffineCut 3 :=
  (terminalSeam s.root.test j).isometricImage shift

theorem G26PositiveInitialSeed.worldChart_cover (s : G26PositiveInitialSeed B) :
    frontier s.worldFrozen ∩ resetDoublePyramid (frameUnitOpenCube 2) s.η ⊆
      (⋃ i, (s.worldChart i).physicalPatch) ∪ ⋃ j, (s.worldSeam j).points := by
  intro x hx
  obtain ⟨z,rfl⟩ := (shift).surjective x
  have hFr : shift z ∈ frontier (shift '' s.frozenPhase) := s.worldFrozen_eq_image ▸ hx.1
  change (shift).toHomeomorph z ∈ frontier ((shift).toHomeomorph '' s.frozenPhase) at hFr
  rw [← (shift).toHomeomorph.image_frontier] at hFr
  have hzF : z ∈ frontier s.frozenPhase := ((shift).injective.mem_set_image).mp hFr
  have hMove : shift '' resetDoublePyramid (sweepUnitBase 2) s.η =
      resetDoublePyramid (frameUnitOpenCube 2) s.η := by
    change (fun y : Ambient 3 => attenuationUnitCenter 2+y) '' resetDoublePyramid (sweepUnitBase 2) s.η = _
    simpa only [terminalUnitBase_eq_sweepUnitBase] using (image_translate_terminalUnitPyramid (n := 1) s.η)
  have hzP : z ∈ resetDoublePyramid (sweepUnitBase 2) s.η :=
    ((shift).injective.mem_set_image).mp (hMove.symm ▸ hx.2)
  have hηR : s.η ≤ 1/4 := by linarith [s.thin_lt,s.aperture_eq]
  have hzW : z ∈ initialRootAperture := by
    change z ∈ rootDoublePyramid (0 : Ambient 3) 1 (1/4)
    rw [← initialResetDoublePyramid_eq_rootDoublePyramid (by norm_num : (0:ℝ) < 1/4)]
    exact resetDoublePyramid_mono_aperture _ hηR hzP
  rcases s.root.chart_cover ⟨hzF,hzW⟩ with hMark | hSeam
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hMark
    exact Or.inl (mem_iUnion.mpr ⟨i,by rw [initialSeed_worldChart_patch]; exact mem_image_of_mem shift hi⟩)
  · obtain ⟨j,hj⟩ := mem_iUnion.mp hSeam
    exact Or.inr (mem_iUnion.mpr ⟨j,by rw [TerminalAffineCut.points_isometricImage]; exact mem_image_of_mem shift hj⟩)

theorem G26PositiveInitialSeed.chart_hasFlatGerm (s : G26PositiveInitialSeed B)
    (i : s.root.panels) {x : Ambient 3} (hx : x ∈ (s.root.chart i).physicalPatch) :
    HasFlatGerm s.frozenPhase x := by
  let e := (s.root.chart i).pose
  obtain ⟨v,hv,rfl⟩ := hx
  obtain ⟨r,hr,hLocal⟩ := s.root.chart_signed i v hv
  have hGerm : signedGerm s.frozenPhase (e '' upperHalfSpace 2) (e (resetFrameBasePoint v)) := by
    refine ⟨r,hr,?_⟩
    ext y
    obtain ⟨z,rfl⟩ := e.surjective y
    by_cases hz : z ∈ ball (resetFrameBasePoint v) r
    · have hy : e z ∈ ball (e (resetFrameBasePoint v)) r := by rwa [mem_ball,e.dist_eq]
      simp only [mem_inter_iff,e.injective.mem_set_image,hy,and_true]
      change e z ∈ s.frozenPhase ↔ 0 < z (Fin.last 2)
      exact hLocal z hz
    · have hy : e z ∉ ball (e (resetFrameBasePoint v)) r := by rwa [mem_ball,e.dist_eq]
      simp [hy]
  exact ⟨e,hGerm.mem_frontier_iff.mp (s.root.chart_patch i ⟨v,hv,rfl⟩).1,hGerm⟩

abbrev G26PositiveInitialSeed.WorldSite (s : G26PositiveInitialSeed B) :=
  G26TerminalSites s.worldChart s.A (s.q+s.depth)

abbrev G26PositiveInitialSeed.CenteredLiteral (s : G26PositiveInitialSeed B) :=
  G26LiteralChartReferenceData 0 s.η (g26CenteredCap s.frozenPhase s.root.capWidth)
    (horizontalTranslate (centeredAttenuationMidpoint 2) s.pole)
    s.worldChart s.A s.b (s.q+s.depth) s.K s.M s.τ

set_option maxHeartbeats 1000000 in
/-- The supplied-terminal constructor on the translated native atlas.
At one fixed depth the input cuts need only enclose the exact world
supports with their own site-width factor. -/
theorem G26PositiveInitialSeed.exists_centeredLiteral_of_fixedCuts (s : G26PositiveInitialSeed B)
    {E : Type*} [Fintype E] (cut : E → TerminalAffineCut 3) {L : ℝ} (hL : 0 < L)
    (hNear : ∀ (j : s.WorldSite) z, z ∈ j.support s.b →
      ∃ e y, y ∈ (cut e).points ∧ dist z y < L*j.width) :
    Nonempty s.CenteredLiteral := by
  let F := s.frozenPhase
  let _ : Fintype s.root.panels := @Fintype.ofFinite _ s.root.panels_finite
  have hb : 0 < s.b := by rw [s.aperture_eq]; norm_num
  have hK : 0 < s.K := zero_lt_three.trans_le s.phase_K_ge
  have hUniform : UniformPhaseModel (upperHalfSpace 2 ∪ g26CenteredCap F s.root.capWidth) s.K := by
    change UniformPhaseModel (upperHalfSpace 2 ∪ initialTunableCap F s.root.capWidth) s.K
    rw [s.root.frozen_eq]
    exact s.root.frozen_model
  obtain ⟨_,hInside,hDis,_⟩ := g26WorldCap_signedTerminalGeometry (n := 1)
    (chart := s.worldChart) (minLevel := s.q+s.depth) F
    s.root.clearance_pos s.root.capWidth_pos.le hK hb s.thin_pos.le s.root.capWidth_lt
    s.root.fit s.root.disk hUniform s.worldChart_signed s.worldChart_disjoint
  have hBox : resetDoublePyramid (frameUnitOpenCube 2) s.η ⊆ frameCylinder (initialRootBox 2) := by
    have h := resetDoublePyramid_subset_resetWallCylinder (frameUnitOpenCube 2) (IsometryEquiv.refl _) s.η
    change id '' resetDoublePyramid (frameUnitOpenCube 2) s.η ⊆
      resetWallCylinder (frameUnitOpenCube 2) (IsometryEquiv.refl _) at h
    rwa [image_id,← attenuationRootCylinder_eq_resetWallCylinder] at h
  obtain ⟨P,hPsupport,hPwidth,⟨packing⟩⟩ :=
    TiltedTerminalSite.exists_fixedTerminalFacePacking (chart := s.worldChart) (minLevel := s.q+s.depth)
      (by decide : 0 < 2)
      s.root.clearance_pos hb s.root.chart_bound cut (fun j => (hInside j).trans hBox) hNear hDis
  have hFit : s.b ≤ s.η*s.A := s.root.fit.trans <|
    mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (by linarith [s.thin_pos] : 0 < 1+s.η)).mpr
        (by nlinarith [sq_nonneg s.η,s.root.capWidth_pos])) s.root.clearance_pos.le
  have hp : horizontalTranslate (centeredAttenuationMidpoint 2) s.pole ∈ upperHalfSpace 2 := by
    change 0 < (horizontalTranslate (centeredAttenuationMidpoint 2) s.pole) (Fin.last 2)
    rw [horizontalTranslate_height]
    exact s.pole_upper
  exact exists_g26_literal_centered_reference_data_of_terminal_charts (k := 0) F
    s.root.frozen_model.isOpen s.root.capWidth_pos s.root.clearance_pos s.root.capWidth_lt
    s.thin_lt hFit s.root.disk s.root.fit s.phase_K_ge s.root.phase_M s.root.phase_τ_pos
    s.root.phase_τ_bound s.root.reset_small s.root.phase_small hUniform s.root.level_pos
    s.worldChart hL packing hPsupport hPwidth s.worldChart_signed s.worldChart_disjoint
    s.worldSeam s.worldChart_cover _ hp

end
end ABG5.HighSeedReference
