module

public import ABG5.LiteralCenteredFrameSources
public import ABG5.G26FrozenPrototype

/-! Literal transport of the central cuts and planar ternary frame seams. -/

@[expose] public section

namespace ABG5

noncomputable section

open Harmonic Metric MeasureTheory Set

variable {n : ℕ}
local notation "E" => Ambient ((n+1)+1)
local notation "Q" => frameUnitOpenCube (n+1)
local notation "Amplitude" => Icc (0 : ℝ) 1

def centerBaseOffset (x : ℝ) : E :=
  horizontalLayer 0 (WithLp.toLp 2 fun _ => initialFrameOffset x)

/-- The positive-amplitude physical homothety in the literal world coordinates. -/
def centralPlacementHomeomorph {x : ℝ} (hx : 0 < x) : E ≃ₜ E :=
  exitSimilarity (centerBaseOffset x) hx (LinearIsometryEquiv.refl ℝ E)

theorem centralPlacementHomeomorph_apply {x : ℝ} (hx : 0 < x) (z : E) :
    centralPlacementHomeomorph hx z = centralAttenuationPlacement x z := by
  simp [centralPlacementHomeomorph, centerBaseOffset, centralAttenuationPlacement]

theorem centralPlacementHomeomorph_mem_centerCylinder {x : ℝ} (hx : 0 < x) (z : E) :
    centralPlacementHomeomorph hx z ∈ frameCylinder (initialCenterBox x (n+1)) ↔
      z ∈ frameCylinder (initialRootBox (n+1)) := by
  rw [centralPlacementHomeomorph_apply]
  change (∀ i : Fin (n+1), initialFrameOffset x < (centralAttenuationPlacement x z) i.castSucc ∧
    (centralAttenuationPlacement x z) i.castSucc < initialFrameOffset x+x) ↔
      (∀ i : Fin (n+1), 0 < z i.castSucc ∧ z i.castSucc < 0+1)
  apply forall_congr'
  intro i
  simp only [centralAttenuationPlacement, horizontalLayer, PiLp.add_apply, PiLp.smul_apply,
    Fin.snoc_castSucc, smul_eq_mul, add_lt_add_iff_left, zero_add]
  constructor
  · intro h
    exact ⟨pos_of_mul_pos_right (by linarith [h.1]) hx.le,
      lt_of_mul_lt_mul_left (by simpa using h.2) hx.le⟩
  · intro h
    exact ⟨by linarith [mul_pos hx h.1], by simpa using mul_lt_mul_of_pos_left h.2 hx⟩

theorem centralPlacementHomeomorph_image_frozen {x : ℝ} (hx : 0 < x) (cap : Set E) :
    centralPlacementHomeomorph hx '' (upperHalfSpace (n+1) ∪ cap) =
      attenuationWorldFrozen x cap := by
  rw [attenuationWorldFrozen, ite_eq_left hx, image_union]
  have hUpper : centralPlacementHomeomorph hx '' upperHalfSpace (n+1) = upperHalfSpace (n+1) := by
    ext z
    obtain ⟨y,rfl⟩ := (centralPlacementHomeomorph hx).surjective z
    rw [(centralPlacementHomeomorph hx).injective.mem_set_image, centralPlacementHomeomorph_apply]
    exact (centralAttenuationPlacement_mem_upperHalfSpace hx y).symm
  rw [hUpper]
  congr 1

/-- The central affine cut at a positive amplitude is transported by the
literal cap homothety. At amplitude zero it is unused. -/
def attenuationScaledCentralCut (x : ℝ) (cut : TerminalAffineCut ((n+1)+1)) :
    TerminalAffineCut ((n+1)+1) :=
  if hx : 0 < x then cut.map (LinearEquiv.smulOfNeZero ℝ E x hx.ne') (centerBaseOffset x)
  else cut

theorem attenuationScaledCentralCut_points {x : ℝ} (hx : 0 < x)
    (cut : TerminalAffineCut ((n+1)+1)) :
    (attenuationScaledCentralCut x cut).points = centralPlacementHomeomorph hx '' cut.points := by
  rw [attenuationScaledCentralCut, dite_eq_left hx, TerminalAffineCut.points_map]
  congr 1

private theorem zero_height_of_mem_upper_frontier {z : E}
    (hz : z ∈ frontier (upperHalfSpace (n+1))) : z (Fin.last (n+1)) = 0 := by
  have hClosed : IsClosed {y : E | 0 ≤ y (Fin.last (n+1))} :=
    isClosed_le continuous_const (PiLp.continuous_apply 2 _ _)
  have hIncl : upperHalfSpace (n+1) ⊆ {y : E | (0:ℝ) ≤ y (Fin.last (n+1))} := by
    intro y hy
    change (0:ℝ) ≤ y (Fin.last (n+1))
    exact (show (0:ℝ) < y (Fin.last (n+1)) from hy).le
  have hLow : (0:ℝ) ≤ z (Fin.last (n+1)) :=
    closure_minimal hIncl hClosed (frontier_subset_closure hz)
  rw [(isOpen_upperHalfSpace (n+1)).frontier_eq] at hz
  exact (le_of_not_gt hz.2).antisymm hLow

/-- Outside the open central cylinder the true frozen frontier is
literally planar, including the zero-width central case. -/
theorem attenuationFrozen_frontier_height_zero_outside_center (x : Amplitude)
    (cap : Set E) (hCapOpen : IsOpen cap) {η : ℝ} (hη : 0 ≤ η)
    (hCapThin : cap ⊆ resetDoublePyramid Q η)
    {z : E} (hz : z ∈ frontier (attenuationWorldFrozen x.val cap))
    (hOutside : z ∉ frameCylinder (initialCenterBox x.val (n+1))) :
    z (Fin.last (n+1)) = 0 := by
  by_cases hx : 0 < x.val
  · let e : E ≃ₜ E := centralPlacementHomeomorph hx
    obtain ⟨y,rfl⟩ := e.surjective z
    have hBack : y ∈ frontier (upperHalfSpace (n+1) ∪ cap) := by
      have he := centralPlacementHomeomorph_image_frozen hx cap
      rw [← he, ← e.image_frontier] at hz
      exact e.injective.mem_set_image.mp hz
    have hNot : dropLast y ∉ Q := by
      intro h
      apply hOutside
      apply (centralPlacementHomeomorph_mem_centerCylinder hx y).mpr
      simpa [frameCylinder,frameInterior,initialRootBox,frameUnitOpenCube] using h
    have hBound := frontier_thin_of_resetDoublePyramid hη
      ((isOpen_upperHalfSpace (n+1)).union hCapOpen) subset_union_left
      (fun _ h => hCapThin (h.1.resolve_left h.2)) hBack
    rw [show resetWall Q y = 0 from infDist_zero_of_mem hNot, mul_zero, abs_nonpos_iff] at hBound
    rw [show e y = centralAttenuationPlacement x.val y from centralPlacementHomeomorph_apply hx y]
    simp [centralAttenuationPlacement,horizontalLayer,PiLp.add_apply,PiLp.smul_apply,hBound]
  · rw [attenuationWorldFrozen, ite_eq_right hx, union_empty] at hz
    exact zero_height_of_mem_upper_frontier hz

variable {Sites Edges I : Type*} {A L : ℝ}
  {P : FixedTerminalPrototype (n+1) Sites Edges L}

/-- The center part of the world frozen omission is covered exactly by
the scaled original central cuts. No support with zero clock is used. -/
theorem attenuationFrozen_center_omission_subset_cuts (x : Amplitude)
    (cap : Set E) {b : ℝ} {minLevel : ℕ}
    (cut : I → TerminalAffineCut ((n+1)+1))
    (hPositive : ∀ j, (P.support j).Nonempty → 0 < P.side j)
    (hCover : (frontier (upperHalfSpace (n+1) ∪ cap) ∩ frameCylinder (initialRootBox (n+1))) \
      (⋃ s, P.support s) ⊆ ⋃ j, (cut j).points) :
    (frontier (attenuationWorldFrozen x.val cap) ∩ frameCylinder (initialCenterBox x.val (n+1))) \
      (⋃ i : {i : AttenuationLabel (n+1) Sites // 0 < attenuationClockSide P A minLevel x.val i},
        attenuationRootSiteSupport P x.val b i.val) ⊆
      ⋃ j, (attenuationScaledCentralCut x.val (cut j)).points := by
  intro z hz
  have hx : 0 < x.val := by
    by_contra! h
    have hzero : x.val = 0 := le_antisymm h x.property.1
    have he := hz.1.2
    change (dropLast z).ofLp ∈ frameInterior (initialCenterBox x.val (n+1)) at he
    rw [hzero, initialCenterBox_zero] at he
    exact he
  let e : E ≃ₜ E := centralPlacementHomeomorph hx
  obtain ⟨y,rfl⟩ := e.surjective z
  have hyFront : y ∈ frontier (upperHalfSpace (n+1) ∪ cap) := by
    have he := hz.1.1
    rw [← centralPlacementHomeomorph_image_frozen hx cap, ← e.image_frontier] at he
    exact e.injective.mem_set_image.mp he
  have hyRoot := (centralPlacementHomeomorph_mem_centerCylinder hx y).mp hz.1.2
  have hyOmit : y ∉ ⋃ s, P.support s := by
    intro hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    have hClock : 0 < attenuationClockSide P A minLevel x.val (Sum.inr j) :=
      mul_pos hx (hPositive j ⟨y,hj⟩)
    apply hz.2
    refine mem_iUnion.mpr ⟨⟨.inr j,hClock⟩,y,hj,?_⟩
    exact (centralPlacementHomeomorph_apply hx y).symm
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hCover ⟨⟨hyFront,hyRoot⟩,hyOmit⟩)
  refine mem_iUnion.mpr ⟨j,?_⟩
  rw [attenuationScaledCentralCut_points hx]
  exact mem_image_of_mem _ hj

/-- A horizontal coordinate seam and the plane of height zero intersect
in an affine cut of ambient codimension two. -/
def frozenPlanarCoordinateCut (i : Fin (n+1)) (v : ℝ) : TerminalAffineCut ((n+1)+1) :=
  ⟨pyramidWallDirection i, horizontalLayer 0 (EuclideanSpace.single i v), pyramidWallDirection_codim i⟩

theorem mem_frozenPlanarCoordinateCut {i : Fin (n+1)} {v : ℝ} {z : E}
    (hz : z (Fin.last (n+1)) = 0) (hi : z i.castSucc = v) :
    z ∈ (frozenPlanarCoordinateCut i v).points := by
  let p := horizontalLayer 0 (EuclideanSpace.single i v)
  have hp : pyramidWallOrigin p 0 i true = p := by simp [pyramidWallOrigin,EuclideanSpace.single]
  change z-p ∈ pyramidWallDirection i
  rw [← hp]
  change z ∈ pyramidWallEdge p 0 i true
  rw [mem_pyramidWallEdge_iff]
  simp [p,planeEmbed,EuclideanSpace.single,hi,hz]

/-- Every ternary seam of the original unit frame is a true planar
affine cut, including seams which coincide at amplitude zero. -/
theorem attenuationFrozen_frameSeams_subset_cuts (x : Amplitude) (cap : Set E)
    (hCapOpen : IsOpen cap) {η : ℝ} (hη : 0 ≤ η) (hCapThin : cap ⊆ resetDoublePyramid Q η) :
    {z ∈ frontier (attenuationWorldFrozen x.val cap) |
      (dropLast z).ofLp ∈ initialFrameSeams x.val (n+1)} ⊆
      ⋃ q : Fin (n+1) × Bool, (frozenPlanarCoordinateCut q.1
        (if q.2 then 1-initialFrameOffset x.val else initialFrameOffset x.val)).points := by
  intro z hz
  obtain ⟨i,hi⟩ := hz.2
  have hNot : z ∉ frameCylinder (initialCenterBox x.val (n+1)) := by
    intro h
    have h' := h i
    change initialFrameOffset x.val < z i.castSucc ∧ z i.castSucc < initialFrameOffset x.val+x.val at h'
    change z i.castSucc = initialFrameOffset x.val ∨ z i.castSucc = 1-initialFrameOffset x.val at hi
    rcases hi with hh | hh
    · linarith [h'.1]
    · dsimp [initialFrameOffset] at hh h'
      linarith [h'.2]
  have hZero := attenuationFrozen_frontier_height_zero_outside_center x cap hCapOpen hη hCapThin hz.1 hNot
  rcases hi with hi | hi
  · exact mem_iUnion.mpr ⟨(i,false), mem_frozenPlanarCoordinateCut hZero hi⟩
  · exact mem_iUnion.mpr ⟨(i,true), mem_frozenPlanarCoordinateCut hZero hi⟩


/-- A cap frontier bounded by a strictly thinner root is observed
completely in the marked aperture, even though the root cylinder is taller. -/
theorem frozenCentralCyl_omission_of_aperture {F : Set E} {b B : ℝ} {S U : Set E}
    (hBb : B < b)
    (hThin : ∀ z ∈ frontier F, |z (Fin.last (n+1))| ≤ B*resetWall Q z)
    (hCover : (frontier F ∩ resetDoublePyramid Q b) \ S ⊆ U) :
    (frontier F ∩ frameCylinder (initialRootBox (n+1))) \ S ⊆ U := by
  intro z hz
  have hzB : dropLast z ∈ Q := by
    have h := hz.1.2
    simpa [frameCylinder,frameInterior,initialRootBox,frameUnitOpenCube] using h
  have hOpen : IsOpen Q := by
    have hEq : Q = ⋂ i : Fin (n+1), {y : Ambient (n+1) | 0 < y i ∧ y i < 1} := by
      ext y
      simp [frameUnitOpenCube]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)).inter
        (isOpen_lt (PiLp.continuous_apply 2 _ i) continuous_const)
  have hCompl : Qᶜ.Nonempty :=
    ⟨0, fun h => by simpa using (h (0 : Fin (n+1))).1⟩
  have hPos : 0 < resetWall Q z :=
    (hOpen.isClosed_compl.notMem_iff_infDist_pos hCompl).mp (by simpa using hzB)
  exact hCover ⟨⟨hz.1.1,(hThin z hz.1.1).trans_lt (mul_lt_mul_of_pos_right hBb hPos)⟩,hz.2⟩

/-- Assemble the actual measured null omission. All central and ternary
seams are genuine affine cuts. Infinite raw frame branches are handled
by the separate actual exterior-frame null estimate. -/
theorem attenuationFrozen_omission_null_of_outer_null [Countable I]
    {D : Set E} (hD : IsOpen D) (x : Amplitude) (cap : Set E)
    {b η K M τ : ℝ} (hη : 0 ≤ η)
    (hCapOpen : IsOpen cap) (hCapThin : cap ⊆ resetDoublePyramid Q η)
    (hShape : OutwardPhaseModels (n+1) K M τ D)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (minLevel : ℕ) (cut : I → TerminalAffineCut ((n+1)+1))
    (hPositive : ∀ j, (P.support j).Nonempty → 0 < P.side j)
    (hCover : (frontier (upperHalfSpace (n+1) ∪ cap) ∩ frameCylinder (initialRootBox (n+1))) \
      (⋃ s, P.support s) ⊆ ⋃ j, (cut j).points)
    (hOuter : ∀ m : InitialFrameLabel (n+1),
      planarEntranceMeasure hD
        ((frontier (attenuationWorldFrozen x.val cap) ∩ frameCylinder (initialFrameBox x.val m.val)) \
          (⋃ i : {i : AttenuationLabel (n+1) Sites // 0 < attenuationClockSide P A minLevel x.val i},
            attenuationRootSiteSupport P x.val b i.val)) = 0) :
    planarEntranceMeasure hD ((frontier (attenuationWorldFrozen x.val cap) ∩ resetDoublePyramid Q b) \
      (⋃ i : {i : AttenuationLabel (n+1) Sites // 0 < attenuationClockSide P A minLevel x.val i},
        attenuationRootSiteSupport P x.val b i.val)) = 0 := by
  let F := attenuationWorldFrozen x.val cap
  let U := ⋃ i : {i : AttenuationLabel (n+1) Sites // 0 < attenuationClockSide P A minLevel x.val i},
    attenuationRootSiteSupport P x.val b i.val
  let C := (frontier F ∩ frameCylinder (initialCenterBox x.val (n+1))) \ U
  let S := {z ∈ frontier F | (dropLast z).ofLp ∈ initialFrameSeams x.val (n+1)}
  let O (m : InitialFrameLabel (n+1)) := (frontier F ∩ frameCylinder (initialFrameBox x.val m.val)) \ U
  have hC : planarEntranceMeasure hD C = 0 :=
    measure_mono_null (attenuationFrozen_center_omission_subset_cuts x cap cut hPositive hCover)
      (measure_iUnion_null fun j =>
        (attenuationScaledCentralCut x.val (cut j)).planarEntranceMeasure_eq_zero hD hShape hK hM hτ hτK)
  have hS : planarEntranceMeasure hD S = 0 :=
    measure_mono_null (attenuationFrozen_frameSeams_subset_cuts x cap hCapOpen hη hCapThin)
      (measure_iUnion_null fun q : Fin (n+1) × Bool => (frozenPlanarCoordinateCut q.1
        (if q.2 then 1-initialFrameOffset x.val else initialFrameOffset x.val)).planarEntranceMeasure_eq_zero
          hD hShape hK hM hτ hτK)
  have hR : resetDoublePyramid Q b ⊆ frameCylinder (initialRootBox (n+1)) := by
    have h := resetDoublePyramid_subset_resetWallCylinder Q (IsometryEquiv.refl _) b
    change id '' resetDoublePyramid Q b ⊆ resetWallCylinder Q (IsometryEquiv.refl _) at h
    rwa [image_id, ← attenuationRootCylinder_eq_resetWallCylinder] at h
  apply measure_mono_null _ (measure_union_null (measure_union_null hC hS) (measure_iUnion_null hOuter))
  intro z hz
  by_cases hCenter : z ∈ frameCylinder (initialCenterBox x.val (n+1))
  · exact Or.inl (Or.inl ⟨⟨hz.1.1,hCenter⟩,hz.2⟩)
  by_cases hSeam : (dropLast z).ofLp ∈ initialFrameSeams x.val (n+1)
  · exact Or.inl (Or.inr ⟨hz.1.1,hSeam⟩)
  have hFlat : (dropLast z).ofLp ∈ ⋃ m : InitialFrameLabel (n+1),
      frameInterior (initialFrameBox x.val m.val) := by
    rw [initialFrameBox_flat_cover x.property]
    exact ⟨⟨hR hz.1.2,hSeam⟩,hCenter⟩
  obtain ⟨m,hm⟩ := mem_iUnion.mp hFlat
  exact Or.inr (mem_iUnion.mpr ⟨m,⟨⟨hz.1.1,hm⟩,hz.2⟩⟩)

end

end ABG5
