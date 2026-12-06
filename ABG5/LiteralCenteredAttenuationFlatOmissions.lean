module

public import ABG5.LiteralCenteredAttenuationNullOmissions
public import ABG5.FlatFrameFrozenAEOmissions

/-! Measured outer-frame omission with the actual positive-clock labels. -/

@[expose] public section

namespace ABG5

open Harmonic MeasureTheory Metric Set

noncomputable section

local notation "Amplitude" => Icc (0 : ℝ) 1

variable {n : ℕ} {Sites Edges Faces : Type*} {A L : ℝ}
  {P : FixedTerminalPrototype (n+1) Sites Edges L}

local notation "E" => Ambient ((n+1)+1)
local notation "P₀" => frameUnitOpenCube (n+1)
local notation "Label" => AttenuationLabel (n+1) Sites

/-- A certified relative Whitney box of a positive raw cube gives the
literal positive-clock outer site with that precise label. -/
theorem attenuationFlatSite_support_subset_positiveUnion (x : Amplitude)
    (m : InitialFrameLabel (n+1)) (w : FrameWord (Fin (n+1))) {b : ℝ}
    {minLevel k : ℕ} {i : Grid (n+1)}
    (hRaw : 0 < frameCubeSide (initialFrameBox x.val m.val) w)
    (hMax : FrameWhitneyMaximal minLevel k i A) :
    resetDoublePyramid (frameWhitneyBase (frameCubeAt (initialFrameBox x.val m.val) w).corner
      (frameCubeSide (initialFrameBox x.val m.val) w) k i) b ⊆
      ⋃ j : {j : Label // 0 < attenuationClockSide P A minLevel x.val j},
        attenuationRootSiteSupport P x.val b j.val := by
  intro z hz
  let j : AttenuationFlatSite (n+1) := ⟨m,w,k,i⟩
  have hActive : attenuationRootSiteActive A minLevel x.val (.inl j : Label) := ⟨hMax,hRaw⟩
  have hPos : 0 < attenuationClockSide P A minLevel x.val (.inl j : Label) := by
    rw [attenuationClockSide_eq_of_active P hActive]
    exact mul_pos hRaw (resetOctadicSide_pos k)
  exact mem_iUnion.mpr ⟨⟨.inl j,hPos⟩,hz⟩

/-- On the genuine outer cylinders the frozen phase's frontier is
planar. The proof treats collapsed mask labels by their empty interior. -/
theorem attenuationFrozen_outer_frontier_height_zero (x : Amplitude)
    (m : InitialFrameLabel (n+1)) (cap : Set E)
    (hCapOpen : IsOpen cap) {η : ℝ} (hη : 0 ≤ η) (hCapThin : cap ⊆ resetDoublePyramid P₀ η)
    {z : E} (hz : z ∈ frontier (attenuationWorldFrozen x.val cap) ∩
      frameCylinder (initialFrameBox x.val m.val)) : z (Fin.last (n+1)) = 0 := by
  apply attenuationFrozen_frontier_height_zero_outside_center x cap hCapOpen hη hCapThin hz.1
  intro h
  rw [← initialFrameBox_center] at h
  exact Set.disjoint_left.mp (initialFrameBox_pairwise_disjoint x.property m.property) hz.2 h

private theorem mem_resetPyramid_of_mem_frameWhitneyPhysicalBox
    {c : Fin (n+1) → ℝ} {s a : ℝ} (hs : 0 < s) (ha : 0 < a)
    {k : ℕ} {i : Grid (n+1)} {z : E}
    (hBase : (dropLast z).ofLp ∈ frameInterior (frameWhitneyPhysicalBox c s k i))
    (hz : z (Fin.last (n+1)) = 0) :
    z ∈ resetDoublePyramid (frameWhitneyBase c s k i) a := by
  let B := frameWhitneyBase c s k i
  let C := frameWhitneyPhysicalBox c s k i
  have hEq : B = (fun p : Ambient (n+1) => p.ofLp) ⁻¹' frameInterior C := by
    ext v
    change v ∈ B ↔ v.ofLp ∈ frameInterior C
    change v ∈ B ↔ v.ofLp ∈ frameInterior (frameWhitneyPhysicalBox c s k i)
    rw [frameWhitneyPhysicalBox_eq_projected_base c hs]
    exact ((WithLp.ofLp_injective 2).mem_set_image).symm
  have hOpen : IsOpen B := by
    rw [hEq]
    exact (isOpen_frameInterior _).preimage (PiLp.continuous_ofLp 2 _)
  have hNonempty : Bᶜ.Nonempty := by
    refine ⟨WithLp.toLp 2 C.corner,?_⟩
    rw [hEq]
    intro h
    exact (lt_irrefl (C.corner 0)) (h 0).1
  have hB : dropLast z ∈ B := hEq.symm ▸ hBase
  have hClear : 0 < infDist (dropLast z) Bᶜ :=
    (hOpen.isClosed_compl.notMem_iff_infDist_pos hNonempty).mp (by simpa using hB)
  change |z (Fin.last (n+1))| < a*infDist (dropLast z) Bᶜ
  rw [hz,abs_zero]
  exact mul_pos ha hClear

/-- Countable planar raw and relative Whitney walls account for all
finite-depth exceptions. The actual raw residual contraction accounts
for the remaining infinite branches. -/
theorem planarEntranceMeasure_flatFrozen_uncovered_eq_zero_of_installed
    {D F U : Set E} (hD : IsOpen D) (b : Box (Fin (n+1))) (hs : 0 < pitch b)
    (hTwo : ∃ c, ∀ i, b.width i = pitch b ∨ b.width i = c)
    {K M τ η a : ℝ} (hShape : OutwardPhaseModels (n+1) K M τ D)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hη : 0 ≤ η) (ha : 0 < a) (hA : 0 < A) (minLevel : ℕ)
    (hSources : ∀ w : FrameWord (Fin (n+1)), FrameThinResetSources F D η (frameBoxAt b w))
    (hFlat : ∀ z ∈ frontier F ∩ frameCylinder b, z (Fin.last (n+1)) = 0)
    (hInstalled : ∀ (w : FrameWord (Fin (n+1))) (k : ℕ) (i : Grid (n+1)),
      0 < frameCubeSide b w → FrameWhitneyMaximal minLevel k i A →
      resetDoublePyramid (frameWhitneyBase (frameCubeAt b w).corner (frameCubeSide b w) k i) a ⊆ U) :
    planarEntranceMeasure hD ((frontier F ∩ frameCylinder b) \ U) = 0 := by
  let p (z : E) := (dropLast z).ofLp
  let W := FrameWord (Fin (n+1)) × ℕ × Fin (n+1) × ℤ
  let wall (q : W) := (frameCubeAt b q.1).corner q.2.2.1 +
    frameCubeSide b q.1 * ((q.2.2.2 : ℝ) * resetOctadicSide q.2.1)
  let cuts (q : W) := (frozenPlanarCoordinateCut q.2.2.1 (wall q)).points
  have hb (i : Fin (n+1)) : 0 ≤ b.width i :=
    hs.le.trans (Finset.inf'_le _ (Finset.mem_univ i))
  have hRaw : planarEntranceMeasure hD (p ⁻¹' frameRawExceptional b) = 0 :=
    planarEntranceMeasure_frameRawExceptional_eq_zero hK hM hτ hτK hη hD hShape b hs hTwo
      (fun w hw => frameHeightEnvelope_of_placed_thin_reset_charts hD hShape.upper hη _ hw (hSources w))
  have hCut : planarEntranceMeasure hD (frameCutCylinder b) = 0 :=
    frameCutCylinder_planarEntranceMeasure_eq_zero hK hM hτ hτK hD hShape hη hb (hSources [])
  have hGrid : planarEntranceMeasure hD (⋃ q, cuts q) = 0 :=
    measure_iUnion_null fun q =>
      (frozenPlanarCoordinateCut q.2.2.1 (wall q)).planarEntranceMeasure_eq_zero hD hShape hK hM hτ hτK
  apply measure_mono_null _ (measure_union_null (measure_union_null hRaw hCut) hGrid)
  intro z hz
  have hHeight := hFlat z hz.1
  by_cases hzCut : p z ∈ frameAllCoordinatePlanes b
  · exact Or.inl (Or.inr hzCut)
  by_cases hzCube : p z ∈ ⋃ w : FrameWord (Fin (n+1)), frameInterior (frameCubeAt b w)
  · obtain ⟨w,hw⟩ := mem_iUnion.mp hzCube
    have hSide : 0 < frameCubeSide b w := by
      have h := hw (0 : Fin (n+1))
      change (frameCubeAt b w).corner 0 < p z 0 ∧
        p z 0 < (frameCubeAt b w).corner 0 + frameCubeSide b w at h
      linarith [h.1,h.2]
    by_cases hg : ∃ (k : ℕ) (i : Fin (n+1)) (m : ℤ),
        p z i = (frameCubeAt b w).corner i +
          frameCubeSide b w * ((m : ℝ) * resetOctadicSide k)
    · obtain ⟨k,i,m,h⟩ := hg
      exact Or.inr (mem_iUnion.mpr ⟨(w,k,i,m),mem_frozenPlanarCoordinateCut hHeight h⟩)
    · push Not at hg
      obtain ⟨k,i,hi,hp⟩ := exists_mem_frameWhitneyPhysicalBox_of_mem_raw
        (b := frameCubeAt b w) hSide (fun _ => rfl) hA minLevel hw hg
      exact (hz.2 (hInstalled w k i hSide hi
        (mem_resetPyramid_of_mem_frameWhitneyPhysicalBox hSide ha hp hHeight))).elim
  · exact Or.inl (Or.inl ⟨hz.1.2,fun h => h.elim hzCube hzCut⟩)

variable [Fintype Faces] (packing : FixedTerminalFacePacking P Faces)
  (hA : 0 < A) (minLevel : ℕ)
  (cap : Set (Ambient ((n+1)+1))) (hOpen : IsOpen cap)
  (center : Sites → Ambient ((n+1)+1))
  (turn : Sites → Ambient ((n+1)+1) ≃ₗᵢ[ℝ] Ambient ((n+1)+1))
  {R D C q : ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D) (hC : 0 ≤ C)
  (hCap : ∀ z ∈ cap, ‖z‖ ≤ R)
  (hFlatBound : ∀ x : ℝ, ∀ i : AttenuationFlatSite (n+1), ‖attenuationFrameCenteredOffset x i‖ ≤ D)
  (hCenterBound : ∀ i, ‖center i - attenuationUnitCenter (n+1)‖ ≤ C)
  (hq : q < 1) (hSides : ∀ i, P.side i ∈ Icc (0 : ℝ) q)
  (hLevel : resetOctadicSide minLevel ≤ q)

local notation "G" => centeredAttenuationMotion packing hA minLevel cap hOpen center turn
  hR hD hC hCap hFlatBound hCenterBound hq hSides hLevel


/-- On every positive-width outer call, the raw and relative terminal
supports see the actual flux. The collapsed calls have empty cylinders. -/
theorem centeredAttenuationMotion_outer_frozen_omission_null
    (x : Amplitude) (m : InitialFrameLabel (n+1)) {b η K M τ : ℝ}
    (hb : 0 < b) (hη : 0 ≤ η)
    (hShape : OutwardPhaseModels (n+1) K M τ ((G).centeredWorldDomain x))
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (worldCap : Set E) (hWorldOpen : IsOpen worldCap)
    (hCapThin : worldCap ⊆ resetDoublePyramid P₀ η)
    (hSources : ∀ w : FrameWord (Fin (n+1)),
      FrameThinResetSources (attenuationWorldFrozen x.val worldCap) ((G).centeredWorldDomain x)
        η (frameBoxAt (initialFrameBox x.val m.val) w)) :
    planarEntranceMeasure ((G).isOpen_centeredWorldDomain x)
      ((frontier (attenuationWorldFrozen x.val worldCap) ∩ frameCylinder (initialFrameBox x.val m.val)) \
        (⋃ i : {i : Label // 0 < attenuationClockSide P A minLevel x.val i},
          attenuationRootSiteSupport P x.val b i.val)) = 0 := by
  by_cases hs : 0 < pitch (initialFrameBox x.val m.val)
  · exact planarEntranceMeasure_flatFrozen_uncovered_eq_zero_of_installed
      ((G).isOpen_centeredWorldDomain x) _ hs (initialFrameBox_two_widths x.val m.val)
      hShape hK hM hτ hτK hη hb hA minLevel hSources
      (fun _ hz => attenuationFrozen_outer_frontier_height_zero x m worldCap hWorldOpen hη hCapThin hz)
      (fun w k i hRaw hMax => attenuationFlatSite_support_subset_positiveUnion x m w hRaw hMax)
  · rw [initialFrameCylinder_eq_empty_of_pitch_zero m.val hs, inter_empty, empty_sdiff, measure_empty]

/-- The centered actual root omission is null at each amplitude, with
no geometric assumption on residual infinite outer branches. -/
theorem centeredAttenuationMotion_root_omission_null [Countable Label]
    {I : Type*} [Countable I] (x : Amplitude)
    {b η K M τ : ℝ} (hη : 0 < η) (hηb : 2*η < b)
    (hLayout : (G).CenteredFirstGeneration x b η)
    (hThin : (G).fluid x \ upperHalfSpace (n+1) ⊆ closedThinPyramid 0 1 η)
    (hShape : OutwardPhaseModels (n+1) K M τ ((G).fluid x))
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (worldCap : Set E) (hWorldOpen : IsOpen worldCap)
    (hWorld : cap = (fun z => z - attenuationUnitCenter (n+1)) '' worldCap)
    (hCapThin : worldCap ⊆ resetDoublePyramid P₀ η)
    (hCentralSite : ∀ j, (fun z => center j + P.side j • turn j z) ''
      resetDoublePyramid (terminalUnitBase (n+1)) b = P.support j)
    (cut : I → TerminalAffineCut ((n+1)+1))
    (hPositive : ∀ j, (P.support j).Nonempty → 0 < P.side j)
    (hCover : (frontier (upperHalfSpace (n+1) ∪ worldCap) ∩ frameCylinder (initialRootBox (n+1))) \
      (⋃ s, P.support s) ⊆ ⋃ j, (cut j).points) :
    planarEntranceMeasure ((G).open_fluid x)
      ((G).wordBoundaryCell x (resetDoublePyramid (sweepUnitBase (n+1)) b) [] \
        (⋃ i, (G).wordBoundaryCell x (resetDoublePyramid (sweepUnitBase (n+1)) b) [i])) = 0 := by
  have hb : 0 < b := by linarith
  have hCapWorld : worldCap ⊆ frameCylinder (initialRootBox (n+1)) := by
    intro z hz
    rw [attenuationRootCylinder_eq_resetWallCylinder]
    exact resetDoublePyramid_subset_resetWallCylinder _ (IsometryEquiv.refl _) η ⟨z,hCapThin hz,rfl⟩
  apply centeredAttenuationMotion_root_omission_null_of_outer packing hA minLevel cap hOpen
    center turn hR hD hC hCap hFlatBound hCenterBound hq hSides hLevel x hη hηb hLayout hShape
    hK hM hτ hτK worldCap hWorldOpen hWorld hCapThin hCentralSite cut hPositive hCover
  intro m
  exact centeredAttenuationMotion_outer_frozen_omission_null packing hA minLevel cap hOpen
    center turn hR hD hC hCap hFlatBound hCenterBound hq hSides hLevel x m hb hη.le
    (hShape.horizontalTranslate (centeredAttenuationMidpoint (n+1))) hK hM hτ hτK
    worldCap hWorldOpen hCapThin (fun w =>
      centeredAttenuationMotion_worldFrameThinResetSources packing hA minLevel cap hOpen
        center turn hR hD hC hCap hFlatBound hCenterBound hq hSides hLevel x m w hb hη.le
        hLayout hThin worldCap hWorld hCapWorld hCentralSite)

end

end ABG5
