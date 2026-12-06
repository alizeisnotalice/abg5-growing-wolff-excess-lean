module

public import ABG5.CenteredAttenuationWorldAddress

@[expose] public section

namespace ABG5

open Filter Harmonic MeasureTheory Set
open scoped ENNReal

noncomputable section

local notation "Amplitude" => Icc (0 : ℝ) 1

variable {n : ℕ} {Sites Edges Faces : Type*} {A L : ℝ}
  {P : FixedTerminalPrototype (n+1) Sites Edges L}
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
local notation "Q" => sweepUnitBase (n+1)
local notation "T" => horizontalTranslate (centeredAttenuationMidpoint (n+1))
local notation "Label" => AttenuationLabel (n+1) Sites

/-- The physical singleton aperture is the prescribed site on the same
clock. A zero clock removes only its own aperture. -/
theorem centeredAttenuationMotion_worldAperture_eq (x : Amplitude) (b : ℝ) (i : Label)
    (hCentral : ∀ j, (fun z => center j + P.side j • turn j z) ''
      resetDoublePyramid (terminalUnitBase (n+1)) b = P.support j) :
    (G).centeredWorldAperture x b [i] =
      if 0 < attenuationClockSide P A minLevel x.val i then
        attenuationRootSiteSupport P x.val b i else ∅ := by
  by_cases hi : 0 < (G).ratio x i
  · rw [ite_eq_left (show 0 < attenuationClockSide P A minLevel x.val i from hi)]
    exact centeredAttenuationMotion_worldSupport packing hA minLevel cap hOpen center turn
      hR hD hC hCap hFlatBound hCenterBound hq hSides hLevel x i b hi hCentral
  · have hw : ¬ 0 < (G).siteWidth x [i] := by simpa using hi
    rw [ite_eq_right (show ¬ 0 < attenuationClockSide P A minLevel x.val i from hi)]
    simp only [ResetMotion.centeredWorldAperture, ResetMotion.wordAperture, ite_eq_right hw, image_empty]

theorem centeredAttenuationMotion_worldFrozen_eq (x : Amplitude)
    (worldCap : Set (Ambient ((n+1)+1)))
    (hWorld : cap = (fun z => z - attenuationUnitCenter (n+1)) '' worldCap) :
    T '' ((G).base ∪ (G).piece x []) =
      upperHalfSpace (n+1) ∪ (if 0 < x.val then centralAttenuationPlacement x.val '' worldCap else ∅) := by
  rw [image_union]
  have hBase : T '' (G).base = upperHalfSpace (n+1) :=
    horizontalTranslate_image_upperHalfSpace _
  rw [hBase]
  have hPiece := (G).worldRootShift_piece_nil x worldCap hWorld
  exact congrArg (fun S => upperHalfSpace (n+1) ∪ S) hPiece

/-- A first-layer cut covering stated wholly in the literal frame
suffices for the full-depth physical world experiment. -/
theorem exists_literalCenteredAttenuationWorldRoot
    [Countable Label] [MeasurableSpace Label] [MeasurableSingletonClass Label]
    {J : Type*} [Countable J] (a₀ : Label)
    {b η K M τ : ℝ} (hη : 0 < η) (hηb : 2*η < b) (hFit : b ≤ η*A)
    (hK : 3 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hResetSmall : 2*(4*η*(1+b)/(b-η)) ≤ 1)
    (hSmall : (4*η*(1+b)/(b-η))*(2*M) ≤ τ)
    (hProto : UniformPhaseModel (upperHalfSpace (n+1) ∪ cap) K)
    (worldCap : Set (Ambient ((n+1)+1)))
    (hWorld : cap = (fun z => z - attenuationUnitCenter (n+1)) '' worldCap)
    (hCapThin : worldCap ⊆ resetDoublePyramid (frameUnitOpenCube (n+1)) η)
    (hCentralSite : ∀ j, (fun z => center j + P.side j • turn j z) ''
      resetDoublePyramid (terminalUnitBase (n+1)) b = P.support j)
    (hCentralThin : ∀ j, P.support j ⊆ resetDoublePyramid (frameUnitOpenCube (n+1)) η)
    (hCentralDis : Pairwise fun i j => Disjoint (P.support i) (P.support j))
    (hCentralFlat : ∀ j z, z ∈ resetDoublePyramid Q b →
      (center j+P.side j • turn j z ∈ upperHalfSpace (n+1) ∪ worldCap ↔ z ∈ upperHalfSpace (n+1)))
    (cut : Amplitude → J → TerminalAffineCut ((n+1)+1))
    (hFrozen : ∀ x,
      (frontier (upperHalfSpace (n+1) ∪
        (if 0 < x.val then centralAttenuationPlacement x.val '' worldCap else ∅)) ∩
        resetDoublePyramid (frameUnitOpenCube (n+1)) b) \
        (⋃ i : {i : Label // 0 < attenuationClockSide P A minLevel x.val i},
          attenuationRootSiteSupport P x.val b i.val) ⊆ ⋃ j, (cut x j).points) :
    ∃ (root : Amplitude → ProbabilityMeasure (ℕ → Label)) (physical : PhysicalRootMotion (n+1) root)
      (encode : Amplitude → Ambient ((n+1)+1) → ℕ → Label),
      (∀ x, physical.domain x = (G).centeredWorldDomain x) ∧
      (∀ x, physical.rootPatch x = frameCylinder (initialRootBox (n+1))) ∧
      (∀ x m (w : Fin m → Label), physical.cylinder x m w = (G).centeredWorldAperture x (b/2) (List.ofFn w)) ∧
      (∀ x, OutwardPhaseModels (n+1) K M τ (physical.domain x)) ∧
      (∀ x, IsCompact (closure (physical.domain x \ upperHalfSpace (n+1)))) ∧
      (∀ x, frontier (physical.domain x) ⊆ frameCylinder (initialRootBox (n+1)) ∪
        {z | z (Fin.last (n+1)) = 0}) ∧
      physical.domain ⟨0, by simp⟩ = upperHalfSpace (n+1) ∧
      (∀ x, MeasurePreserving (encode x) ((G).centeredWorldRootMeasure x) (root x : Measure (ℕ → Label))) ∧
      (∀ x m (w : Fin m → Label), (root x : Measure (ℕ → Label)) (addressCylinder w) =
        (G).centeredWorldRootMeasure x ((G).centeredWorldBoundaryCell x b (List.ofFn w))) ∧
      (∀ x, ∀ᵐ z ∂(G).centeredWorldRootMeasure x,
        attenuationRootSiteActive A minLevel x.val (encode x z 0) ∧
        z ∈ attenuationRootSiteSupport P x.val b (encode x z 0)) ∧
      (∀ x m, ∀ᵐ z ∂(G).centeredWorldRootMeasure x, ∃ w : Fin m → Label,
        z ∈ (G).centeredWorldBoundaryCell x (b/2) (List.ofFn w)) := by
  classical
  have hb : 0 < b := by linarith
  have hηb' : η ≤ b := by linarith
  have hLayout (x : Amplitude) : (G).CenteredFirstGeneration x b η := by
    obtain ⟨hp,hg,hi,hd,hf,ht⟩ := centeredAttenuationMotion_firstLevel_geometry packing hA minLevel cap hOpen
      center turn hR hD hC hCap hFlatBound hCenterBound hq hSides hLevel x hb hη hηb' hFit
      worldCap hWorld hCapThin hCentralSite hCentralThin hCentralDis hCentralFlat
    exact ⟨hp,hg,hi,hd,hf,ht⟩
  obtain ⟨hMounted,hThin,hCompact,hPhase,-⟩ :=
    centeredAttenuationMotion_uniform_geometry packing hA minLevel cap hOpen
      center turn hR hD hC hCap hFlatBound hCenterBound hq hSides hLevel
      hη hηb hFit hK hM hτ hτK hResetSmall hSmall hProto worldCap hWorld hCapThin
      hCentralSite hCentralThin hCentralDis hCentralFlat
  let e : Ambient ((n+1)+1) ≃ᵢ Ambient ((n+1)+1) := IsometryEquiv.addLeft (attenuationUnitCenter (n+1))
  let centeredCut (x : Amplitude) (j : J) := (cut x j).isometricImage e.symm
  have hCuts (x : Amplitude) : (frontier ((G).base ∪ (G).piece x []) ∩ resetDoublePyramid Q b) \
      (⋃ i, (G).wordAperture x (resetDoublePyramid Q b) [i]) ⊆ ⋃ j, (centeredCut x j).points := by
    intro z hz
    have hf := mem_image_of_mem T hz.1.1
    rw [(T).image_frontier, centeredAttenuationMotion_worldFrozen_eq packing hA minLevel cap hOpen
      center turn hR hD hC hCap hFlatBound hCenterBound hq hSides hLevel x worldCap hWorld] at hf
    have hh := mem_image_of_mem T hz.1.2
    rw [horizontalTranslate_centeredAttenuationAperture] at hh
    have hn : T z ∉ ⋃ i : {i : Label // 0 < attenuationClockSide P A minLevel x.val i},
        attenuationRootSiteSupport P x.val b i.val := by
      intro hm
      obtain ⟨i,hi⟩ := mem_iUnion.mp hm
      have hSupp := centeredAttenuationMotion_worldAperture_eq packing hA minLevel cap hOpen
        center turn hR hD hC hCap hFlatBound hCenterBound hq hSides hLevel x b i.val hCentralSite
      rw [ite_eq_left i.property] at hSupp
      rw [← hSupp] at hi
      apply hz.2
      exact mem_iUnion.mpr ⟨i.val, (T).injective.mem_set_image.mp hi⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hFrozen x ⟨⟨hf,hh⟩,hn⟩)
    refine mem_iUnion.mpr ⟨j,?_⟩
    rw [TerminalAffineCut.points_isometricImage]
    exact ⟨T z,hj,e.symm_apply_apply z⟩
  obtain ⟨root,physical,encode,hDomain,hRoot,hCyl,hLaw,hMass,hFirst,hCover⟩ :=
    (G).exists_centeredWorldPhysicalRootMotion_of_frozen_omissions a₀ rfl hMounted hη hηb hThin hLayout
      hPhase (by linarith) hM hτ hτK centeredCut hCuts
  refine ⟨root,physical,encode,hDomain,hRoot,hCyl, ?_, ?_, ?_, ?_, hLaw,hMass, ?_,hCover⟩
  · intro x
    rw [hDomain]
    exact (G).centeredWorldDomain_phaseModels x (hPhase x)
  · intro x
    rw [hDomain]
    exact (G).centeredWorldDomain_compact x (hCompact x)
  · intro x
    rw [hDomain]
    exact (G).centeredWorld_frontier_subset_root_or_plane x hη.le rfl (hThin x)
  · rw [hDomain]
    exact (G).centeredWorldDomain_zero rfl rfl
  · intro x
    filter_upwards [hFirst x] with z hz
    have hActive := centeredAttenuationMotion_clockActive packing hA minLevel cap hOpen
      center turn hR hD hC hCap hFlatBound hCenterBound hq hSides hLevel x _ hz.1
    have hh := hz.2
    rw [centeredAttenuationMotion_worldAperture_eq packing hA minLevel cap hOpen
      center turn hR hD hC hCap hFlatBound hCenterBound hq hSides hLevel x b _ hCentralSite,
      ite_eq_left (show 0 < attenuationClockSide P A minLevel x.val (encode x z 0) from hz.1)] at hh
    exact ⟨hActive,hh⟩

end

end ABG5
