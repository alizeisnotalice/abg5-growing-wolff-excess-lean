module

public import ABG5.AttenuationFrozenCentralCuts
public import ABG5.CenteredAttenuationNullAddress

/-! Connect the literal positive-clock labels to the measured
first-generation omission used by the centered world address law. -/

@[expose] public section

namespace ABG5

open Harmonic MeasureTheory Set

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

local notation "E" => Ambient ((n+1)+1)
local notation "G" => centeredAttenuationMotion packing hA minLevel cap hOpen center turn
  hR hD hC hCap hFlatBound hCenterBound hq hSides hLevel
local notation "Q" => sweepUnitBase (n+1)
local notation "P₀" => frameUnitOpenCube (n+1)
local notation "T" => horizontalTranslate (centeredAttenuationMidpoint (n+1))
local notation "Label" => AttenuationLabel (n+1) Sites

/-- All world apertures are precisely the literal clock-positive supports.
The zero-width sites contribute empty apertures, at both endpoints and
at every other degeneracy of the frame. -/
theorem centeredAttenuationMotion_worldApertures_eq_positive (x : Amplitude) (b : ℝ)
    (hCentralSite : ∀ j, (fun z => center j + P.side j • turn j z) ''
      resetDoublePyramid (terminalUnitBase (n+1)) b = P.support j) :
    (⋃ i : Label, (G).centeredWorldAperture x b [i]) =
      ⋃ i : {i : Label // 0 < attenuationClockSide P A minLevel x.val i},
        attenuationRootSiteSupport P x.val b i.val := by
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    rw [centeredAttenuationMotion_worldAperture_eq packing hA minLevel cap hOpen
      center turn hR hD hC hCap hFlatBound hCenterBound hq hSides hLevel x b i hCentralSite] at hi
    split_ifs at hi with hp
    · exact mem_iUnion.mpr ⟨⟨i,hp⟩,hi⟩
    · exact hi.elim
  · intro hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    refine mem_iUnion.mpr ⟨i.val,?_⟩
    rw [centeredAttenuationMotion_worldAperture_eq packing hA minLevel cap hOpen
      center turn hR hD hC hCap hFlatBound hCenterBound hq hSides hLevel x b i.val hCentralSite,
      ite_eq_left i.property]
    exact hi

/-- Combine the outer measured estimate and the fixed central cut cover
into exactly the centered actual null required by the normalized law. -/
theorem centeredAttenuationMotion_root_omission_null_of_outer [Countable Label]
    {I : Type*} [Countable I] (x : Amplitude)
    {b η K M τ : ℝ} (hη : 0 < η) (hηb : 2*η < b)
    (hLayout : (G).CenteredFirstGeneration x b η)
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
      (⋃ s, P.support s) ⊆ ⋃ j, (cut j).points)
    (hOuter : ∀ m : InitialFrameLabel (n+1),
      planarEntranceMeasure ((G).isOpen_centeredWorldDomain x)
        ((frontier (attenuationWorldFrozen x.val worldCap) ∩ frameCylinder (initialFrameBox x.val m.val)) \
          (⋃ i : {i : Label // 0 < attenuationClockSide P A minLevel x.val i},
            attenuationRootSiteSupport P x.val b i.val)) = 0) :
    planarEntranceMeasure ((G).open_fluid x)
      ((G).wordBoundaryCell x (resetDoublePyramid Q b) [] \
        (⋃ i, (G).wordBoundaryCell x (resetDoublePyramid Q b) [i])) = 0 := by
  apply (G).root_omission_null_of_world_frozen_null x hη hηb rfl hLayout
    (centeredAttenuationMotion_worldFrozen_eq packing hA minLevel cap hOpen
      center turn hR hD hC hCap hFlatBound hCenterBound hq hSides hLevel x worldCap hWorld)
  rw [centeredAttenuationMotion_worldApertures_eq_positive packing hA minLevel cap hOpen
    center turn hR hD hC hCap hFlatBound hCenterBound hq hSides hLevel x b hCentralSite]
  exact attenuationFrozen_omission_null_of_outer_null
    ((G).isOpen_centeredWorldDomain x) x worldCap hη.le hWorldOpen hCapThin
    (hShape.horizontalTranslate (centeredAttenuationMidpoint (n+1))) hK hM hτ hτK
    minLevel cut hPositive hCover hOuter

end

end ABG5
