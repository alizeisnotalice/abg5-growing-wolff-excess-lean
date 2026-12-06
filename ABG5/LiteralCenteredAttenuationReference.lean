module

public import ABG5.CenteredWorldAttenuationReference
public import ABG5.LiteralCenteredFrameSources
public import ABG5.CenteredAttenuationNullAddress

@[expose] public section

namespace ABG5

open Filter Harmonic MeasureTheory Set
open scoped NNReal Topology

noncomputable section

local notation "Amplitude" => Icc (0 : ℝ) 1

variable {k : ℕ} {Sites Edges Faces : Type*} {A L : ℝ}
  {P : FixedTerminalPrototype (k+2) Sites Edges L}
variable [Fintype Edges] [Fintype Faces] (packing : FixedTerminalFacePacking P Faces)
  (hA : 0 < A) (minLevel : ℕ)
  (cap : Set (Space k)) (hOpen : IsOpen cap)
  (center : Sites → Space k) (turn : Sites → Space k ≃ₗᵢ[ℝ] Space k)
  {R D C q : ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D) (hC : 0 ≤ C)
  (hCap : ∀ z ∈ cap, ‖z‖ ≤ R)
  (hFlatBound : ∀ x : ℝ, ∀ i : AttenuationFlatSite (k+2), ‖attenuationFrameCenteredOffset x i‖ ≤ D)
  (hCenterBound : ∀ i, ‖center i - attenuationUnitCenter (k+2)‖ ≤ C)
  (hq : q < 1) (hSides : ∀ i, P.side i ∈ Icc (0 : ℝ) q)
  (hLevel : resetOctadicSide minLevel ≤ q)

local notation "G" => centeredAttenuationMotion packing hA minLevel cap hOpen center turn
  hR hD hC hCap hFlatBound hCenterBound hq hSides hLevel
local notation "Label" => AttenuationLabel (k+2) Sites

/-- The literally placed attenuation gives an outward reference with the
same exact aperture rate at the given pole. The measured first-generation
omission propagates to the address law on every finite depth. -/
theorem exists_literal_centered_world_reference
    [Countable Label] [MeasurableSpace Label] [TopologicalSpace Label]
    [DiscreteTopology Label] [BorelSpace Label]
    (a₀ : Label) (hL : 0 < L)
    {b η K M τ : ℝ} (hη : 0 < η) (hηb : 2*η < b) (hFit : b ≤ η*A)
    (hK : 3 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hResetSmall : 2*(4*η*(1+b)/(b-η)) ≤ 1)
    (hSmall : (4*η*(1+b)/(b-η))*(2*M) ≤ τ)
    (hProto : UniformPhaseModel (upperHalfSpace (k+2) ∪ cap) K)
    (worldCap : Set (Space k))
    (hWorld : cap = (fun z => z - attenuationUnitCenter (k+2)) '' worldCap)
    (hCapThin : worldCap ⊆ resetDoublePyramid (frameUnitOpenCube (k+2)) η)
    (hCentralSite : ∀ j, (fun z => center j + P.side j • turn j z) ''
      resetDoublePyramid (terminalUnitBase (k+2)) b = P.support j)
    (hCentralThin : ∀ j, P.support j ⊆ resetDoublePyramid (frameUnitOpenCube (k+2)) η)
    (hCentralDis : Pairwise fun i j => Disjoint (P.support i) (P.support j))
    (hCentralFlat : ∀ j z, z ∈ resetDoublePyramid (sweepUnitBase (k+2)) b →
      (center j + P.side j • turn j z ∈ upperHalfSpace (k+2) ∪ worldCap ↔ z ∈ upperHalfSpace (k+2)))
    (hRoot : ∀ x, planarEntranceMeasure ((G).open_fluid x)
      ((G).wordBoundaryCell x (resetDoublePyramid (sweepUnitBase (k+2)) b) [] \
        ⋃ i, (G).wordBoundaryCell x (resetDoublePyramid (sweepUnitBase (k+2)) b) [i]) = 0)
    (p : Space k) (hp : p ∈ upperHalfSpace (k+2)) :
    ∃ ref : OutwardReference k (Fin.last (k+2)),
      (∀ x : Amplitude, ref.domain x.val = (G).centeredWorldDomain x) ∧ (∀ x : ℝ, ref.pole x = p) ∧
      ∀ x : Amplitude, ∃ d : ℝ≥0,
        let D := (G).centeredWorldDomain x
        let A := frameCylinder (initialRootBox (k+2))
        let μ := harmonicApertureMeasure D p A
        harmonicMeasure D p A ≠ 0 ∧
          (∀ᵐ y ∂μ, Tendsto (localDimensionQuotient μ y) (𝓝[>] 0) (𝓝 (d : ℝ))) ∧
          wolff D p = max 0 ((d : ℝ)-(k+2:ℕ)) := by
  have hb : 0 < b := by linarith
  have hηb' : η ≤ b := by linarith
  have hLayout (x : Amplitude) : (G).CenteredFirstGeneration x b η := by
    obtain ⟨hp,hg,hi,hd,hf,ht⟩ := centeredAttenuationMotion_firstLevel_geometry packing hA minLevel cap hOpen
      center turn hR hD hC hCap hFlatBound hCenterBound hq hSides hLevel x hb hη hηb' hFit
      worldCap hWorld hCapThin hCentralSite hCentralThin hCentralDis hCentralFlat
    exact ⟨hp,hg,hi,hd,hf,ht⟩
  obtain ⟨hMounted,hThin,hCompact,hShape,_⟩ := centeredAttenuationMotion_uniform_geometry packing
    hA minLevel cap hOpen center turn hR hD hC hCap hFlatBound hCenterBound hq hSides hLevel
    hη hηb hFit hK hM hτ hτK hResetSmall hSmall hProto worldCap hWorld hCapThin
    hCentralSite hCentralThin hCentralDis hCentralFlat
  obtain ⟨root,physical,encode,hDomain,_,_,hLaw,hMass,hActive,hCover⟩ :=
    (G).exists_centeredWorldPhysicalRootMotion_of_root_omission_null a₀ rfl hMounted hη.le hηb hThin
      hLayout hShape (by linarith) hM hτ hτK hRoot
  have hFirst (x : Amplitude) : ∀ᵐ z ∂(G).centeredWorldRootMeasure x,
      attenuationRootSiteActive A minLevel x.val (encode x z 0) ∧
        z ∈ attenuationRootSiteSupport P x.val b (encode x z 0) := by
    filter_upwards [hActive x] with z hz
    have hOn := centeredAttenuationMotion_clockActive packing hA minLevel cap hOpen center turn
      hR hD hC hCap hFlatBound hCenterBound hq hSides hLevel x _ hz.1
    have hIn := hz.2
    rw [centeredAttenuationMotion_worldAperture_eq packing hA minLevel cap hOpen center turn
      hR hD hC hCap hFlatBound hCenterBound hq hSides hLevel x b _ hCentralSite,
      if_pos (show 0 < attenuationClockSide P A minLevel x.val (encode x z 0) from hz.1)] at hIn
    exact ⟨hOn,hIn⟩
  obtain ⟨hRoot,hCenter,hPlaced⟩ := centeredAttenuationMotion_worldScoreGeometry packing hA minLevel
    cap hOpen center turn hR hD hC hCap hFlatBound hCenterBound hq hSides hLevel hb hη.le hLayout
    hThin worldCap hWorld hCapThin hCentralSite hCentralThin
  have hq₀ : 0 < q := (show 0 < resetOctadicSide minLevel by unfold resetOctadicSide; positivity).trans_le hLevel
  let ref := OutwardReference.of_centeredWorld_attenuation packing (G) hη.le
    (show η < b/2 by linarith) (show b/2 ≤ b by linarith) rfl rfl hMounted hThin hLayout
    (show 1 ≤ K by linarith) hM hτ hτK hShape hCompact a₀ physical hDomain hCover hMass
    hη.le hA hL minLevel hLevel hq₀ hq hSides (fun _ _ => rfl)
    (fun x => (hDomain x).symm ▸ hRoot x) (fun x => (hDomain x).symm ▸ hCenter x)
    (fun x m w _ => (hDomain x).symm ▸ hPlaced x m w) encode hLaw hFirst p hp
  refine ⟨ref.val, fun x => (ref.property.1 x).trans (hDomain x), ref.property.2.1, ?_⟩
  intro x
  rw [← hDomain x]
  exact ref.property.2.2 x

end

end ABG5
