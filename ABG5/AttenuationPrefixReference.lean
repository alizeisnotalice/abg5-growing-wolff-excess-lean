module

public import ABG5.AttenuationPrefixPower
public import ABG5.FlatAttenuation

/-!
# Genuine flat endpoint and the stationary law of the uniform prefix system
-/

@[expose] public section

namespace ABG5

open Filter Harmonic MeasureTheory Metric Set
open scoped ENNReal Topology

noncomputable section

variable {n : ℕ}

/-- The actual half-space supplies both comparison phases at zero
attenuation with no perturbation error. -/
theorem outwardPhaseModels_flat_endpoint {K M τ : ℝ} (hK : 3 ≤ K) (hτ : 0 ≤ τ) :
    OutwardPhaseModels n K M τ (upperHalfSpace n) := by
  let height : Ambient (n+1) →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin (n+1) => ℝ) (Fin.last n)
  have hNonempty : (upperHalfSpace n).Nonempty := by
    refine ⟨horizontalLayer 1 0, ?_⟩
    change 0 < (horizontalLayer 1 (0 : Ambient n)) (Fin.last n)
    rw [show (horizontalLayer 1 (0 : Ambient n)) (Fin.last n) = 1 from horizontalLayer_height 1 0]
    exact zero_lt_one
  have hConn : IsConnected (upperHalfSpace n) :=
    ⟨hNonempty, (convex_halfSpace_gt height.isLinear 0).isPreconnected⟩
  refine ⟨hConn, Subset.rfl, ⟨0, fun z hz => ?_⟩, ?_⟩
  · exact (show 0 < planarHeight z from hz).le
  · intro z hz r hr
    have hSelf (S : Set (Ambient (n+1))) : phaseNearOn S S (ball z (M*r)) (τ*r) :=
      fun u _ hu => ⟨u,hu,by simpa only [dist_self] using mul_nonneg hτ hr.le⟩
    exact ⟨upperHalfSpace n, (uniformPhaseModel_upperHalfSpace n).mono_constant (by norm_num) hK,
      ⟨hSelf _, hSelf _, hSelf _, hSelf _⟩⟩

namespace ResetMotion

variable {X I : Type*} [TopologicalSpace X] (G : ResetMotion ((n+1)+1) X I)

/-- Positive-parameter phase witnesses extend to the entire parameter
space using the exact flat fluid at zero amplitude. -/
theorem UnitRootGeometry.phaseModels_of_pos_amplitude {η K M τ : ℝ}
    (h : G.UnitRootGeometry η) (hK : 3 ≤ K) (hτ : 0 ≤ τ)
    (hModels : ∀ t, 0 < G.amplitude t → OutwardPhaseModels (n+1) K M τ (G.fluid t))
    (t : X) : OutwardPhaseModels (n+1) K M τ (G.fluid t) := by
  by_cases hPos : 0 < G.amplitude t
  · exact hModels t hPos
  · have hz : G.amplitude t = 0 := le_antisymm (le_of_not_gt hPos) (G.amplitude_bounds t).1
    rw [G.fluid_eq_base_of_amplitude_zero hz, h.base]
    exact outwardPhaseModels_flat_endpoint hK hτ

/-- The actual zero-attenuation root law before encoding is the
normalized embedded Lebesgue measure on the literal unit root. -/
theorem UnitRootGeometry.normalized_zero_root_eq_embedded_volume {η : ℝ}
    (h : G.UnitRootGeometry η) {t : X} (hZero : G.amplitude t = 0) :
    normalizeOn (planarEntranceMeasure (G.open_fluid t)) (frameCylinder (initialRootBox (n+1))) =
      normalizeOn ((volume : Measure (Ambient (n+1))).map planeEmbed)
        (frameCylinder (initialRootBox (n+1))) := by
  rw [reset_zero_amplitude_planarEntrance G h.base hZero]

end ResetMotion

section Stationary

variable {X I : Type*} [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I]

/-- The stationary laws can be chosen simultaneously for the actual roots.
Their coefficients are the single pair of constants from the prefix
comparison on the full attenuation family. -/
theorem exists_stationary_addressFamily_of_uniform_prefix_power
    (root : X → ProbabilityMeasure (ℕ → I)) {C θ : ℝ} (hC : 0 < C) (hθ : 0 < θ)
    (hPower : ∀ t, AddressPowerComparison
      (root t : Measure (ℕ → I)) (root t : Measure (ℕ → I)) C θ) :
    ∃ π : X → ProbabilityMeasure (ℕ → I), ∀ t,
      Ergodic (addressShift 1) (π t : Measure (ℕ → I)) ∧
      AddressPowerComparison (π t : Measure (ℕ → I)) (root t : Measure (ℕ → I)) C θ ∧
      (π t : Measure (ℕ → I)) ≪ (root t : Measure (ℕ → I)) ∧
      (root t : Measure (ℕ → I)) ≪ (π t : Measure (ℕ → I)) := by
  have h := fun t => exists_ergodic_addressLaw_of_powerComparison
    (root t : Measure (ℕ → I)) hC hθ (hPower t)
  choose ν hν hErg hComp hAbs hRev using h
  exact ⟨fun t => ⟨ν t,hν t⟩, fun t => ⟨hErg t,hComp t,hAbs t,hRev t⟩⟩

end Stationary

theorem planarEntranceMeasure_congr_domain {d : ℕ} {U V : Set (Ambient (d+1))}
    (h : U = V) (hU : IsOpen U) (hV : IsOpen V) :
    planarEntranceMeasure hU = planarEntranceMeasure hV := by
  subst V
  rfl

local notation "Amplitude" => Icc (0 : ℝ) 1

/-- The mounted reference uses the actual uniform conditional return
comparison. Thus its score continuity requires no separate prefix-power
certificate. The positive-parameter models extend through the exactly
flat endpoint. -/
def OutwardReference.of_mounted_attenuation_with_prefix_returns
    {k : ℕ} {Sites Edges Faces : Type*} [Fintype Edges] [Fintype Faces]
    [MeasurableSpace (AttenuationLabel (k+2) Sites)] [Countable (AttenuationLabel (k+2) Sites)]
    [TopologicalSpace (AttenuationLabel (k+2) Sites)] [DiscreteTopology (AttenuationLabel (k+2) Sites)]
    [BorelSpace (AttenuationLabel (k+2) Sites)]
    {L : ℝ} {P : FixedTerminalPrototype (k+2) Sites Edges L} (packing : FixedTerminalFacePacking P Faces)
    (G : ResetMotion ((k+2)+1) Amplitude (AttenuationLabel (k+2) Sites))
    {ηRoot K M τ η A a q : ℝ} (hGeometry : G.UnitRootGeometry ηRoot)
    (hZero : G.amplitude ⟨0, by simp⟩ = 0)
    (hηRoot : 0 ≤ ηRoot) (hThin : ηRoot < a)
    (hK₃ : 3 ≤ K) (hM : (K+3)*(32*K) ≤ M)
    (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2)) (hη : 0 ≤ η)
    (hA : 0 < A) (ha : 0 < a) (hL : 0 < L)
    (minLevel : ℕ) (hLevel : resetOctadicSide minLevel ≤ q)
    (hq₀ : 0 < q) (hq₁ : q < 1) (hqP : ∀ i, P.side i ∈ Icc (0 : ℝ) q)
    {root : Amplitude → ProbabilityMeasure (ℕ → AttenuationLabel (k+2) Sites)}
    (physical : PhysicalRootMotion (k+2) root)
    (hDomain : ∀ x, physical.domain x = G.fluid x)
    (hRootPatch : ∀ x, physical.rootPatch x = frameCylinder (initialRootBox (k+2)))
    (hCylinder : ∀ x m w, physical.cylinder x m w =
      G.wordAperture x (resetDoublePyramid (frameUnitOpenCube (k+2)) a) (List.ofFn w))
    (hShapePos : ∀ x, 0 < G.amplitude x → OutwardPhaseModels (k+2) K M τ (G.fluid x))
    (a₀ : AttenuationLabel (k+2) Sites)
    (hChild : ∀ t i, 0 < G.ratio t i →
      G.wordMap t [i] '' resetDoublePyramid (frameUnitOpenCube (k+2)) a ⊆
        resetDoublePyramid (frameUnitOpenCube (k+2)) a)
    (hSiblings : ∀ t i j, i ≠ j → 0 < G.ratio t i → 0 < G.ratio t j →
      Disjoint (G.wordMap t [i] '' resetDoublePyramid (frameUnitOpenCube (k+2)) a)
        (G.wordMap t [j] '' resetDoublePyramid (frameUnitOpenCube (k+2)) a))
    (hFlat : ∀ t i, 0 < G.ratio t i → ∀ x ∈ resetDoublePyramid (frameUnitOpenCube (k+2)) a,
      G.wordMap t [i] x ∈ G.base ∪ G.piece t [] ↔ x ∈ G.base)
    (hCover : ∀ t m, ∀ᵐ z ∂normalizeOn (planarEntranceMeasure (G.open_fluid t))
        (frameCylinder (initialRootBox (k+2))),
      ∃ w : Fin m → AttenuationLabel (k+2) Sites, z ∈ G.wordBoundaryCell t
        (resetDoublePyramid (frameUnitOpenCube (k+2)) a) (List.ofFn w))
    (hRoot : ∀ x, FrameHeightEnvelope (physical.domain x) η (initialRootBox (k+2)))
    (hCenter : ∀ x, FrameHeightEnvelope (physical.domain x) η (initialCenterBox x.val (k+2)))
    {frozen : Amplitude → Set (Space k)}
    (hPlaced : ∀ x (m : InitialFrameLabel (k+2)) w,
      0 < pitch (frameBoxAt (initialFrameBox x.val m.val) w) →
      FrameThinResetSources (frozen x) (physical.domain x) η (frameBoxAt (initialFrameBox x.val m.val) w))
    (encode : Amplitude → Space k → ℕ → AttenuationLabel (k+2) Sites)
    (hLaw : ∀ x, MeasurePreserving (encode x)
      (normalizeOn (planarEntranceMeasure (physical.open_domain x)) (frameCylinder (initialRootBox (k+2))))
      (root x : Measure (ℕ → AttenuationLabel (k+2) Sites)))
    (hFirst : ∀ x, ∀ᵐ z ∂normalizeOn (planarEntranceMeasure (physical.open_domain x))
        (frameCylinder (initialRootBox (k+2))),
      attenuationRootSiteActive A minLevel x.val (encode x z 0) ∧
        z ∈ attenuationRootSiteSupport P x.val a (encode x z 0))
    (metric : ∀ x, AddressMetricCoding (root x : Measure (ℕ → AttenuationLabel (k+2) Sites))
      (normalizeOn (planarEntranceMeasure (physical.open_domain x)) (frameCylinder (initialRootBox (k+2)))))
    (trapping : ∀ x, AddressBallTrap (metric x) (attenuationClockSide P A minLevel x.val))
    (p : Space k) (hp : p ∈ upperHalfSpace (k+2)) :
    OutwardReference k (Fin.last (k+2)) := by
  classical
  have hK : 1 ≤ K := (by norm_num : (1:ℝ) ≤ 3).trans hK₃
  have hShape (t : Amplitude) : OutwardPhaseModels (k+2) K M τ (G.fluid t) :=
    hGeometry.phaseModels_of_pos_amplitude G hK₃ hτ hShapePos t
  have hPhase (t : Amplitude) : OutwardPhaseModels (k+2) K M τ (physical.domain t) := by
    rw [hDomain]
    exact hShape t
  have hCylinderLaw (t : Amplitude) (m : ℕ) (w : Fin m → AttenuationLabel (k+2) Sites) :
      (root t : Measure (ℕ → AttenuationLabel (k+2) Sites)) (addressCylinder w) =
        (normalizeOn (planarEntranceMeasure (G.open_fluid t)) (frameCylinder (initialRootBox (k+2))))
          (G.wordBoundaryCell t (resetDoublePyramid (frameUnitOpenCube (k+2)) a) (List.ofFn w)) := by
    let μ := planarEntranceMeasure (G.open_fluid t)
    let B := frameCylinder (initialRootBox (k+2))
    let R := resetDoublePyramid (frameUnitOpenCube (k+2)) a
    have hFlux : planarEntranceMeasure (physical.open_domain t) = μ :=
      planarEntranceMeasure_congr_domain (hDomain t) (physical.open_domain t) (G.open_fluid t)
    obtain ⟨hPos,hFin⟩ := initialRoot_planar_flux_pos_finite hK hM hτ hτK (G.open_fluid t) (hShape t)
    have : IsProbabilityMeasure (normalizeOn μ B) := normalizeOn_isProbabilityMeasure _ _ hPos hFin
    obtain ⟨floor,hFloor⟩ := (hShape t).lower
    have hFront := planarEntranceMeasure_ae_frontier (G.open_fluid t) (hShape t).upper hFloor
    have hCell := G.normalizeOn_wordBoundaryCell_eq_aperture t B R hFront (List.ofFn w)
    have hReal := physical.cylinder_law t m w
    rw [hRootPatch, hCylinder, hFlux] at hReal
    rw [hCell]
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    exact hReal
  have hPower := hGeometry.uniform_addressPowerComparison G hηRoot hThin hK hM hτ hτK
    hShape a₀ root hChild hSiblings hFlat hCover hCylinderLaw
  let C := hPower.choose
  let θ := hPower.choose_spec.choose
  have hC := hPower.choose_spec.choose_spec
  exact of_mounted_physical_attenuation packing G hGeometry hZero hK hM hτ hτK hη hA ha hL
    minLevel hLevel hq₀ hq₁ hqP physical hDomain
    (C := C) (θ := θ) hC.1 hC.2.1 hC.2.2.1 hC.2.2.2 hPhase
    hRoot hCenter hPlaced encode hLaw hFirst metric trapping p hp

end
end ABG5
