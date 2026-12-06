module

public import ABG5.AttenuationPhysicalScore
public import ABG5.StationaryPlanarScore

@[expose] public section

namespace ABG5

open Filter Harmonic MeasureTheory Set
open scoped ENNReal NNReal Topology

local notation "Amplitude" => Icc (0 : ℝ) 1

/-- The finite-pole score is continuous through the physical attenuation,
and each realized amplitude has a nonzero normalized harmonic aperture
with the exact stationary local exponent. -/
theorem continuous_wolff_score_and_aperture_rates_of_physical_attenuation
    {k : ℕ} {Sites Edges Faces : Type*} [Fintype Edges] [Fintype Faces]
    [MeasurableSpace (AttenuationLabel (k+2) Sites)] [Countable (AttenuationLabel (k+2) Sites)]
    [TopologicalSpace (AttenuationLabel (k+2) Sites)] [DiscreteTopology (AttenuationLabel (k+2) Sites)]
    [BorelSpace (AttenuationLabel (k+2) Sites)]
    {L : ℝ} {P : FixedTerminalPrototype (k+2) Sites Edges L} (packing : FixedTerminalFacePacking P Faces)
    {K M τ η A a C θ q : ℝ} (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M)
    (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2)) (hη : 0 ≤ η)
    (hA : 0 < A) (ha : 0 < a) (hL : 0 < L)
    (minLevel : ℕ) (hLevel : resetOctadicSide minLevel ≤ q)
    (hq₀ : 0 < q) (hq₁ : q < 1) (hqP : ∀ i, P.side i ∈ Icc (0 : ℝ) q)
    {root : Amplitude → ProbabilityMeasure (ℕ → AttenuationLabel (k+2) Sites)}
    (physical : PhysicalRootMotion (k+2) root)
    (hC : 0 < C) (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hRootPower : ∀ x, AddressPowerComparison
      (root x : Measure (ℕ → AttenuationLabel (k+2) Sites))
      (root x : Measure (ℕ → AttenuationLabel (k+2) Sites)) C θ)
    (hPhase : ∀ x, OutwardPhaseModels (k+2) K M τ (physical.domain x))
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
    (hCompact : ∀ x, IsCompact (closure (physical.domain x \ upperHalfSpace (k+2))))
    (hCover : ∀ x, frontier (physical.domain x) ⊆ frameCylinder (initialRootBox (k+2)) ∪
      {z | z.ofLp (Fin.last (k+2)) = 0})
    (pole : Amplitude → Space k) (hp : ∀ x, pole x ∈ upperHalfSpace (k+2)) :
    (Continuous fun x => wolff (physical.domain x) (pole x)) ∧
      ∀ x, ∃ d : ℝ≥0,
        let D := physical.domain x
        let A := frameCylinder (initialRootBox (k+2))
        let μ := harmonicApertureMeasure D (pole x) A
        harmonicMeasure D (pole x) A ≠ 0 ∧
          (∀ᵐ y ∂μ, Tendsto (localDimensionQuotient μ y) (𝓝[>] 0) (𝓝 (d : ℝ))) ∧
          wolff D (pole x) = max 0 ((d : ℝ) - (k+2 : ℕ)) := by
  classical
  have hExists (x : Amplitude) := exists_ergodic_addressLaw_of_powerComparison
    (root x : Measure (ℕ → AttenuationLabel (k+2) Sites)) hC hθ (hRootPower x)
  choose ν hProb hErg hPower hνroot hrootν using hExists
  let π (x : Amplitude) : ProbabilityMeasure (ℕ → AttenuationLabel (k+2) Sites) := ⟨ν x, hProb x⟩
  have hContinuous := continuous_attenuation_score_of_physical_sites packing hK hM hτ hτK hη hA ha hL
    minLevel hLevel hq₀ hq₁ hqP physical π (fun x => (hErg x).toMeasurePreserving)
    hC hθ hθ₁ hPower hPhase hRoot hCenter hPlaced encode hLaw hFirst
  obtain ⟨D, β, hD, hβ, hTail⟩ :=
    uniform_attenuationClock_root_tail P hK hM hτ hτK hη hA ha hL minLevel
      physical hPhase hRoot hCenter hPlaced encode hLaw hFirst
  obtain ⟨hFinite, hCount⟩ := attenuationClockSide_uniform_count packing hA minLevel
  let rate (x : Amplitude) := (∫ y, addressInfiniteConditionalInformation (ν x) y ∂(ν x)) /
    (∫ y, addressLogContraction (attenuationClockSide P A minLevel x.val) y ∂(ν x))
  have hRate (x : Amplitude) :
      let D := physical.domain x
      let A := frameCylinder (initialRootBox (k+2))
      let μ := harmonicApertureMeasure D (pole x) A
      0 ≤ rate x ∧ harmonicMeasure D (pole x) A ≠ 0 ∧
        (∀ᵐ y ∂μ, Tendsto (localDimensionQuotient μ y) (𝓝[>] 0) (𝓝 (rate x))) ∧
        wolff D (pole x) = max 0 (rate x - (k+2 : ℕ)) := by
    let : IsProbabilityMeasure (ν x) := hProb x
    let side := attenuationClockSide P A minLevel x.val
    have hSide i := attenuationClockSide_mem_Icc P x.property hqP A minLevel hLevel i
    obtain ⟨hEntropy, hLog, hPositive⟩ := stationary_address_moments_of_root_side_power
      (root x : Measure (ℕ → AttenuationLabel (k+2) Sites)) (ν x) side
      (hErg x).toMeasurePreserving hC hθ (hPower x)
      (fun i => ⟨(hSide i).1, (hSide i).2.trans hq₁.le⟩)
      (fun u hu => (hFinite u hu).subset (fun i hi => ⟨x, hi⟩))
      hD.le hβ (hCount x) (fun u hu _ => hTail x u hu)
    have hx := hPhase x
    obtain ⟨floor, hFloor⟩ := hx.lower
    obtain ⟨hMass, hFin⟩ := initialRoot_planar_flux_pos_finite hK hM hτ hτK (physical.open_domain x) hx
    exact outward_stationary_planar_aperture_rate (physical.open_domain x) hx.connected.isPreconnected
      hx.upper (hCompact x) hFloor (hp x) (isOpen_frameCylinder _).measurableSet (hCover x)
      hMass hFin (root x : Measure (ℕ → AttenuationLabel (k+2) Sites)) (ν x) (metric x)
      (hErg x) (hνroot x) (hrootν x) hq₀ hq₁ (hPositive.mono fun y hy => ⟨hy, (hSide (y 0)).2⟩)
      hEntropy hLog (trapping x)
  refine ⟨hContinuous.congr (fun x => (hRate x).2.2.2.symm), ?_⟩
  intro x
  exact ⟨⟨rate x, (hRate x).1⟩, (hRate x).2⟩

/-- Actual finite-pole score continuity follows from the marked attenuation
geometry, the physical root motion and the word comparisons. The stationary
law and its moments are constructed separately at each amplitude. -/
theorem continuous_wolff_score_of_physical_attenuation
    {k : ℕ} {Sites Edges Faces : Type*} [Fintype Edges] [Fintype Faces]
    [MeasurableSpace (AttenuationLabel (k+2) Sites)] [Countable (AttenuationLabel (k+2) Sites)]
    [TopologicalSpace (AttenuationLabel (k+2) Sites)] [DiscreteTopology (AttenuationLabel (k+2) Sites)]
    [BorelSpace (AttenuationLabel (k+2) Sites)]
    {L : ℝ} {P : FixedTerminalPrototype (k+2) Sites Edges L} (packing : FixedTerminalFacePacking P Faces)
    {K M τ η A a C θ q : ℝ} (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M)
    (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2)) (hη : 0 ≤ η)
    (hA : 0 < A) (ha : 0 < a) (hL : 0 < L)
    (minLevel : ℕ) (hLevel : resetOctadicSide minLevel ≤ q)
    (hq₀ : 0 < q) (hq₁ : q < 1) (hqP : ∀ i, P.side i ∈ Icc (0 : ℝ) q)
    {root : Amplitude → ProbabilityMeasure (ℕ → AttenuationLabel (k+2) Sites)}
    (physical : PhysicalRootMotion (k+2) root)
    (hC : 0 < C) (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hRootPower : ∀ x, AddressPowerComparison
      (root x : Measure (ℕ → AttenuationLabel (k+2) Sites))
      (root x : Measure (ℕ → AttenuationLabel (k+2) Sites)) C θ)
    (hPhase : ∀ x, OutwardPhaseModels (k+2) K M τ (physical.domain x))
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
    (hCompact : ∀ x, IsCompact (closure (physical.domain x \ upperHalfSpace (k+2))))
    (hCover : ∀ x, frontier (physical.domain x) ⊆ frameCylinder (initialRootBox (k+2)) ∪
      {z | z.ofLp (Fin.last (k+2)) = 0})
    (pole : Amplitude → Space k) (hp : ∀ x, pole x ∈ upperHalfSpace (k+2)) :
    Continuous fun x => wolff (physical.domain x) (pole x) := by
  exact (continuous_wolff_score_and_aperture_rates_of_physical_attenuation packing hK hM
    hτ hτK hη hA ha hL minLevel hLevel hq₀ hq₁ hqP physical hC hθ hθ₁ hRootPower
    hPhase hRoot hCenter hPlaced encode hLaw hFirst metric trapping hCompact hCover pole hp).1

end ABG5
