module

public import ABG5.CenteredAttenuationWorldMetric
public import ABG5.AttenuationWolffContinuity

@[expose] public section

namespace ABG5

open Filter Harmonic MeasureTheory Set
open scoped NNReal Topology

noncomputable section

local notation "Amplitude" => Icc (0 : ℝ) 1

/-- The centered family in its observed coordinates gives an outward
reference. The measured cylinders and half-width coverage supply the
stationary comparison and the metric trap at the actual clock. -/
def OutwardReference.of_centeredWorld_attenuation
    {k : ℕ} {Sites Edges Faces : Type*} [Fintype Edges] [Fintype Faces]
    [MeasurableSpace (AttenuationLabel (k+2) Sites)] [Countable (AttenuationLabel (k+2) Sites)]
    [TopologicalSpace (AttenuationLabel (k+2) Sites)] [DiscreteTopology (AttenuationLabel (k+2) Sites)]
    [BorelSpace (AttenuationLabel (k+2) Sites)]
    {L : ℝ} {P : FixedTerminalPrototype (k+2) Sites Edges L} (packing : FixedTerminalFacePacking P Faces)
    (G : ResetMotion ((k+2)+1) Amplitude (AttenuationLabel (k+2) Sites))
    {ηRoot b B K M τ η A q : ℝ} (hηRoot : 0 ≤ ηRoot) (hThinWidth : ηRoot < b)
    (hbB : b ≤ B) (hBase : G.base = upperHalfSpace (k+2))
    (hZero : G.amplitude ⟨0, by simp⟩ = 0) (hMounted : G.Mounted)
    (hThin : ∀ x, G.fluid x \ upperHalfSpace (k+2) ⊆ closedThinPyramid 0 1 ηRoot)
    (hLayout : ∀ x, G.CenteredFirstGeneration x B ηRoot)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hShape : ∀ x, OutwardPhaseModels (k+2) K M τ (G.fluid x))
    (hCompact : ∀ x, IsCompact (closure (G.fluid x \ upperHalfSpace (k+2))))
    (a₀ : AttenuationLabel (k+2) Sites)
    {root : Amplitude → ProbabilityMeasure (ℕ → AttenuationLabel (k+2) Sites)}
    (physical : PhysicalRootMotion (k+2) root)
    (hDomain : ∀ x, physical.domain x = G.centeredWorldDomain x)
    (hCover : ∀ x m, ∀ᵐ z ∂G.centeredWorldRootMeasure x,
      ∃ w : Fin m → AttenuationLabel (k+2) Sites,
        z ∈ G.centeredWorldBoundaryCell x b (List.ofFn w))
    (hMass : ∀ x m (w : Fin m → AttenuationLabel (k+2) Sites),
      (root x : Measure (ℕ → AttenuationLabel (k+2) Sites)) (addressCylinder w) =
        G.centeredWorldRootMeasure x (G.centeredWorldBoundaryCell x B (List.ofFn w)))
    (hη : 0 ≤ η) (hA : 0 < A) (hL : 0 < L) (minLevel : ℕ)
    (hLevel : resetOctadicSide minLevel ≤ q) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hqP : ∀ i, P.side i ∈ Icc (0 : ℝ) q)
    (hClock : ∀ x i, G.ratio x i = attenuationClockSide P A minLevel x.val i)
    (hRoot : ∀ x, FrameHeightEnvelope (physical.domain x) η (initialRootBox (k+2)))
    (hCenter : ∀ x, FrameHeightEnvelope (physical.domain x) η (initialCenterBox x.val (k+2)))
    {frozen : Amplitude → Set (Space k)}
    (hPlaced : ∀ x (m : InitialFrameLabel (k+2)) w,
      0 < pitch (frameBoxAt (initialFrameBox x.val m.val) w) →
      FrameThinResetSources (frozen x) (physical.domain x) η (frameBoxAt (initialFrameBox x.val m.val) w))
    (encode : Amplitude → Space k → ℕ → AttenuationLabel (k+2) Sites)
    (hLaw : ∀ x, MeasurePreserving (encode x) (G.centeredWorldRootMeasure x)
      (root x : Measure (ℕ → AttenuationLabel (k+2) Sites)))
    (hFirst : ∀ x, ∀ᵐ z ∂G.centeredWorldRootMeasure x,
      attenuationRootSiteActive A minLevel x.val (encode x z 0) ∧
        z ∈ attenuationRootSiteSupport P x.val B (encode x z 0))
    (p : Space k) (hp : p ∈ upperHalfSpace (k+2)) :
    { ref : OutwardReference k (Fin.last (k+2)) //
      (∀ x : Amplitude, ref.domain x.val = physical.domain x) ∧ (∀ x : ℝ, ref.pole x = p) ∧
      ∀ x : Amplitude, ∃ d : ℝ≥0,
        let D := physical.domain x
        let A := frameCylinder (initialRootBox (k+2))
        let μ := harmonicApertureMeasure D p A
        harmonicMeasure D p A ≠ 0 ∧
          (∀ᵐ y ∂μ, Tendsto (localDimensionQuotient μ y) (𝓝[>] 0) (𝓝 (d : ℝ))) ∧
          wolff D p = max 0 ((d : ℝ)-(k+2:ℕ)) } := by
  classical
  have hFlux (x : Amplitude) :
      normalizeOn (planarEntranceMeasure (physical.open_domain x)) (frameCylinder (initialRootBox (k+2))) =
        G.centeredWorldRootMeasure x := by
    unfold ResetMotion.centeredWorldRootMeasure
    rw [planarEntranceMeasure_congr_domain (hDomain x) (physical.open_domain x)
      (G.isOpen_centeredWorldDomain x)]
  have hMetric (x : Amplitude) :
      ∃ metric : AddressMetricCoding (root x : Measure (ℕ → AttenuationLabel (k+2) Sites))
        (normalizeOn (planarEntranceMeasure (physical.open_domain x)) (frameCylinder (initialRootBox (k+2)))),
        Nonempty (AddressBallTrap metric (attenuationClockSide P A minLevel x.val)) := by
    rw [hFlux x, ← funext (hClock x)]
    obtain ⟨metric, _, hTrap⟩ := G.exists_centeredWorldPhysical_metricTrap hηRoot hThinWidth hbB
      hBase hMounted hThin hLayout hK hM hτ hτK hShape a₀ root hCover hMass x
    exact ⟨metric, hTrap⟩
  let metric (x : Amplitude) := Classical.choose (hMetric x)
  let trap (x : Amplitude) : AddressBallTrap (metric x) (attenuationClockSide P A minLevel x.val) :=
    Classical.choice (Classical.choose_spec (hMetric x))
  have hPhase (x : Amplitude) : OutwardPhaseModels (k+2) K M τ (physical.domain x) := by
    rw [hDomain x]
    exact G.centeredWorldDomain_phaseModels x (hShape x)
  have hLowerCompact (x : Amplitude) : IsCompact (closure (physical.domain x \ upperHalfSpace (k+2))) := by
    rw [hDomain x]
    exact G.centeredWorldDomain_compact x (hCompact x)
  have hFrontier (x : Amplitude) : frontier (physical.domain x) ⊆
      frameCylinder (initialRootBox (k+2)) ∪ {z | z.ofLp (Fin.last (k+2)) = 0} := by
    rw [hDomain x]
    exact G.centeredWorld_frontier_subset_root_or_plane x hηRoot hBase (hThin x)
  have hFlat : physical.domain ⟨0, by simp⟩ = upperHalfSpace (k+2) :=
    (hDomain _).trans (G.centeredWorldDomain_zero hBase hZero)
  have hB : 0 < B := hηRoot.trans_lt (hThinWidth.trans_le hbB)
  have hScore : (Continuous fun x => wolff (physical.domain x) p) ∧ ∀ x, ∃ d : ℝ≥0,
      let D := physical.domain x
      let A := frameCylinder (initialRootBox (k+2))
      let μ := harmonicApertureMeasure D p A
      harmonicMeasure D p A ≠ 0 ∧
        (∀ᵐ y ∂μ, Tendsto (localDimensionQuotient μ y) (𝓝[>] 0) (𝓝 (d : ℝ))) ∧
        wolff D p = max 0 ((d : ℝ)-(k+2:ℕ)) := by
    obtain ⟨C, θ, hC, hθ, hθ₁, hPower⟩ := G.uniform_centeredWorldAddressPowerComparison
      hηRoot hThinWidth hbB hBase hThin hLayout hK hM hτ hτK hShape a₀ root hCover hMass
    exact continuous_wolff_score_and_aperture_rates_of_physical_attenuation packing
      hK hM hτ hτK hη hA hB hL minLevel hLevel hq₀ hq₁ hqP physical hC hθ hθ₁ hPower
      hPhase hRoot hCenter hPlaced encode (fun x => (hFlux x).symm ▸ hLaw x)
      (fun x => (hFlux x).symm ▸ hFirst x) metric trap hLowerCompact hFrontier (fun _ => p) (fun _ => hp)
  let ref := of_physical_attenuation physical.domain physical.open_domain
    (fun x => (hPhase x).connected.isPreconnected) (fun x => (hPhase x).upper)
    hLowerCompact hFlat p hp hScore.1
  refine ⟨ref, ?_, fun _ => rfl, hScore.2⟩
  intro x
  change (if h : x.val ∈ Icc (0:ℝ) 1 then physical.domain ⟨x.val,h⟩ else upperHalfSpace (k+2)) = _
  rw [dif_pos x.property]

end

end ABG5
