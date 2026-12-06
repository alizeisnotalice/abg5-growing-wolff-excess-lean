module

public import ABG5.AttenuationPhysicalRootMotion
public import ABG5.AttenuationApertureCoding
public import ABG5.AttenuationWolffContinuity

/-!
# From mounted physical attenuation to an outward reference
-/

@[expose] public section

namespace ABG5

open Harmonic MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

local notation "Amplitude" => Icc (0 : ℝ) 1

/-- The mounted full attenuation is an outward reference once its physical
root, comparison and metric certificates are supplied. Compact lower
support, the global boundary coverage, stationarity, and the genuine
zero-endpoint score follow from the preceding constructions. -/
def OutwardReference.of_mounted_physical_attenuation
    {k : ℕ} {Sites Edges Faces : Type*} [Fintype Edges] [Fintype Faces]
    [MeasurableSpace (AttenuationLabel (k+2) Sites)] [Countable (AttenuationLabel (k+2) Sites)]
    [TopologicalSpace (AttenuationLabel (k+2) Sites)] [DiscreteTopology (AttenuationLabel (k+2) Sites)]
    [BorelSpace (AttenuationLabel (k+2) Sites)]
    {L : ℝ} {P : FixedTerminalPrototype (k+2) Sites Edges L} (packing : FixedTerminalFacePacking P Faces)
    (G : ResetMotion ((k+2)+1) Amplitude (AttenuationLabel (k+2) Sites))
    {ηRoot K M τ η A a C θ q : ℝ} (hGeometry : G.UnitRootGeometry ηRoot)
    (hZero : G.amplitude ⟨0, by simp⟩ = 0)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M)
    (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2)) (hη : 0 ≤ η)
    (hA : 0 < A) (ha : 0 < a) (hL : 0 < L)
    (minLevel : ℕ) (hLevel : resetOctadicSide minLevel ≤ q)
    (hq₀ : 0 < q) (hq₁ : q < 1) (hqP : ∀ i, P.side i ∈ Icc (0 : ℝ) q)
    {root : Amplitude → ProbabilityMeasure (ℕ → AttenuationLabel (k+2) Sites)}
    (physical : PhysicalRootMotion (k+2) root)
    (hDomain : ∀ x, physical.domain x = G.fluid x)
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
    (p : Space k) (hp : p ∈ upperHalfSpace (k+2)) :
    OutwardReference k (Fin.last (k+2)) := by
  have hCompact (x : Amplitude) :
      IsCompact (closure (physical.domain x \ upperHalfSpace (k+2))) := by
    rw [hDomain]
    exact hGeometry.compact_lower G x
  have hCover (x : Amplitude) : frontier (physical.domain x) ⊆
      frameCylinder (initialRootBox (k+2)) ∪ {z | z.ofLp (Fin.last (k+2)) = 0} := by
    rw [hDomain]
    exact hGeometry.frontier_subset_root_or_plane G x
  have hConn (x : Amplitude) : IsPreconnected (G.fluid x) :=
    hDomain x ▸ (hPhase x).connected.isPreconnected
  have hScore := continuous_wolff_score_of_physical_attenuation packing
    hK hM hτ hτK hη hA ha hL minLevel hLevel hq₀ hq₁ hqP physical hC hθ hθ₁ hRootPower
    hPhase hRoot hCenter hPlaced encode hLaw hFirst metric trapping hCompact hCover (fun _ => p) (fun _ => hp)
  exact of_mounted_unit_attenuation G hGeometry hZero hConn p hp
    (hScore.congr fun x => by simp only [hDomain])

end
end ABG5
