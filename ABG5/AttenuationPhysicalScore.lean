module

public import ABG5.AttenuationRootSiteCount
public import ABG5.AttenuationDomains
public import ABG5.NestedAddressCoding
public import ABG5.SidePowerContinuity

@[expose] public section

namespace ABG5

open Harmonic MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

variable {d : ℕ} {Sites Edges Faces : Type*} {L : ℝ}

abbrev AttenuationLabel (d : ℕ) (Sites : Type*) := AttenuationFlatSite d ⊕ Sites

/-- Rejected relative grid labels have zero clock side. The rejection test
is fixed across the amplitude family. -/
def attenuationClockSide [NeZero d] (P : FixedTerminalPrototype d Sites Edges L)
    (A : ℝ) (minLevel : ℕ) (x : ℝ) (i : AttenuationLabel d Sites) : ℝ := by
  classical
  cases i with
  | inl j =>
    exact if FrameWhitneyMaximal minLevel j.2.2.1 j.2.2.2 A then attenuationFlatSiteSide x j else 0
  | inr j => exact x * P.side j

theorem continuous_attenuationClockSide [NeZero d] (P : FixedTerminalPrototype d Sites Edges L)
    (A : ℝ) (minLevel : ℕ) (i : AttenuationLabel d Sites) :
    Continuous (fun x => attenuationClockSide P A minLevel x i) := by
  classical
  cases i with
  | inl j =>
    by_cases h : FrameWhitneyMaximal minLevel j.2.2.1 j.2.2.2 A
    · simpa only [attenuationClockSide, ite_eq_left h] using continuous_attenuationFlatSiteSide j
    · simpa only [attenuationClockSide, ite_eq_right h] using (continuous_const (X := ℝ) (y := (0 : ℝ)))
  | inr j => exact continuous_id.mul continuous_const

theorem attenuationClockSide_eq_of_active [NeZero d] (P : FixedTerminalPrototype d Sites Edges L)
    {A x : ℝ} {minLevel : ℕ} {i : AttenuationLabel d Sites}
    (h : attenuationRootSiteActive A minLevel x i) :
    attenuationClockSide P A minLevel x i = attenuationRootSiteSide P x i := by
  classical
  cases i with
  | inl j => simp only [attenuationClockSide, ite_eq_left h.1, attenuationRootSiteSide]
  | inr j => rfl

theorem attenuationClockSide_large [NeZero d] (P : FixedTerminalPrototype d Sites Edges L)
    {A x u : ℝ} (hx : 0 ≤ x) (hu : 0 < u) (minLevel : ℕ) :
    {i | u ≤ attenuationClockSide P A minLevel x i} =
      attenuationRootLargeSites P A minLevel x u := by
  classical
  rw [attenuationRootLargeSites_eq_labels P hx hu]
  ext i
  constructor
  · intro hi
    change u ≤ attenuationClockSide P A minLevel x i at hi
    cases i with
    | inl j =>
      by_cases hj : FrameWhitneyMaximal minLevel j.2.2.1 j.2.2.2 A
      · simp only [attenuationClockSide, ite_eq_left hj] at hi
        exact ⟨⟨hj, attenuationFlatRawSide_pos hu ⟨hj, hi⟩⟩, hi⟩
      · simp only [attenuationClockSide, ite_eq_right hj] at hi
        exact (hu.not_ge hi).elim
    | inr j =>
      change u ≤ x * P.side j at hi
      have hx' : 0 < x := by
        by_contra! h
        rw [le_antisymm h hx, zero_mul] at hi
        exact hu.not_ge hi
      exact ⟨hx', hi⟩
  · rintro ⟨h, hi⟩
    change u ≤ attenuationClockSide P A minLevel x i
    rwa [attenuationClockSide_eq_of_active P h]

theorem attenuationClockSide_mem_Icc (P : FixedTerminalPrototype (d+1) Sites Edges L)
    {x q : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hP : ∀ i, P.side i ∈ Icc (0 : ℝ) q)
    (A : ℝ) (minLevel : ℕ) (hLevel : resetOctadicSide minLevel ≤ q)
    (i : AttenuationLabel (d+1) Sites) :
    attenuationClockSide P A minLevel x i ∈ Icc (0 : ℝ) q := by
  classical
  cases i with
  | inl j =>
    by_cases hj : FrameWhitneyMaximal minLevel j.2.2.1 j.2.2.2 A
    · simp only [attenuationClockSide, ite_eq_left hj, attenuationFlatSiteSide]
      let b := initialFrameBox x j.1.val
      have hp : pitch b ≤ b.width 0 := Finset.inf'_le _ (Finset.mem_univ 0)
      have hb : b.width 0 ≤ 1 := by
        dsimp only [b]
        rw [initialFrameBox_width]
        split_ifs
        · exact hx.2
        · change (1-x)/2 ≤ 1
          linarith [hx.1]
      have hRaw := frameCubeSide_nonneg (initialFrameBox_width_nonneg hx j.1.val) j.2.1
      have hRaw' := (frameCubeSide_le_pitch (initialFrameBox_width_nonneg hx j.1.val) j.2.1).trans
        (hp.trans hb)
      have hRelative := resetOctadicSide_pos j.2.2.1
      exact ⟨mul_nonneg hRaw hRelative.le,
        (mul_le_of_le_one_left hRelative.le hRaw').trans (hj.1.side_le_minLevel.trans hLevel)⟩
    · simpa only [attenuationClockSide, ite_eq_right hj] using
        (show (0 : ℝ) ∈ Icc (0 : ℝ) q from ⟨le_rfl, (resetOctadicSide_pos _).le.trans hLevel⟩)
  | inr j =>
    exact ⟨mul_nonneg hx.1 (hP j).1, (mul_le_of_le_one_left (hP j).1 hx.2).trans (hP j).2⟩

section AddressTransport

variable {ι X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}

/-- Coding by the positive sites transfers the actual first support
identity to almost every encoded trajectory. -/
theorem NestedAddressCells.ae_firstLetter_in_support
    (cells : NestedAddressCells ι X μ) (a₀ : ι) (support : ι → Set X)
    (hSite : ∀ i, cells.cell 1 (fun _ => i) ⊆ support i) :
    ∀ᵐ z ∂μ, z ∈ support (cells.encode a₀ z 0) := by
  filter_upwards [cells.ae_covered] with z hz
  apply hSite (cells.encode a₀ z 0)
  apply (cells.encode_mem_cylinder_iff_mem_cell hz a₀ (fun _ : Fin 1 => cells.encode a₀ z 0)).mp
  change addressPrefix 1 (cells.encode a₀ z) = _
  funext i
  have h : i = 0 := Subsingleton.elim _ _
  subst i
  rfl

end AddressTransport

/-- The clock counts precisely the active physical sites above each positive threshold. -/
theorem attenuationClockSide_uniform_count [NeZero d]
    {P : FixedTerminalPrototype d Sites Edges L} (packing : FixedTerminalFacePacking P Faces)
    [Fintype Faces] {A : ℝ} (hA : 0 < A) (minLevel : ℕ) :
    (∀ u > 0, {i | ∃ x : Icc (0 : ℝ) 1, u ≤ attenuationClockSide P A minLevel x.val i}.Finite) ∧
      ∀ (x : Icc (0 : ℝ) 1) u, 0 < u →
        (({i | u ≤ attenuationClockSide P A minLevel x.val i}.ncard : ℝ)) ≤
          (1 + ∑ f, (packing.extent f)^d) * u^(-(d : ℝ)) := by
  constructor
  · intro u hu
    refine (attenuationRootLargeSites_uniform_count packing hA hu minLevel).1.subset ?_
    rintro i ⟨x, hi⟩
    exact ⟨x.val, x.property, attenuationClockSide_large P x.property.1 hu minLevel ▸ hi⟩
  · intro x u hu
    rw [attenuationClockSide_large P x.property.1 hu minLevel,
      Real.rpow_neg hu.le, Real.rpow_natCast, ← div_eq_mul_inv]
    exact (attenuationRootLargeSites_uniform_count packing hA hu minLevel).2 x.val x.property

/-- The first-letter pushforward of the physical small-support estimate. -/
theorem uniform_attenuationClock_root_tail
    [Fintype Edges]
    [MeasurableSpace (AttenuationLabel (d+1) Sites)] [Countable (AttenuationLabel (d+1) Sites)]
    [MeasurableSingletonClass (AttenuationLabel (d+1) Sites)]
    (P : FixedTerminalPrototype (d+1) Sites Edges L)
    {K M τ η A a : ℝ} (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M)
    (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2)) (hη : 0 ≤ η)
    (hA : 0 < A) (ha : 0 < a) (hL : 0 < L) (minLevel : ℕ)
    {root : Icc (0 : ℝ) 1 → ProbabilityMeasure (ℕ → AttenuationLabel (d+1) Sites)}
    (physical : PhysicalRootMotion (d+1) root)
    (hPhase : ∀ x, OutwardPhaseModels (d+1) K M τ (physical.domain x))
    (hRoot : ∀ x, FrameHeightEnvelope (physical.domain x) η (initialRootBox (d+1)))
    (hCenter : ∀ x, FrameHeightEnvelope (physical.domain x) η (initialCenterBox x.val (d+1)))
    {frozen : Icc (0 : ℝ) 1 → Set (Ambient ((d+1)+1))}
    (hPlaced : ∀ x (m : InitialFrameLabel (d+1)) w,
      0 < pitch (frameBoxAt (initialFrameBox x.val m.val) w) →
      FrameThinResetSources (frozen x) (physical.domain x) η (frameBoxAt (initialFrameBox x.val m.val) w))
    (encode : Icc (0 : ℝ) 1 → Ambient ((d+1)+1) → ℕ → AttenuationLabel (d+1) Sites)
    (hLaw : ∀ x, MeasurePreserving (encode x)
      (normalizeOn (planarEntranceMeasure (physical.open_domain x)) (frameCylinder (initialRootBox (d+1))))
      (root x : Measure (ℕ → AttenuationLabel (d+1) Sites)))
    (hFirst : ∀ x, ∀ᵐ z ∂normalizeOn (planarEntranceMeasure (physical.open_domain x))
        (frameCylinder (initialRootBox (d+1))),
      attenuationRootSiteActive A minLevel x.val (encode x z 0) ∧
        z ∈ attenuationRootSiteSupport P x.val a (encode x z 0)) :
    ∃ B β : ℝ, 0 < B ∧ 0 < β ∧ ∀ x u, 0 < u →
      (root x : Measure (ℕ → AttenuationLabel (d+1) Sites)).real
        {y | attenuationClockSide P A minLevel x.val (y 0) ≤ u} ≤ B*u^β := by
  obtain ⟨B, β, hB, hβ, hTail⟩ :=
    uniform_attenuation_root_planar_tail P hK hM hτ hτK hη hA ha hL minLevel
  refine ⟨B, β, hB, hβ, ?_⟩
  intro x u hu
  let side := fun (x : Icc (0 : ℝ) 1) => attenuationClockSide P A minLevel x.val
  let S := {y : ℕ → AttenuationLabel (d+1) Sites | side x (y 0) ≤ u}
  have hS : MeasurableSet S :=
    (measurable_pi_apply (X := fun _ : ℕ => AttenuationLabel (d+1) Sites) 0)
      ((Set.to_countable {i | side x i ≤ u}).measurableSet)
  have hMass : (root x : Measure (ℕ → AttenuationLabel (d+1) Sites)) S ≤ ENNReal.ofReal (B*u^β) := by
    rw [← (hLaw x).map_eq, Measure.map_apply (hLaw x).measurable hS]
    refine (measure_mono_ae ?_).trans
      (hTail (physical.open_domain x) (hPhase x) (hRoot x) x.property (hCenter x) (hPlaced x) hu)
    rw [attenuationRootSmallSupports_eq_labels]
    filter_upwards [hFirst x] with z hz hsz
    change side x (encode x z 0) ≤ u at hsz
    rw [show side x (encode x z 0) = attenuationRootSiteSide P x.val (encode x z 0) from
      attenuationClockSide_eq_of_active P hz.1] at hsz
    exact mem_iUnion.mpr ⟨⟨encode x z 0, hz.1, hsz⟩, hz.2⟩
  simpa only [Measure.real, ENNReal.toReal_ofReal (mul_nonneg hB.le (Real.rpow_nonneg hu.le _))]
    using ENNReal.toReal_mono ENNReal.ofReal_ne_top hMass

/-- The actual marked support mass and packing estimates imply continuity
of the stationary score once the first-letter coding, root motion and
stationary comparison are installed. -/
theorem continuous_attenuation_score_of_physical_sites
    [Fintype Edges] [Fintype Faces]
    [MeasurableSpace (AttenuationLabel (d+1) Sites)] [Countable (AttenuationLabel (d+1) Sites)]
    [TopologicalSpace (AttenuationLabel (d+1) Sites)] [DiscreteTopology (AttenuationLabel (d+1) Sites)]
    [BorelSpace (AttenuationLabel (d+1) Sites)]
    {P : FixedTerminalPrototype (d+1) Sites Edges L} (packing : FixedTerminalFacePacking P Faces)
    {K M τ η A a C θ q : ℝ} (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M)
    (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2)) (hη : 0 ≤ η)
    (hA : 0 < A) (ha : 0 < a) (hL : 0 < L)
    (minLevel : ℕ) (hLevel : resetOctadicSide minLevel ≤ q)
    (hq₀ : 0 < q) (hq₁ : q < 1) (hqP : ∀ i, P.side i ∈ Icc (0 : ℝ) q)
    {root : Icc (0 : ℝ) 1 → ProbabilityMeasure (ℕ → AttenuationLabel (d+1) Sites)}
    (physical : PhysicalRootMotion (d+1) root)
    (π : Icc (0 : ℝ) 1 → ProbabilityMeasure (ℕ → AttenuationLabel (d+1) Sites))
    (hStat : ∀ x, MeasurePreserving (addressShift 1) (π x : Measure (ℕ → AttenuationLabel (d+1) Sites)) (π x : Measure (ℕ → AttenuationLabel (d+1) Sites)))
    (hC : 0 < C) (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hPower : ∀ x, AddressPowerComparison (π x : Measure (ℕ → AttenuationLabel (d+1) Sites)) (root x : Measure (ℕ → AttenuationLabel (d+1) Sites)) C θ)
    (hPhase : ∀ x, OutwardPhaseModels (d+1) K M τ (physical.domain x))
    (hRoot : ∀ x, FrameHeightEnvelope (physical.domain x) η (initialRootBox (d+1)))
    (hCenter : ∀ x, FrameHeightEnvelope (physical.domain x) η (initialCenterBox x.val (d+1)))
    {frozen : Icc (0 : ℝ) 1 → Set (Ambient ((d+1)+1))}
    (hPlaced : ∀ x (m : InitialFrameLabel (d+1)) w, 0 < pitch (frameBoxAt (initialFrameBox x.val m.val) w) →
      FrameThinResetSources (frozen x) (physical.domain x) η (frameBoxAt (initialFrameBox x.val m.val) w))
    (encode : Icc (0 : ℝ) 1 → Ambient ((d+1)+1) → ℕ → AttenuationLabel (d+1) Sites)
    (hLaw : ∀ x, MeasurePreserving (encode x)
      (normalizeOn (planarEntranceMeasure (physical.open_domain x)) (frameCylinder (initialRootBox (d+1))))
      (root x : Measure (ℕ → AttenuationLabel (d+1) Sites)))
    (hFirst : ∀ x, ∀ᵐ z ∂normalizeOn (planarEntranceMeasure (physical.open_domain x))
        (frameCylinder (initialRootBox (d+1))),
      attenuationRootSiteActive A minLevel x.val (encode x z 0) ∧
        z ∈ attenuationRootSiteSupport P x.val a (encode x z 0)) :
    Continuous fun (x : Icc (0 : ℝ) 1) => max 0
      ((∫ y, addressInfiniteConditionalInformation (π x : Measure (ℕ → AttenuationLabel (d+1) Sites)) y
          ∂(π x : Measure (ℕ → AttenuationLabel (d+1) Sites))) /
        (∫ y, addressLogContraction (attenuationClockSide P A minLevel x.val) y
          ∂(π x : Measure (ℕ → AttenuationLabel (d+1) Sites))) - ((d+1 : ℕ) : ℝ)) := by
  obtain ⟨B, β, hB, hβ, hTail⟩ := uniform_attenuationClock_root_tail P hK hM hτ hτK
    hη hA ha hL minLevel physical hPhase hRoot hCenter hPlaced encode hLaw hFirst
  obtain ⟨hFinite, hCount⟩ := attenuationClockSide_uniform_count packing hA minLevel
  exact continuous_stationary_score_of_root_side_power root π
    (fun x => attenuationClockSide P A minLevel x.val) hStat hC hθ hθ₁ hPower
    physical.continuous_rootCylinder hq₀ hq₁
    (fun x => attenuationClockSide_mem_Icc P x.property hqP A minLevel hLevel)
    (fun i => (continuous_attenuationClockSide P A minLevel i).comp continuous_subtype_val)
    hFinite hB.le hβ hCount (fun x u hu _ => hTail x u hu) ((d+1 : ℕ) : ℝ)

end

end ABG5
