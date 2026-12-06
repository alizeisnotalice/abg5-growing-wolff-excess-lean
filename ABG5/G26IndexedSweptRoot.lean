module

public import ABG5.G26LiteralCenteredReference
public import ABG5.CenteredAttenuationWorldMetric
public import ABG5.AttenuationMetricTrap
public import ABG5.SidePowerContinuity

/-! Restrict the actual full-amplitude root law to the installed chart sites. -/

@[expose] public section

namespace ABG5

open Filter Harmonic MeasureTheory Set
open scoped Topology

noncomputable section

set_option maxHeartbeats 1000000

local notation "Amp" => Icc (0 : ℝ) 1
local notation "full" => (⟨1, by simp⟩ : Amp)

namespace ResetMotion

variable {n : ℕ} {X I : Type*} [TopologicalSpace X]
  (G : ResetMotion (n+1+1) X I) (t : X)

theorem activeMotion_wordAperture_eq (R : Set (Ambient (n+1+1))) (w : List (G.ActiveSite t)) :
    (G.activeMotion t).wordAperture () R w = G.wordAperture t R (w.map ActiveSite.forget) := by
  simp only [wordAperture, activeMotion_siteWidth, activeMotion_wordMap]

theorem activeMotion_wordBoundaryCell_eq (R : Set (Ambient (n+1+1))) (w : List (G.ActiveSite t)) :
    (G.activeMotion t).wordBoundaryCell () R w = G.wordBoundaryCell t R (w.map ActiveSite.forget) := by
  rw [wordBoundaryCell, wordBoundaryCell, G.activeMotion_fluid, G.activeMotion_wordAperture_eq]

theorem activeMotion_mounted (h : G.Mounted) : (G.activeMotion t).Mounted := by
  intro _ w z hz hw
  rw [G.activeMotion_wordMap, G.activeMotion_ancestorFluid]
  exact h t (w.map ActiveSite.forget) z hz (G.activeMotion_physicalWidth t w ▸ hw)

theorem activeMotion_centeredFirstGeneration {b η : ℝ} (h : G.CenteredFirstGeneration t b η) :
    (G.activeMotion t).CenteredFirstGeneration () b η := by
  let H := G.activeMotion t
  have hMap (i : H.ActiveSite ()) :
      ((H.activeMotion ()).placedWord () (H.activeMotion_ratio_pos ()) [i] :
        Ambient (n+1+1) → Ambient (n+1+1)) =
        H.placedWord () (G.activeMotion_ratio_pos t) [i.val] := by
    funext z
    rw [placedWord, (H.activeMotion ()).wordSimilarity_apply, H.activeMotion_wordMap,
      placedWord, (G.activeMotion t).wordSimilarity_apply]
    rfl
  have hPiece : (H.activeMotion ()).piece () [] = H.piece () [] := by
    simpa only [List.map_nil] using H.activeMotion_piece () []
  refine ⟨hPiece.symm ▸ h.cap_inside, hPiece.symm ▸ h.cap_thin, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [hMap]
    exact h.child_inside i.val
  · intro i j hij
    rw [hMap, hMap]
    exact h.siblings (fun he => hij (Subtype.ext he))
  · intro i z hz
    rw [hMap, hPiece]
    exact h.flat i.val z hz
  · intro i
    rw [hMap]
    exact h.child_thin i.val

theorem activeMotion_centeredRootMeasure : (G.activeMotion t).centeredRootMeasure () =
    G.centeredRootMeasure t := by
  let f (U : {U : Set (Ambient (n+1+1)) // IsOpen U}) :=
    normalizeOn (planarEntranceMeasure U.2) (frameCylinder (centeredAttenuationRootBox (n+1)))
  change f ⟨(G.activeMotion t).fluid (), (G.activeMotion t).open_fluid ()⟩ =
    f ⟨G.fluid t, G.open_fluid t⟩
  exact congrArg f (Subtype.ext (G.activeMotion_fluid t))

end ResetMotion

variable {k : ℕ} {η : ℝ} {cap : Set (Space k)} {p : Space k}

namespace G26LiteralReferenceData

variable (r : G26LiteralReferenceData k η cap p)

abbrev FullSite := r.motion.ActiveSite full

instance : MeasurableSpace r.FullSite := ⊤
instance : MeasurableSingletonClass r.FullSite := ⟨fun _ => trivial⟩
instance : Countable r.FullSite := by
  let := r.label_countable
  exact inferInstanceAs (Countable {i : r.Label // 0 < r.motion.ratio full i})

def fullActiveMotion : ResetMotion (k+3) Unit r.FullSite := r.motion.activeMotion full

theorem fullActiveMotion_fluid : r.fullActiveMotion.fluid () = r.motion.fluid full :=
  r.motion.activeMotion_fluid _

theorem fullActiveMotion_firstGeneration :
    r.fullActiveMotion.CenteredFirstGeneration () r.aperture_width η :=
  r.motion.activeMotion_centeredFirstGeneration _ (r.first_generation full)

theorem fullActiveMotion_mounted : r.fullActiveMotion.Mounted :=
  r.motion.activeMotion_mounted _ r.mounted

theorem fullActiveMotion_centeredRootMeasure :
    r.fullActiveMotion.centeredRootMeasure () = r.motion.centeredRootMeasure full :=
  r.motion.activeMotion_centeredRootMeasure _

local notation "W" => resetDoublePyramid (sweepUnitBase (k+2)) r.aperture_width
local notation "T" => horizontalTranslate (centeredAttenuationMidpoint (k+2))

theorem full_centered_coverage (m : ℕ) :
    ∀ᵐ z ∂r.fullActiveMotion.centeredRootMeasure (),
      ∃ w : Fin m → r.FullSite, z ∈ r.fullActiveMotion.wordBoundaryCell () W (List.ofFn w) := by
  let := r.label_measurable
  have hCov := r.root_data.coverage full m
  rw [← r.motion.centeredRootMeasure_map_midpoint] at hCov
  have hCov' := (T).measurableEmbedding.ae_map_iff.mp hCov
  rw [r.fullActiveMotion_centeredRootMeasure]
  filter_upwards [hCov'] with z hz
  obtain ⟨w,hw⟩ := hz
  rw [← r.motion.image_centeredWordBoundaryCell] at hw
  have hSmall := (T).injective.mem_set_image.mp hw
  have hAperture := hSmall.2
  have hWidth : 0 < r.motion.siteWidth full (List.ofFn w) := by
    by_contra h
    rw [ResetMotion.wordAperture, ite_eq_right h] at hAperture
    exact hAperture
  obtain ⟨v,hv⟩ := r.motion.exists_active_word_of_width_pos full (List.ofFn w) hWidth
  have hLen : v.length = m := by simpa only [List.length_map, List.length_ofFn] using congrArg List.length hv
  let u : Fin m → r.FullSite := fun i => v.get (i.cast hLen.symm)
  have hV : List.ofFn u = v := by
    apply List.ext_get
    · simpa only [List.length_ofFn] using hLen.symm
    · intro i hi hj
      simp [u]
  refine ⟨u,?_⟩
  rw [show r.fullActiveMotion = r.motion.activeMotion full from rfl,
    r.motion.activeMotion_wordBoundaryCell_eq, hV, hv]
  refine ⟨hSmall.1,?_⟩
  rw [ResetMotion.wordAperture, ite_eq_left hWidth] at hAperture ⊢
  have hPos : 0 ≤ r.aperture_width := by linarith [r.thin_positive,r.thin_lt_aperture]
  exact image_mono (resetDoublePyramid_mono_aperture _ (by linarith)) hAperture

local instance : MeasurableSpace r.Label := r.label_measurable
local instance : MeasurableSingletonClass r.Label := r.label_measurable_singleton
local instance : Countable r.Label := r.label_countable

theorem full_cylinder_law (m : ℕ) (w : Fin m → r.Label) :
    (r.root_data.law full : Measure (ℕ → r.Label)) (addressCylinder w) =
      r.motion.centeredRootMeasure full (r.motion.wordBoundaryCell full W (List.ofFn w)) :=
  (r.root_data.cylinder_law full m w).trans (r.motion.centeredWorldRootMeasure_boundaryCell _ _ _)

theorem full_law_ae_active : ∀ᵐ ω ∂(r.root_data.law full : Measure (ℕ → r.Label)),
    ∀ j, 0 < r.motion.ratio full (ω j) := by
  let ν : Measure (ℕ → r.Label) := r.root_data.law full
  refine ae_all_iff.mpr fun j => ?_
  have hZero (w : {w : Fin (j+1) → r.Label // ν (addressCylinder w) = 0}) :
      ∀ᵐ ω ∂ν, ω ∉ addressCylinder w.val := ae_iff.mpr (by simpa using w.property)
  filter_upwards [ae_all_iff.mpr hZero] with ω hω
  let w := addressPrefix (j+1) ω
  have hC : ν (addressCylinder w) ≠ 0 := fun h => hω ⟨w,h⟩ rfl
  have hWidth : 0 < r.motion.siteWidth full (List.ofFn w) := by
    by_contra hn
    apply hC
    rw [r.full_cylinder_law]
    rw [ResetMotion.wordBoundaryCell, ResetMotion.wordAperture, ite_eq_right hn, inter_empty, measure_empty]
  obtain ⟨v,hv⟩ := r.motion.exists_active_word_of_width_pos full (List.ofFn w) hWidth
  have hMem : ω j ∈ v.map ResetMotion.ActiveSite.forget := by
    rw [hv]
    exact List.mem_ofFn.mpr ⟨Fin.last j,rfl⟩
  obtain ⟨i,_,hi⟩ := List.mem_map.mp hMem
  exact hi ▸ i.property

instance : Nonempty r.FullSite := by
  obtain ⟨ω,hω⟩ := r.full_law_ae_active.exists
  exact ⟨⟨ω 0,hω 0⟩⟩

def fullActivate (i : r.Label) : r.FullSite :=
  if h : 0 < r.motion.ratio full i then ⟨i,h⟩ else Classical.choice inferInstance

theorem fullActivate_val {i : r.Label} (hi : 0 < r.motion.ratio full i) :
    (r.fullActivate i).val = i := by
  have hEq : r.fullActivate i = (⟨i,hi⟩ : r.FullSite) := by
    unfold fullActivate
    exact dite_eq_left hi
  exact congrArg (fun s : r.FullSite => s.val) hEq

def fullActiveAddress (ω : ℕ → r.Label) : ℕ → r.FullSite := fun j => r.fullActivate (ω j)

theorem measurable_fullActiveAddress : Measurable r.fullActiveAddress :=
  Measurable.of_eval fun j => (measurable_of_countable r.fullActivate).comp (measurable_pi_apply j)

def fullActiveLaw : ProbabilityMeasure (ℕ → r.FullSite) :=
  (r.root_data.law full).map r.fullActiveAddress

def fullActiveCode (z : Space k) : ℕ → r.FullSite :=
  r.fullActiveAddress (r.root_data.encoder full (T z))

theorem fullActiveCode_preserving : MeasurePreserving r.fullActiveCode
    (r.fullActiveMotion.centeredRootMeasure ()) r.fullActiveLaw := by
  have hT : MeasurePreserving T (r.fullActiveMotion.centeredRootMeasure ())
      (r.motion.centeredWorldRootMeasure full) :=
    ⟨(T).measurable, by rw [r.fullActiveMotion_centeredRootMeasure, r.motion.centeredRootMeasure_map_midpoint]⟩
  exact (show MeasurePreserving r.fullActiveAddress (r.root_data.law full : Measure (ℕ → r.Label))
    r.fullActiveLaw from ⟨r.measurable_fullActiveAddress,rfl⟩).comp
      ((r.root_data.encoder_law full).comp hT)

theorem fullActiveLaw_cylinder (m : ℕ) (w : Fin m → r.FullSite) :
    (r.fullActiveLaw : Measure (ℕ → r.FullSite)) (addressCylinder w) =
      r.fullActiveMotion.centeredRootMeasure () (r.fullActiveMotion.wordBoundaryCell () W (List.ofFn w)) := by
  let ν : Measure (ℕ → r.Label) := r.root_data.law full
  let liftWord : Fin m → r.Label := fun j => (w j).val
  have hRelabel : r.fullActiveAddress ⁻¹' addressCylinder w =ᵐ[ν] addressCylinder liftWord := by
    filter_upwards [r.full_law_ae_active] with ω hω
    change addressPrefix m (r.fullActiveAddress ω) = w ↔ addressPrefix m ω = liftWord
    constructor
    · intro h
      funext j
      have q : (r.fullActivate (ω j)).val = (w j).val := congrArg (fun l => (l j).val) h
      rwa [r.fullActivate_val (hω j)] at q
    · intro h
      funext j
      apply Subtype.ext
      change (r.fullActivate (ω j)).val = (w j).val
      rw [r.fullActivate_val (hω j)]
      exact congrFun h j
  rw [show (r.fullActiveLaw : Measure _) = ν.map r.fullActiveAddress from rfl,
    Measure.map_apply r.measurable_fullActiveAddress (addressFiltration.le m _ (measurableSet_addressCylinder w)),
    measure_congr hRelabel, r.full_cylinder_law, r.fullActiveMotion_centeredRootMeasure]
  rw [show r.fullActiveMotion = r.motion.activeMotion full from rfl, r.motion.activeMotion_wordBoundaryCell_eq]
  rw [List.map_ofFn]
  rfl

theorem fullActiveCode_first : ∀ᵐ z ∂r.fullActiveMotion.centeredRootMeasure (),
    z ∈ r.fullActiveMotion.wordAperture () W [r.fullActiveCode z 0] := by
  have hFirst := r.root_data.first_active full
  rw [← r.motion.centeredRootMeasure_map_midpoint] at hFirst
  have hCentered := (T).measurableEmbedding.ae_map_iff.mp hFirst
  rw [r.fullActiveMotion_centeredRootMeasure]
  filter_upwards [hCentered] with z hz
  rw [show r.fullActiveMotion = r.motion.activeMotion full from rfl, r.motion.activeMotion_wordAperture_eq]
  have hLabel : (r.fullActiveCode z 0).val = r.root_data.encoder full (T z) 0 := r.fullActivate_val hz.1
  change z ∈ r.motion.wordAperture full W [(r.fullActiveCode z 0).val]
  rw [hLabel]
  exact (T).injective.mem_set_image.mp hz.2

theorem fullActiveLaw_side_tail : ∃ D β : ℝ, 0 < D ∧ 0 < β ∧ ∀ u > 0,
    (r.fullActiveLaw : Measure (ℕ → r.FullSite)).real
      {w | r.fullActiveMotion.ratio () (w 0) ≤ u} ≤ D*u^β := by
  obtain ⟨D,β,hD,hβ,hTail⟩ := r.root_side_tail
  refine ⟨D,β,hD,hβ,fun u hu => ?_⟩
  let S := {w : ℕ → r.FullSite | r.fullActiveMotion.ratio () (w 0) ≤ u}
  have hS : MeasurableSet S := by
    change MeasurableSet ((fun w : ℕ → r.FullSite => w 0) ⁻¹'
      {i : r.FullSite | r.fullActiveMotion.ratio () i ≤ u})
    exact (measurable_pi_apply 0) (Set.to_countable _).measurableSet
  let ν : Measure (ℕ → r.Label) := r.root_data.law full
  have hA : r.fullActiveAddress ⁻¹' S =ᵐ[ν] {w | r.motion.ratio full (w 0) ≤ u} := by
    filter_upwards [r.full_law_ae_active] with w hw
    change r.motion.ratio full (r.fullActivate (w 0)).val ≤ u ↔ r.motion.ratio full (w 0) ≤ u
    rw [r.fullActivate_val (hw 0)]
  change (ν.map r.fullActiveAddress).real S ≤ D*u^β
  rw [measureReal_def, Measure.map_apply r.measurable_fullActiveAddress hS, measure_congr hA]
  exact hTail full u hu

theorem fullActiveLaw_count : ∃ H : ℝ, ∀ u > 0,
    (({i | u ≤ r.fullActiveMotion.ratio () i}.ncard : ℝ)) ≤ H*u ^ (-((k+2 : ℕ) : ℝ)) := by
  obtain ⟨H,hH⟩ := r.root_side_count
  refine ⟨H,fun u hu => ?_⟩
  have hFinite : {i : r.Label | u ≤ r.motion.ratio full i}.Finite :=
    (r.motion.finite_large_labels u hu).subset (fun _ hi => ⟨full,hi⟩)
  have hCard : {i | u ≤ r.fullActiveMotion.ratio () i}.ncard ≤
      {i : r.Label | u ≤ r.motion.ratio full i}.ncard :=
    Set.ncard_le_ncard_of_injOn Subtype.val (fun _ hi => hi) Subtype.val_injective.injOn hFinite
  exact (by exact_mod_cast hCard : (({i | u ≤ r.fullActiveMotion.ratio () i}.ncard : ℕ) : ℝ) ≤
    (({i : r.Label | u ≤ r.motion.ratio full i}.ncard : ℕ) : ℝ)).trans (hH full u hu)

set_option maxHeartbeats 3000000 in
theorem fullActiveLaw_stationary_integrability (π : ProbabilityMeasure (ℕ → r.FullSite))
    (hStat : MeasurePreserving (addressShift 1) (π : Measure (ℕ → r.FullSite)) π)
    {C a : ℝ} (hC : 0 < C) (ha : 0 < a)
    (hPower : AddressPowerComparison (π : Measure (ℕ → r.FullSite)) r.fullActiveLaw C a) :
    Summable (fun i => Real.negMulLog ((π : Measure (ℕ → r.FullSite)).real {w | w 0 = i})) ∧
      Integrable (addressLogContraction (r.fullActiveMotion.ratio ())) (π : Measure (ℕ → r.FullSite)) := by
  obtain ⟨D,β,hD,hβ,hTail⟩ := r.fullActiveLaw_side_tail
  obtain ⟨H,hCount⟩ := r.fullActiveLaw_count
  exact (stationary_address_moments_of_root_side_power
    (r.fullActiveLaw : Measure (ℕ → r.FullSite)) (π : Measure (ℕ → r.FullSite)) (r.fullActiveMotion.ratio ())
    hStat hC ha hPower
    (fun i => ⟨(r.fullActiveMotion.ratio_bounds () i).1,
      (r.fullActiveMotion.ratio_bounds () i).2.trans r.fullActiveMotion.contraction_lt_one.le⟩)
    (fun u hu => (r.fullActiveMotion.finite_large_labels u hu).subset (fun _ hi => ⟨(),hi⟩))
    hD.le hβ hCount (fun u hu _ => hTail u hu)).imp_right And.left

theorem fullActiveLaw_metric {K M τ : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hPhase : OutwardPhaseModels (k+2) K M τ (r.motion.fluid full)) :
    ∃ metric : AddressMetricCoding (r.fullActiveLaw : Measure (ℕ → r.FullSite))
        (r.fullActiveMotion.centeredRootMeasure ()),
      (∀ m w, metric.cell m w = r.fullActiveMotion.wordAperture () W (List.ofFn w)) ∧
      Nonempty (AddressBallTrap metric (r.fullActiveMotion.ratio ())) := by
  have hηb : η < r.aperture_width := by linarith [r.thin_positive,r.thin_lt_aperture]
  exact r.fullActiveMotion.exists_centeredPhysical_metricTrap r.thin_positive.le hηb r.base_eq
    r.fullActiveMotion_mounted (fun _ => r.fullActiveMotion_fluid.symm ▸ r.lower_thin full)
    (fun t => by cases t; exact r.fullActiveMotion_firstGeneration) hK hM hτ hτK
    (fun _ => r.fullActiveMotion_fluid.symm ▸ hPhase) (Classical.choice inferInstance) (fun _ => r.fullActiveLaw)
    (fun t => by cases t; exact r.full_centered_coverage)
    (fun t => by cases t; exact r.fullActiveLaw_cylinder) ()

theorem fullActiveRootMeasure_eq_pyramid {K M τ c : ℝ} (hc : η < c)
    (hPhase : OutwardPhaseModels (k+2) K M τ (r.motion.fluid full)) :
    r.fullActiveMotion.centeredRootMeasure () =
      normalizeOn (planarEntranceMeasure (r.motion.open_fluid full)) (rootDoublePyramid 0 1 c) := by
  rw [r.fullActiveMotion_centeredRootMeasure, r.motion.centeredRootMeasure_eq_return full
    r.thin_positive.le hc r.base_eq (r.lower_thin full) hPhase]
  obtain ⟨H,hFloor⟩ := hPhase.lower
  have hFront := planarEntranceMeasure_ae_frontier (r.motion.open_fluid full) hPhase.upper hFloor
  have hSets : doublePyramidRoot (r.motion.fluid full) 0 1 c
      =ᵐ[planarEntranceMeasure (r.motion.open_fluid full)] rootDoublePyramid 0 1 c := by
    filter_upwards [hFront] with x hx
    exact ⟨And.right, fun h => ⟨hx,h⟩⟩
  unfold normalizeOn
  rw [measure_congr hSets, Measure.restrict_congr_set hSets]

end G26LiteralReferenceData

namespace G26LiteralChartReferenceData

variable {Faces : Type} {charts : Faces → TiltedTerminalChart (k+2)}
  {A b K M τ : ℝ} {minLevel : ℕ}
  (r : G26LiteralChartReferenceData k η cap p charts A b minLevel K M τ)

/-- The literal active subtype consists of exactly the supplied chart sites. -/
def terminalFullEquiv : G26TerminalSites charts A minLevel ≃ r.data.FullSite :=
  Equiv.ofBijective r.terminal_activeLabel_full (by
    constructor
    · intro s s' h
      exact Sum.inr.inj (r.label_equiv.injective (congrArg Subtype.val h))
    · intro i
      obtain ⟨l,hl⟩ := r.label_equiv.surjective i.val
      cases l with
      | inl j =>
        have h := i.property
        rw [← hl, r.flat_inactive_full] at h
        exact (lt_irrefl _ h).elim
      | inr s => exact ⟨s,Subtype.ext hl⟩)

theorem terminalFullEquiv_ratio (i : r.data.FullSite) :
    r.data.fullActiveMotion.ratio () i = resetOctadicSide (r.terminalFullEquiv.symm i).1.2.1 := by
  obtain ⟨s,rfl⟩ := r.terminalFullEquiv.surjective i
  rw [Equiv.symm_apply_apply]
  exact r.terminal_ratio_full s

end G26LiteralChartReferenceData

end
end ABG5
