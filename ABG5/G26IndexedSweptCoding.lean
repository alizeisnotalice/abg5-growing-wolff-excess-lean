module

public import ABG5.G26IndexedSweptRoot
public import ABG5.OctadicPhysicalRaise

/-! The depth-indexed coding of the actual swept reference in the raise coordinates. -/

@[expose] public section

namespace ABG5

open Filter Harmonic MeasureTheory Metric Set
open scoped Topology

noncomputable section

local notation "Amp" => Icc (0 : ℝ) 1
local notation "full" => (⟨1, by simp⟩ : Amp)

def g26SweptCoordinateSwap (k : ℕ) : Space k ≃ᵢ Space k where
  toFun := capVerticalSwap (k+1)
  invFun := capVerticalSwap (k+1)
  left_inv := capVerticalSwap_involutive (k+1)
  right_inv := capVerticalSwap_involutive (k+1)
  isometry_toFun := Isometry.of_dist_eq (fun x y => by
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    congr 1
    exact Fintype.sum_equiv (Equiv.swap (Fin.last (k+2)) (Fin.last (k+1)).castSucc) _ _
      (fun _ => rfl))

def g26SweptObservation (k : ℕ) (c : ℝ) : Set (Space k) :=
  capVerticalSwap (k+1) ⁻¹' rootDoublePyramid 0 1 c

private def AddressMetricCoding.isometricImage {I E : Type*} [MeasurableSpace I]
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E] {root : Measure (ℕ → I)} {μ : Measure E}
    (K : AddressMetricCoding root μ) (e : E ≃ᵢ E) : AddressMetricCoding root (μ.map e) where
  point := e ∘ K.point
  measurable_point := e.toHomeomorph.measurable.comp K.measurable_point
  map_point := by
    change root.map (e.toHomeomorph ∘ K.point) = μ.map e.toHomeomorph
    rw [← Measure.map_map e.toHomeomorph.measurable K.measurable_point, K.map_point]
  cell := fun m w => e '' K.cell m w
  cell_mass := by
    intro m w
    change (μ.map e.toHomeomorph) (e.toHomeomorph '' K.cell m w) = _
    rw [e.toHomeomorph.measurableEmbedding.map_apply, e.toHomeomorph.injective.preimage_image, K.cell_mass]

private def AddressBallTrap.isometricImage {I E : Type*} [MeasurableSpace I]
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E] {root : Measure (ℕ → I)} {μ : Measure E}
    {K : AddressMetricCoding root μ} {side : I → ℝ} (h : AddressBallTrap K side) (e : E ≃ᵢ E) :
    AddressBallTrap (K.isometricImage e) side where
  width := h.width
  width_nonneg := h.width_nonneg
  width_tail := h.width_tail
  inner := by
    filter_upwards [h.inner] with x hx
    filter_upwards [hx] with m hm
    let r := Real.exp (-(addressLogScale side m x + h.width m x))
    change ∀ᵐ z ∂μ.map e.toHomeomorph, z ∈ ball (e (K.point x)) r → z ∈ e '' K.cell m (addressPrefix m x)
    rw [e.toHomeomorph.measurableEmbedding.ae_map_iff]
    filter_upwards [hm] with y hy hNear
    change e y ∈ ball (e (K.point x)) r at hNear
    exact ⟨y,hy (by simpa only [mem_ball, e.dist_eq] using hNear),rfl⟩
  outer := by
    filter_upwards [h.outer] with x hx
    filter_upwards [hx] with m hm
    let r := Real.exp (-(addressLogScale side m x - h.width m x))
    change ∀ᵐ z ∂μ.map e.toHomeomorph, z ∈ e '' K.cell m (addressPrefix m x) → z ∈ ball (e (K.point x)) r
    rw [e.toHomeomorph.measurableEmbedding.ae_map_iff]
    filter_upwards [hm] with y hy hCell
    have hNear := hy (e.injective.mem_set_image.mp hCell)
    change e y ∈ ball (e (K.point x)) r
    simpa only [mem_ball,e.dist_eq] using hNear

variable {k : ℕ} {η : ℝ} {cap : Set (Space k)} {p : Space k}

namespace G26LiteralReferenceData

variable (r : G26LiteralReferenceData k η cap p)

def sweptPhase : Set (Space k) := capVerticalSwap (k+1) ⁻¹' r.motion.fluid full

theorem isOpen_sweptPhase : IsOpen r.sweptPhase :=
  (r.motion.open_fluid full).preimage (continuous_capVerticalSwap (k+1))

theorem sweptPhase_preimage_swap : capVerticalSwap (k+1) ⁻¹' r.sweptPhase = r.motion.fluid full := by
  ext z
  change capVerticalSwap (k+1) (capVerticalSwap (k+1) z) ∈ r.motion.fluid full ↔ _
  rw [capVerticalSwap_involutive]

theorem sweptPhase_entrance : capPlanarEntranceMeasure r.isOpen_sweptPhase =
    (planarEntranceMeasure (r.motion.open_fluid full)).map (g26SweptCoordinateSwap k) := by
  let v := capVerticalSwap (k+1)
  let f (U : {U : Set (Space k) // IsOpen U}) := planarEntranceMeasure U.2
  change (f ⟨v ⁻¹' r.sweptPhase, r.isOpen_sweptPhase.preimage (continuous_capVerticalSwap _)⟩).map v =
    (f ⟨r.motion.fluid full,r.motion.open_fluid full⟩).map v
  rw [show (⟨v ⁻¹' r.sweptPhase, _⟩ : {U : Set (Space k) // IsOpen U}) =
    ⟨r.motion.fluid full, r.motion.open_fluid full⟩ from Subtype.ext r.sweptPhase_preimage_swap]

theorem sweptPhase_normalized {c K M τ : ℝ} (hc : η < c)
    (hPhase : OutwardPhaseModels (k+2) K M τ (r.motion.fluid full)) :
    normalizeOn (capPlanarEntranceMeasure r.isOpen_sweptPhase) (g26SweptObservation k c) =
      (r.fullActiveMotion.centeredRootMeasure ()).map (g26SweptCoordinateSwap k) := by
  let e := (g26SweptCoordinateSwap k).toHomeomorph
  have hObs : e '' g26SweptObservation k c = rootDoublePyramid 0 1 c := by
    change e '' (e ⁻¹' rootDoublePyramid 0 1 c) = _
    exact e.surjective.image_preimage _
  have hO : MeasurableSet (g26SweptObservation k c) :=
    ((isOpen_rootDoublePyramid (0 : Space k) 1 c).preimage (continuous_capVerticalSwap _)).measurableSet
  rw [r.sweptPhase_entrance]
  change normalizeOn ((planarEntranceMeasure (r.motion.open_fluid full)).map e.symm) _ =
    (r.fullActiveMotion.centeredRootMeasure ()).map e.symm
  rw [normalizeOn_map_homeomorph_symm _ e hO, hObs, r.fullActiveRootMeasure_eq_pyramid hc hPhase]

end G26LiteralReferenceData

namespace G26LiteralChartReferenceData

variable {Faces : Type} {charts : Faces → TiltedTerminalChart (k+2)}
  {A b K M τ : ℝ} {minLevel : ℕ}
  (r : G26LiteralChartReferenceData k η cap p charts A b minLevel K M τ)

def sweptCube (i : r.data.FullSite) : Set (Ambient (k+2)) :=
  resetOctadicCube (r.terminalFullEquiv.symm i).1.2.1 (r.terminalFullEquiv.symm i).1.2.2

def sweptPose (i : r.data.FullSite) : Space k ≃ᵢ Space k :=
  (g26CenterTerminalPose (charts (r.terminalFullEquiv.symm i).1.1).pose).trans (g26SweptCoordinateSwap k)

theorem sweptCube_wall_le (i : r.data.FullSite) (z : Space k) (hz : ABG5.dropLast z ∈ r.sweptCube i) :
    resetWall (r.sweptCube i) z ≤ r.data.fullActiveMotion.ratio () i := by
  rw [r.terminalFullEquiv_ratio]
  exact resetOctadicCube_wall_le (by omega) _ hz

theorem sweptCube_diameter (i : r.data.FullSite) {x y : Ambient (k+2)}
    (hx : x ∈ r.sweptCube i) (hy : y ∈ r.sweptCube i) :
    dist x y ≤ Real.sqrt (k+2:ℝ)*r.data.fullActiveMotion.ratio () i := by
  rw [r.terminalFullEquiv_ratio]
  simpa only [Nat.cast_add, Nat.cast_ofNat] using resetOctadicCube_dist_le hx hy

theorem sweptSite_aperture (i : r.data.FullSite) :
    r.sweptPose i '' resetDoublePyramid (r.sweptCube i) b =
      g26SweptCoordinateSwap k '' r.data.fullActiveMotion.wordAperture ()
        (resetDoublePyramid (sweepUnitBase (k+2)) b) [i] := by
  obtain ⟨s,rfl⟩ := r.terminalFullEquiv.surjective i
  have hb : 0 < b := by
    have h := r.data.thin_lt_aperture
    rw [r.aperture_width_eq] at h
    linarith [r.data.thin_positive]
  unfold sweptPose sweptCube
  rw [Equiv.symm_apply_apply, show r.data.fullActiveMotion = r.data.motion.activeMotion full from rfl,
    r.data.motion.activeMotion_wordAperture_eq]
  have h := r.terminal_centered_aperture_eq_marked s
  rw [← centered_resetDoublePyramid_eq_rootDoublePyramid hb] at h
  change _ = g26SweptCoordinateSwap k '' r.data.motion.wordAperture full
    (resetDoublePyramid (sweepUnitBase (k+2)) b) [r.label_equiv (.inr s)]
  rw [h, image_image]
  rfl

end G26LiteralChartReferenceData

/-- All identities connecting indexed coding to the fixed-pitch chart family. -/
abbrev G26IndexedSweptCodingAt (k : ℕ) (η b c K M τ : ℝ) (q : ℕ) (C a : ℝ) : Prop :=
    ∀ {Faces : ℕ → Type} {charts : ∀ m, Faces m → TiltedTerminalChart (k+2)}
      {cap : ℕ → Set (Space k)} {p : ℕ → Space k} {A : ℝ}
      (r : ∀ m, G26LiteralChartReferenceData k η (cap m) (p m) (charts m) A b (q+m) K M τ),
    ∃ S : OctadicIndexedSweptCoding (fun m => (r m).data.FullSite)
      (fun m => capPlanarEntranceMeasure (r m).data.isOpen_sweptPhase)
      (g26SweptObservation k c) ((8:ℝ)^q) C a b,
      (∀ m, S.root m = (r m).data.fullActiveLaw) ∧
      (∀ m, S.code m = (r m).data.fullActiveCode ∘ g26SweptCoordinateSwap k) ∧
      (∀ m i, S.age m i = ((r m).terminalFullEquiv.symm i).1.2.1 - (q+m)) ∧
      (∀ m i, S.side m i = (r m).data.fullActiveMotion.ratio () i) ∧
      (∀ m i, S.cube m i = (r m).sweptCube i ∧ S.pose m i = (r m).sweptPose i) ∧
      (∀ m, ∀ᵐ z ∂normalizeOn (capPlanarEntranceMeasure (r m).data.isOpen_sweptPhase)
        (g26SweptObservation k c), z ∈ S.pose m (S.code m z 0) ''
          resetDoublePyramid (S.cube m (S.code m z 0)) b) ∧
      (∀ m n (w : Fin n → (r m).data.FullSite), (S.metric m).cell n w =
        g26SweptCoordinateSwap k '' (r m).data.fullActiveMotion.wordAperture ()
          (resetDoublePyramid (sweepUnitBase (k+2)) b) (List.ofFn w))

set_option maxHeartbeats 3500000 in
/-- Choose the comparison constants before the pitch and chart family.
Each alphabet is the active alphabet of the measured reference at that cutoff. -/
theorem exists_g26IndexedSweptCoding_before_pitch {η b c K M τ : ℝ}
    (hη : 0 ≤ η) (hb : η < b) (hc : η < c)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2)) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ a < 1 ∧
      ∀ q : ℕ, G26IndexedSweptCodingAt k η b c K M τ q C a := by
  obtain ⟨C,a,hC,ha,ha₁,hUniform⟩ :=
    ResetMotion.exists_uniform_centeredAddressPower_and_stationarity (n := k+1) hη hb hK hM hτ hτK
  refine ⟨C,a,hC,ha,ha₁,?_⟩
  intro q Faces charts cap p A r
  let e := g26SweptCoordinateSwap k
  let side (m : ℕ) := (r m).data.fullActiveMotion.ratio ()
  let age (m : ℕ) (i : (r m).data.FullSite) := ((r m).terminalFullEquiv.symm i).1.2.1 - (q+m)
  let code (m : ℕ) := (r m).data.fullActiveCode ∘ e
  have hSide (m i) : side m i = ((8:ℝ)^q)⁻¹ * (8:ℝ)^(-(m:ℝ) - (age m i : ℝ)) := by
    let s := (r m).terminalFullEquiv.symm i
    have hl : q+m ≤ s.1.2.1 := s.2.1.1
    have hIndex : s.1.2.1 = q + m + age m i := (Nat.add_sub_of_le hl).symm
    change (r m).data.fullActiveMotion.ratio () i = _
    rw [(r m).terminalFullEquiv_ratio]
    change ((8:ℝ)⁻¹)^s.1.2.1 = _
    calc
      _ = (8:ℝ)^(-(s.1.2.1:ℝ)) := by rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
      _ = _ := by
        rw [← Real.rpow_natCast (8:ℝ) q, ← Real.rpow_neg (by norm_num : 0 ≤ (8:ℝ)) (q:ℝ),
          ← Real.rpow_add (by norm_num : 0 < (8:ℝ))]
        congr 1
        rw [hIndex]
        push_cast
        ring
  have hUniformAt (m : ℕ) := by
    let d := (r m).data
    have hAp : d.aperture_width = b := (r m).aperture_width_eq
    have hThin (t : Unit) : d.fullActiveMotion.fluid t \ upperHalfSpace (k+2) ⊆ closedThinPyramid 0 1 η :=
      by cases t; exact d.fullActiveMotion_fluid.symm ▸ d.lower_thin full
    have hPhase (t : Unit) : OutwardPhaseModels (k+2) K M τ (d.fullActiveMotion.fluid t) :=
      by cases t; exact d.fullActiveMotion_fluid.symm ▸ (r m).phase full
    exact hUniform d.fullActiveMotion d.base_eq hThin
      (fun t => by cases t; simpa only [hAp] using d.fullActiveMotion_firstGeneration)
      hPhase (Classical.choice inferInstance) (fun _ => d.fullActiveLaw)
      (fun t n => by cases t; simpa only [hAp] using d.full_centered_coverage n)
      (fun t n w => by cases t; simpa only [hAp] using d.fullActiveLaw_cylinder n w)
  have hStatExists (m : ℕ) : ∃ π : ProbabilityMeasure (ℕ → (r m).data.FullSite),
      Ergodic (addressShift 1) (π : Measure (ℕ → (r m).data.FullSite)) ∧
      AddressPowerComparison (π : Measure (ℕ → (r m).data.FullSite)) (r m).data.fullActiveLaw C a := by
    obtain ⟨π,hπ⟩ := (hUniformAt m).2
    exact ⟨π (), (hπ ()).1, (hπ ()).2.1⟩
  choose π hStat hStatPow using hStatExists
  have hEntropy (m : ℕ) := ((r m).data.fullActiveLaw_stationary_integrability (π m)
    (hStat m).toMeasurePreserving hC ha (hStatPow m)).1
  have hRootEq (m : ℕ) : ((r m).data.fullActiveLaw : Measure (ℕ → (r m).data.FullSite)) =
      (normalizeOn (capPlanarEntranceMeasure (r m).data.isOpen_sweptPhase) (g26SweptObservation k c)).map (code m) := by
    rw [(r m).data.sweptPhase_normalized hc ((r m).phase full)]
    let d := (r m).data
    have hCode := d.fullActiveCode_preserving
    have hMap : ((d.fullActiveMotion.centeredRootMeasure ()).map e).map (code m) =
        (d.fullActiveMotion.centeredRootMeasure ()).map d.fullActiveCode := by
      change ((d.fullActiveMotion.centeredRootMeasure ()).map e.toHomeomorph).map
        (d.fullActiveCode ∘ e.toHomeomorph) = _
      rw [Measure.map_map (hCode.measurable.comp e.toHomeomorph.measurable) e.toHomeomorph.measurable]
      congr 1
      funext x
      exact congrArg d.fullActiveCode (capVerticalSwap_involutive (k+1) x)
    rw [hMap, hCode.map_eq]
  have hMetric (m : ℕ) : ∃ Q : AddressMetricCoding
      ((r m).data.fullActiveLaw : Measure (ℕ → (r m).data.FullSite))
      (normalizeOn (capPlanarEntranceMeasure (r m).data.isOpen_sweptPhase) (g26SweptObservation k c)),
      (∀ n w, Q.cell n w = e '' (r m).data.fullActiveMotion.wordAperture ()
        (resetDoublePyramid (sweepUnitBase (k+2)) b) (List.ofFn w)) ∧ Nonempty (AddressBallTrap Q (side m)) := by
    rw [(r m).data.sweptPhase_normalized hc ((r m).phase full)]
    obtain ⟨Q,hQ,⟨B⟩⟩ := (r m).data.fullActiveLaw_metric hK hM hτ hτK ((r m).phase full)
    exact ⟨Q.isometricImage e, fun n w => by
      change e '' Q.cell n w = _
      rw [hQ, (r m).aperture_width_eq], ⟨B.isometricImage e⟩⟩
  choose Q hCell hTrap using hMetric
  have hOpenFirst (m : ℕ) : ∀ᵐ z ∂normalizeOn
      (capPlanarEntranceMeasure (r m).data.isOpen_sweptPhase) (g26SweptObservation k c),
        z ∈ (r m).sweptPose (code m z 0) '' resetDoublePyramid ((r m).sweptCube (code m z 0)) b := by
    rw [(r m).data.sweptPhase_normalized hc ((r m).phase full)]
    change ∀ᵐ z ∂((r m).data.fullActiveMotion.centeredRootMeasure ()).map e.toHomeomorph,
      z ∈ (r m).sweptPose (code m z 0) '' resetDoublePyramid ((r m).sweptCube (code m z 0)) b
    rw [e.toHomeomorph.measurableEmbedding.ae_map_iff]
    filter_upwards [(r m).data.fullActiveCode_first] with z hz
    have hCode : code m (e.toHomeomorph z) = (r m).data.fullActiveCode z :=
      congrArg (r m).data.fullActiveCode (capVerticalSwap_involutive (k+1) z)
    rw [hCode, (r m).sweptSite_aperture]
    exact mem_image_of_mem e (by simpa only [(r m).aperture_width_eq] using hz)
  let S : OctadicIndexedSweptCoding (fun m => (r m).data.FullSite)
    (fun m => capPlanarEntranceMeasure (r m).data.isOpen_sweptPhase)
    (g26SweptObservation k c) ((8:ℝ)^q) C a b :=
    { root := fun m => (r m).data.fullActiveLaw
      stationary := π
      code := code
      measurable_code := fun m => (r m).data.fullActiveCode_preserving.measurable.comp e.toHomeomorph.measurable
      root_eq := hRootEq
      age := age
      side := side
      side_eq := hSide
      shift_invariant := fun m => (hStat m).toMeasurePreserving
      finite_entropy := hEntropy
      root_power := fun m => (hUniformAt m).1 ()
      stationary_power := hStatPow
      metric := Q
      trap := fun m => Classical.choice (hTrap m)
      cube := fun m => (r m).sweptCube
      pose := fun m => (r m).sweptPose
      diameter := fun m i => Real.sqrt (k+2:ℝ)*side m i
      aperture := fun m => (r m).sweptCube_wall_le
      diameter_bound := fun m i _ hx _ hy => (r m).sweptCube_diameter i hx hy
      size_bound := by
        refine ⟨Real.sqrt (k+2:ℝ) + 2*b,?_⟩
        intro m i
        have hle : side m i ≤ resetOctadicSide (q+m) := by
          change (r m).data.motion.ratio full i.val ≤ _
          rw [← (r m).contraction_eq]
          exact ((r m).data.motion.ratio_bounds full i.val).2
        have hEqual : resetOctadicSide (q+m) = ((8:ℝ)^q)⁻¹ * resetOctadicSide m := by
          unfold resetOctadicSide
          rw [pow_add, inv_pow]
        rw [← add_mul, ← hEqual]
        exact mul_le_mul_of_nonneg_left hle
          (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (hη.trans hb.le)))
      coded_support := fun m => (hOpenFirst m).mono (fun _ hz => subset_closure hz) }
  exact ⟨S,fun _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,
    fun _ _ => ⟨rfl,rfl⟩,hOpenFirst,hCell⟩

theorem exists_g26IndexedSweptCoding {η b c K M τ : ℝ} (q : ℕ)
    (hη : 0 ≤ η) (hb : η < b) (hc : η < c)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2)) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ a < 1 ∧ G26IndexedSweptCodingAt k η b c K M τ q C a := by
  obtain ⟨C,a,hC,ha,ha₁,hAll⟩ :=
    exists_g26IndexedSweptCoding_before_pitch (k := k) hη hb hc hK hM hτ hτK
  exact ⟨C,a,hC,ha,ha₁,hAll q⟩

end
end ABG5
