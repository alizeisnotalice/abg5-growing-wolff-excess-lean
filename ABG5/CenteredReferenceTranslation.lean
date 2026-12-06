module

public import Harmonic.PlanarTranslation
public import ABG5.PlacedActiveRoot
public import ABG5.AttenuationDomains
public import ABG5.AttenuationResetReference
public import ABG5.FrozenSweepPhaseModels

@[expose] public section

namespace ABG5

open Filter Harmonic MeasureTheory Set
open scoped Topology

noncomputable section

/-- The normalized aperture of the centered motion and its translated
physical aperture have exactly the same mass assignment. -/
theorem normalizeOn_planarEntranceMeasure_horizontalTranslate {n : ℕ} (a : Ambient n)
    {D F : Set (Ambient (n+1))} (hD : IsOpen D) (hF : MeasurableSet F) :
    (normalizeOn (planarEntranceMeasure hD) F).map (horizontalTranslate a) =
      normalizeOn (planarEntranceMeasure ((horizontalTranslate a).isOpenMap D hD))
        (horizontalTranslate a '' F) := by
  let T := horizontalTranslate a
  have hImg : MeasurableSet (T '' F) := T.measurableEmbedding.measurableSet_image.mpr hF
  rw [← planarEntranceMeasure_map_horizontalTranslate a hD, normalizeOn, normalizeOn,
    Measure.map_smul _ T.measurable.aemeasurable, Measure.restrict_map T.measurable hImg,
    Measure.map_apply T.measurable hImg, T.injective.preimage_image]

/-- Shifting the centered root to the physical frame preserves its actual
finite-pole Wolff score. -/
theorem wolff_horizontalTranslate {k : ℕ} (a : Ambient (k+2)) {D : Set (Space k)}
    (hD : IsOpen D) (p : Space k) :
    wolff (horizontalTranslate a '' D) (horizontalTranslate a p) = wolff D p := by
  apply wolff_eq_of_exit_dimensions
  rw [horizontalTranslate_eq_similarity]
  exact upperHausdorffDimension_harmonicMeasure_similarity _ _ _ hD p

/-- A fixed horizontal translation preserves the geometric premises of a
sequence of moving planar experiments. -/
def PlanarMotionAlong.horizontalTranslate {n : ℕ}
    {domains : ℕ → Set (Ambient (n+1))} {D : Set (Ambient (n+1))}
    (m : PlanarMotionAlong domains D) (a : Ambient n) :
    PlanarMotionAlong (fun j => Harmonic.horizontalTranslate a '' domains j)
      (Harmonic.horizontalTranslate a '' D) where
  open_stages := fun j => (Harmonic.horizontalTranslate a).isOpenMap _ (m.open_stages j)
  open_limit := (Harmonic.horizontalTranslate a).isOpenMap _ m.open_limit
  sides := m.sides.image_homeomorph _
  corkscrews := m.corkscrews.horizontalTranslate a
  floor := m.floor
  lower_stages := by
    intro j _ hz
    rcases hz with ⟨z,hz,rfl⟩
    simpa only [horizontalTranslate_height] using m.lower_stages j z hz
  lower_limit := by
    intro _ hz
    rcases hz with ⟨z,hz,rfl⟩
    simpa only [horizontalTranslate_height] using m.lower_limit z hz
  footprint := Homeomorph.addLeft a '' m.footprint
  compact_footprint := m.compact_footprint.image (Homeomorph.addLeft a).continuous
  exterior_stages := fun j _ hx => planeEmbed_notMem_horizontalTranslate a (m.exterior_stages j) hx
  exterior_limit := fun _ hx => planeEmbed_notMem_horizontalTranslate a m.exterior_limit hx

/-- The translated patch has the same flux-null limiting wall. -/
theorem PlanarPatchMotion.horizontalTranslate {n : ℕ}
    {domains : ℕ → Set (Ambient (n+1))} {D : Set (Ambient (n+1))}
    {m : PlanarMotionAlong domains D} {patches : ℕ → Set (Ambient (n+1))}
    {P : Set (Ambient (n+1))} (h : PlanarPatchMotion m patches P) (a : Ambient n) :
    PlanarPatchMotion (m.horizontalTranslate a)
      (fun j => Harmonic.horizontalTranslate a '' patches j) (Harmonic.horizontalTranslate a '' P) where
  measurable_stages := fun j =>
    (Harmonic.horizontalTranslate a).measurableEmbedding.measurableSet_image.mpr (h.measurable_stages j)
  measurable_limit :=
    (Harmonic.horizontalTranslate a).measurableEmbedding.measurableSet_image.mpr h.measurable_limit
  sides := h.sides.image_homeomorph _
  exterior_stages := fun j _ hx => planeEmbed_notMem_horizontalTranslate a (h.exterior_stages j) hx
  exterior_limit := fun _ hx => planeEmbed_notMem_horizontalTranslate a h.exterior_limit hx
  null_wall := by
    let T := Harmonic.horizontalTranslate a
    change planarEntranceMeasure (T.isOpenMap D m.open_limit) (frontier (T '' P)) = 0
    rw [← T.image_frontier, ← planarEntranceMeasure_map_horizontalTranslate a m.open_limit,
      map_horizontalTranslate_apply_image a _ isClosed_frontier.measurableSet]
    exact h.null_wall

/-- Recenter the literal physical root, apertures and motion together.
The unnormalized flux, normalized cylinder law and small-side bounds are
all preserved for the original set of labels. -/
def PhysicalRootMotion.horizontalTranslate {n : ℕ} {X I : Type*}
    [TopologicalSpace X] [MeasurableSpace I]
    {root : X → ProbabilityMeasure (ℕ → I)} (physical : PhysicalRootMotion n root) (a : Ambient n) :
    PhysicalRootMotion n root where
  domain := fun x => Harmonic.horizontalTranslate a '' physical.domain x
  rootPatch := fun x => Harmonic.horizontalTranslate a '' physical.rootPatch x
  cylinder := fun x k w => Harmonic.horizontalTranslate a '' physical.cylinder x k w
  open_domain := fun x => (Harmonic.horizontalTranslate a).isOpenMap _ (physical.open_domain x)
  measurable_cylinder := fun x k w =>
    (Harmonic.horizontalTranslate a).measurableEmbedding.measurableSet_image.mpr
      (physical.measurable_cylinder x k w)
  cylinder_inside_root := fun x k w => image_mono (physical.cylinder_inside_root x k w)
  positive_root := by
    intro x
    have hMeas := (physical.root_motion (tendsto_const_nhds (x := x))).measurable_limit
    rw [← planarEntranceMeasure_map_horizontalTranslate a (physical.open_domain x),
      map_horizontalTranslate_real_image a _ hMeas]
    exact physical.positive_root x
  cylinder_law := by
    intro x k w
    have hMeas := (physical.root_motion (tendsto_const_nhds (x := x))).measurable_limit
    rw [← normalizeOn_planarEntranceMeasure_horizontalTranslate a (physical.open_domain x) hMeas,
      map_horizontalTranslate_real_image a _ (physical.measurable_cylinder x k w)]
    exact physical.cylinder_law x k w
  motion := fun ht => (physical.motion ht).horizontalTranslate a
  root_motion := fun ht => (physical.root_motion ht).horizontalTranslate a
  cylinder_motion := by
    intro parameters x ht k w
    rcases physical.cylinder_motion ht k w with hMove | ⟨hEmpty, width, C, β, hβ, hWidth, hTail⟩
    · exact Or.inl (hMove.horizontalTranslate a)
    · refine Or.inr ⟨by rw [hEmpty,image_empty], width,C,β,hβ,hWidth,?_⟩
      intro j
      change (planarEntranceMeasure
        ((Harmonic.horizontalTranslate a).isOpenMap _ (physical.open_domain (parameters j)))).real
          (Harmonic.horizontalTranslate a '' physical.cylinder (parameters j) k w) ≤ _
      rw [← planarEntranceMeasure_map_horizontalTranslate a (physical.open_domain (parameters j)),
        map_horizontalTranslate_real_image a _ (physical.measurable_cylinder (parameters j) k w)]
      exact hTail j

/-- Use the translated world domain as an actual forward reference.
The amplitude parameter, flat endpoint, and finite-pole score all retain
their meaning in the translated coordinates. -/
def OutwardReference.of_translated_physical_attenuation {k : ℕ} (a : Ambient (k+2))
    (D : Icc (0 : ℝ) 1 → Set (Space k))
    (hOpen : ∀ t, IsOpen (D t)) (hConn : ∀ t, IsPreconnected (D t))
    (hUpper : ∀ t, upperHalfSpace (k+2) ⊆ D t)
    (hCompact : ∀ t, IsCompact (closure (D t \ upperHalfSpace (k+2))))
    (hZero : D ⟨0, by simp⟩ = upperHalfSpace (k+2))
    (p : Space k) (hp : p ∈ upperHalfSpace (k+2))
    (hScore : Continuous fun t => wolff (D t) p) : OutwardReference k (Fin.last (k+2)) := by
  let T := Harmonic.horizontalTranslate a
  have hUpperT (t : Icc (0 : ℝ) 1) : upperHalfSpace (k+2) ⊆ T '' D t := by
    have h := image_mono (f := T) (hUpper t)
    rwa [horizontalTranslate_image_upperHalfSpace] at h
  have hCompactT (t : Icc (0 : ℝ) 1) :
      IsCompact (closure ((T '' D t) \ upperHalfSpace (k+2))) := by
    have hPlane : T '' upperHalfSpace (k+2) = upperHalfSpace (k+2) :=
      horizontalTranslate_image_upperHalfSpace a
    rw [← hPlane, ← image_sdiff T.injective, ← T.image_closure]
    exact (hCompact t).image T.continuous
  have hpT : T p ∈ upperHalfSpace (k+2) := by
    change 0 < (T p).ofLp (Fin.last (k+2))
    rw [horizontalTranslate_height]
    exact hp
  exact of_physical_attenuation (fun t => T '' D t) (fun t => T.isOpenMap _ (hOpen t))
    (fun t => (hConn t).image T T.continuous.continuousOn) hUpperT hCompactT
    (by rw [hZero, horizontalTranslate_image_upperHalfSpace]) (T p) hpT
    (hScore.congr fun t => (wolff_horizontalTranslate a (hOpen t) p).symm)

set_option maxHeartbeats 900000 in
/-- The moved geometry has the same bilateral model constants and vertical
floor as the centered one. -/
theorem OutwardPhaseModels.horizontalTranslate {n : ℕ} {D : Set (Ambient (n+1))}
    {K M ε : ℝ} (h : OutwardPhaseModels n K M ε D) (a : Ambient n) :
    OutwardPhaseModels n K M ε (Harmonic.horizontalTranslate a '' D) := by
  let T := Harmonic.horizontalTranslate a
  let e : Ambient (n+1) ≃ᵢ Ambient (n+1) := ⟨T.toEquiv, isometry_horizontalTranslate a⟩
  have hImage (S : Set (Ambient (n+1))) : e.symm ⁻¹' S = T '' S := by
    ext x
    constructor
    · intro hx
      exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
    · rintro ⟨y,hy,rfl⟩
      change e.symm (e y) ∈ S
      rwa [e.symm_apply_apply]
  refine ⟨h.connected.image T T.continuous.continuousOn, ?_, ?_, ?_⟩
  · have hUp := image_mono (f := T) h.upper
    rwa [horizontalTranslate_image_upperHalfSpace] at hUp
  · obtain ⟨f,hf⟩ := h.lower
    refine ⟨f,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    change f ≤ (T z).ofLp (Fin.last n)
    rw [horizontalTranslate_height]
    exact hf z hz
  · intro x hx r hr
    rw [← T.image_frontier] at hx
    obtain ⟨z,hz,rfl⟩ := hx
    obtain ⟨V,hV,hB⟩ := h.localModels z hz r hr
    have hModel := hV.isometry_preimage e.symm
    have hBall : e.symm (T z) = z := e.symm_apply_apply z
    have hSource : BilateralPhaseComparison D V (Metric.ball (e.symm (T z)) (M*r)) (ε*r) := by
      rwa [hBall]
    have hCompare : BilateralPhaseComparison (e.symm ⁻¹' D) (e.symm ⁻¹' V)
        (Metric.ball (T z) (M*r)) (ε*r) :=
      BilateralPhaseComparison.isometry_preimage e.symm hSource
    rw [hImage V] at hModel
    rw [hImage D,hImage V] at hCompare
    exact ⟨_,hModel,hCompare⟩

/-- The same rooted address law codes the translated aperture. -/
def AddressMetricCoding.horizontalTranslate {n : ℕ} {I : Type*} [MeasurableSpace I]
    {root : Measure (ℕ → I)} {μ : Measure (Ambient (n+1))}
    (K : AddressMetricCoding root μ) (a : Ambient n) :
    AddressMetricCoding root (μ.map (Harmonic.horizontalTranslate a)) where
  point := Harmonic.horizontalTranslate a ∘ K.point
  measurable_point := (Harmonic.horizontalTranslate a).measurable.comp K.measurable_point
  map_point := by
    rw [← Measure.map_map (Harmonic.horizontalTranslate a).measurable K.measurable_point, K.map_point]
  cell := fun m w => Harmonic.horizontalTranslate a '' K.cell m w
  cell_mass := by
    intro m w
    let T := Harmonic.horizontalTranslate a
    rw [T.measurableEmbedding.map_apply, T.injective.preimage_image, K.cell_mass]

/-- Translation preserves the physical widths and summable logarithmic
gap errors of the coded aperture. -/
def AddressBallTrap.horizontalTranslate {n : ℕ} {I : Type*} [MeasurableSpace I]
    {root : Measure (ℕ → I)} {μ : Measure (Ambient (n+1))}
    {K : AddressMetricCoding root μ} {side : I → ℝ} (h : AddressBallTrap K side) (a : Ambient n) :
    AddressBallTrap (K.horizontalTranslate a) side where
  width := h.width
  width_nonneg := h.width_nonneg
  width_tail := h.width_tail
  inner := by
    let T := Harmonic.horizontalTranslate a
    have hIso : Isometry T := isometry_horizontalTranslate a
    filter_upwards [h.inner] with x hx
    filter_upwards [hx] with m hm
    let r := Real.exp (-(addressLogScale side m x+h.width m x))
    change ∀ᵐ z ∂μ.map T, z ∈ Metric.ball (T (K.point x)) r →
      z ∈ T '' K.cell m (addressPrefix m x)
    rw [T.measurableEmbedding.ae_map_iff]
    filter_upwards [hm] with y hy hNear
    refine ⟨y, hy ?_, rfl⟩
    rw [Metric.mem_ball, hIso.dist_eq] at hNear
    exact hNear
  outer := by
    let T := Harmonic.horizontalTranslate a
    have hIso : Isometry T := isometry_horizontalTranslate a
    filter_upwards [h.outer] with x hx
    filter_upwards [hx] with m hm
    let r := Real.exp (-(addressLogScale side m x-h.width m x))
    change ∀ᵐ z ∂μ.map T, z ∈ T '' K.cell m (addressPrefix m x) →
      z ∈ Metric.ball (T (K.point x)) r
    rw [T.measurableEmbedding.ae_map_iff]
    filter_upwards [hm] with y hy hCell
    obtain ⟨z,hz,hEq⟩ := hCell
    have hNear : y ∈ Metric.ball (K.point x) r := hy (T.injective hEq ▸ hz)
    rwa [Metric.mem_ball,hIso.dist_eq]

end
end ABG5
