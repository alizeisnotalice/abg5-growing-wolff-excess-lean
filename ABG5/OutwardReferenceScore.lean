module

public import ABG5.FlatAttenuation
public import ABG5.PhysicalMarkedForward
import Harmonic.CoordinateSymmetry

/-!
# Finite-pole scores of outward reference domains

Away from the compact lower support, an outward reference has an open
flat boundary disk. Brownian exit sees the Euclidean dimension there.
The remaining contribution is the dimension of the exit measure on the
aperture carrying the nonflat boundary.
-/

open Harmonic MeasureTheory Metric Filter Set ProbabilityTheory
open scoped ENNReal NNReal Topology

@[expose] public section

namespace ABG5

noncomputable section

private theorem outward_ae_finiteExit_at_last {n : ℕ} {D : Set (Ambient (n + 1))}
    (hK : IsCompact (closure (D \ upperHalfSpace n))) (x : Ambient (n + 1)) :
    ∀ᵐ γ ∂euclideanWiener (n + 1) x, exitTime D γ ≠ ⊤ := by
  let height : Ambient (n + 1) → ℝ := fun y ↦ y.ofLp (Fin.last n)
  have hHeight : Continuous height :=
    PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
  obtain ⟨a, ha⟩ := (hK.image hHeight).bddBelow
  apply euclideanWiener_ae_finiteExit_of_lower_coordinate_bound x (Fin.last n) (a := min 0 a)
  intro y hy
  by_cases h : y ∈ upperHalfSpace n
  · exact (min_le_left _ _).trans (show 0 < y.ofLp (Fin.last n) from h).le
  · exact (min_le_right _ _).trans (ha ⟨y, subset_closure ⟨hy, h⟩, rfl⟩)

private theorem outward_upperHalfSpace_preconnected (n : ℕ) : IsPreconnected (upperHalfSpace n) := by
  let height : Ambient (n + 1) →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
  exact (convex_halfSpace_gt height.isLinear 0).isPreconnected

private theorem isClosed_range_planeEmbed (n : ℕ) : IsClosed (range (@planeEmbed n)) := by
  rw [range_planeEmbed_eq_zero_height]
  exact isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n))
    continuous_const

private theorem exists_plane_point_outside_compact {n : ℕ} (hn : 0 < n)
    {K : Set (Ambient (n + 1))} (hK : IsCompact K) :
    ∃ x : Ambient n, planeEmbed x ∉ K := by
  let i : Fin n := ⟨0, hn⟩
  let c : Ambient (n + 1) → ℝ := fun y ↦ y.ofLp i.castSucc
  have hc : Continuous c := PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) i.castSucc
  obtain ⟨r, hr⟩ := (hK.image hc).bddAbove
  let x : Ambient n := WithLp.toLp 2 (fun _ : Fin n ↦ r + 1)
  refine ⟨x, fun hx ↦ ?_⟩
  have hCoord : c (planeEmbed x) = r + 1 := by
    change Fin.snoc (α := fun _ : Fin (n + 1) ↦ ℝ) (fun _ : Fin n ↦ r + 1) 0 i.castSucc = r + 1
    exact Fin.snoc_castSucc _ _ _
  have hle := hr (mem_image_of_mem c hx)
  rw [hCoord] at hle
  linarith

/-- Outside the closed lower support, a flat disk has the same finite-pole
Brownian exit measure class in the outward domain and the half-space. -/
theorem exists_outward_flat_aperture {n : ℕ} (hn : 0 < n)
    {D : Set (Ambient (n + 1))} (hD : IsOpen D) (hConn : IsPreconnected D)
    (hCore : upperHalfSpace n ⊆ D)
    (hK : IsCompact (closure (D \ upperHalfSpace n))) {p : Ambient (n + 1)} (hp : p ∈ D) :
    ∃ (x : Ambient n) (r : ℝ) (q : Ambient (n + 1)),
      0 < r ∧ q ∈ upperHalfSpace n ∧
      ball (planeEmbed x) r ⊆ (closure (D \ upperHalfSpace n))ᶜ ∧
      let S := ball (planeEmbed x) r ∩ range (@planeEmbed n)
      (harmonicMeasure D p).restrict S ≪ (harmonicMeasure (upperHalfSpace n) q).restrict S ∧
      (harmonicMeasure (upperHalfSpace n) q).restrict S ≪ (harmonicMeasure D p).restrict S := by
  obtain ⟨x, hx⟩ := exists_plane_point_outside_compact hn hK
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl (planeEmbed x) hx
  let W := ball (planeEmbed x) r
  let S := W ∩ range (@planeEmbed n)
  let q : Ambient (n + 1) := WithLp.toLp 2 (fun _ : Fin (n + 1) ↦ 1)
  have hq : q ∈ upperHalfSpace n := by change 0 < (1 : ℝ); norm_num
  have hWindow : D ∩ W = upperHalfSpace n ∩ W := by
    apply subset_antisymm
    · rintro y ⟨hyD, hyW⟩
      refine ⟨?_, hyW⟩
      by_contra hyH
      exact hBall hyW (subset_closure ⟨hyD, hyH⟩)
    · exact inter_subset_inter_left W hCore
  have hS : MeasurableSet S :=
    isOpen_ball.measurableSet.inter (isClosed_range_planeEmbed n).measurableSet
  have hSH : S ⊆ (upperHalfSpace n)ᶜ := by
    rintro y ⟨_, hy⟩
    rw [range_planeEmbed_eq_zero_height] at hy
    intro h
    exact (show 0 < y.ofLp (Fin.last n) from h).ne' hy
  have hSD : S ⊆ Dᶜ := by
    intro y hy hyD
    have hyHW : y ∈ upperHalfSpace n ∩ W := hWindow ▸ ⟨hyD, hy.1⟩
    exact hSH hy hyHW.1
  exact ⟨x, r, q, hr, hq, hBall,
    harmonicMeasure_common_window_mutuallyAbsolutelyContinuous (Nat.zero_lt_succ n)
      hD (isOpen_upperHalfSpace n) isOpen_ball hConn (outward_upperHalfSpace_preconnected n)
      (fun y _ ↦ outward_ae_finiteExit_at_last hK y) (fun y _ ↦ upperHalfSpace_ae_finiteExit y)
      hWindow hS inter_subset_left hSD hSH hp hq⟩

/-- A planar disk outside the compact lower support forces the full
finite-pole exit measure to have dimension at least the flat dimension. -/
theorem flat_dimension_le_outward_exit_dimension {n : ℕ} (hn : 0 < n)
    {D : Set (Ambient (n + 1))} (hD : IsOpen D) (hConn : IsPreconnected D)
    (hCore : upperHalfSpace n ⊆ D)
    (hK : IsCompact (closure (D \ upperHalfSpace n))) {p : Ambient (n + 1)} (hp : p ∈ D) :
    (n : ℝ≥0∞) ≤ upperHausdorffDimension (harmonicMeasure D p) := by
  obtain ⟨x, r, q, hr, hq, _, hDFlat, hFlatD⟩ :=
    exists_outward_flat_aperture hn hD hConn hCore hK hp
  let S := ball (planeEmbed x) r ∩ range (@planeEmbed n)
  have hS : MeasurableSet S :=
    isOpen_ball.measurableSet.inter (isClosed_range_planeEmbed n).measurableSet
  have hTrace : planeEmbed ⁻¹' S = planeEmbed ⁻¹' ball (planeEmbed x) r :=
    Subset.antisymm (preimage_mono inter_subset_left) fun y hy ↦ ⟨hy, ⟨y, rfl⟩⟩
  have hTraceOpen : IsOpen (planeEmbed ⁻¹' S) := by
    rw [hTrace]
    exact isOpen_ball.preimage (continuous_planeEmbed n)
  have hTraceNonempty : (planeEmbed ⁻¹' S).Nonempty := by
    rw [hTrace]
    exact ⟨x, mem_ball_self hr⟩
  have hFlat := pole_flatAperture_upperHausdorffDimension hq hS hTraceOpen hTraceNonempty
  have hEq := upperHausdorffDimension_eq_of_mutuallyAbsolutelyContinuous hDFlat hFlatD
  calc
    (n : ℝ≥0∞) = upperHausdorffDimension ((harmonicMeasure D p).restrict S) :=
      (hEq.trans hFlat).symm
    _ ≤ _ := upperHausdorffDimension_mono Measure.restrict_le_self

private theorem upper_exit_dimension_of_flat_cover {n : ℕ}
    {D A F : Set (Ambient (n + 1))} (hD : IsOpen D) {p : Ambient (n + 1)} (hp : p ∈ D)
    (hA : MeasurableSet A) (hF : MeasurableSet F) (hCover : frontier D ⊆ A ∪ F) :
    upperHausdorffDimension (harmonicMeasure D p) ≤
      max (dimH F) (upperHausdorffDimension ((harmonicMeasure D p).restrict A)) := by
  let μ := harmonicMeasure D p
  have hFull : μ (A ∪ F)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr hCover) (harmonicMeasure_frontier_compl hD hp)
  have hComplement : (μ.restrict Aᶜ) Fᶜ = 0 := by
    rw [Measure.restrict_apply hF.compl, inter_comm, ← compl_union]
    exact hFull
  have hDim := upperHausdorffDimension_le_dimH hF hComplement
  calc
    upperHausdorffDimension μ =
        upperHausdorffDimension (μ.restrict Aᶜ + μ.restrict A) := by
      rw [add_comm (μ.restrict Aᶜ) (μ.restrict A), Measure.restrict_add_restrict_compl hA]
    _ ≤ _ := by
      rw [upperHausdorffDimension_add]
      exact max_le_max_right _ hDim

/-- The dimension of the actual full exit law of an outward domain is the
maximum of the flat dimension and the dimension on its active aperture. -/
theorem outward_exit_dimension_eq_max {n : ℕ} (hn : 0 < n)
    {D A : Set (Ambient (n + 1))} (hD : IsOpen D) (hConn : IsPreconnected D)
    (hCore : upperHalfSpace n ⊆ D)
    (hK : IsCompact (closure (D \ upperHalfSpace n))) {p : Ambient (n + 1)} (hp : p ∈ D)
    (hA : MeasurableSet A) (hCover : frontier D ⊆ A ∪ range (@planeEmbed n)) :
    upperHausdorffDimension (harmonicMeasure D p) =
      max (n : ℝ≥0∞) (upperHausdorffDimension ((harmonicMeasure D p).restrict A)) := by
  have hUpper := upper_exit_dimension_of_flat_cover hD hp hA
    (isClosed_range_planeEmbed n).measurableSet hCover
  rw [dimH_flat_plane] at hUpper
  exact le_antisymm hUpper (max_le (flat_dimension_le_outward_exit_dimension hn hD hConn hCore hK hp)
    (upperHausdorffDimension_mono Measure.restrict_le_self))


def outwardVerticalSwap {n : ℕ} (j : Fin (n + 1)) :
    Ambient (n + 1) ≃ₗᵢ[ℝ] Ambient (n + 1) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (Fin.last n) j).symm

private theorem outwardVerticalSwap_apply {n : ℕ} (j : Fin (n + 1)) (x : Ambient (n + 1)) :
    outwardVerticalSwap j x =
      affineCoordinateMap (Equiv.swap (Fin.last n) j) (fun _ ↦ false) 0 x := by
  rw [affineCoordinateMap, zero_add]
  rfl

theorem outwardVerticalSwap_last {n : ℕ} (j : Fin (n + 1)) (x : Ambient (n + 1)) :
    (outwardVerticalSwap j x).ofLp (Fin.last n) = x.ofLp j := by
  simp [outwardVerticalSwap_apply, affineCoordinateMap, signedPoint]

theorem outward_exit_map {n : ℕ} (j : Fin (n + 1)) (p : Ambient (n + 1))
    {D : Set (Ambient (n + 1))} (hD : IsOpen D) :
    (harmonicMeasure (outwardVerticalSwap j ⁻¹' D) p).map (outwardVerticalSwap j) =
      harmonicMeasure D (outwardVerticalSwap j p) := by
  ext S hS
  rw [Measure.map_apply (outwardVerticalSwap j).continuous.measurable hS]
  rw [show ⇑(outwardVerticalSwap j) =
    affineCoordinateMap (Equiv.swap (Fin.last n) j) (fun _ ↦ false) 0 from
      funext (outwardVerticalSwap_apply j)]
  exact harmonicMeasure_affineCoordinate_apply (Equiv.swap (Fin.last n) j) (fun _ ↦ false) 0 p hD hS

private theorem upperHausdorffDimension_map_isometry_le {d : ℕ}
    (e : Ambient d ≃ₗᵢ[ℝ] Ambient d) (μ : Measure (Ambient d)) :
    upperHausdorffDimension (μ.map e) ≤ upperHausdorffDimension μ := by
  refine le_upperHausdorffDimension fun S hS hFull ↦ ?_
  have hIm : MeasurableSet (e '' S) := e.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hS
  rw [← e.isometry.dimH_image S]
  apply upperHausdorffDimension_le_dimH hIm
  rwa [Measure.map_apply e.continuous.measurable hIm.compl, preimage_compl, e.injective.preimage_image]

theorem upperHausdorffDimension_map_isometry_eq {d : ℕ}
    (e : Ambient d ≃ₗᵢ[ℝ] Ambient d) (μ : Measure (Ambient d)) :
    upperHausdorffDimension (μ.map e) = upperHausdorffDimension μ := by
  refine le_antisymm (upperHausdorffDimension_map_isometry_le e μ) ?_
  have h := upperHausdorffDimension_map_isometry_le e.symm (μ.map e)
  rwa [Measure.map_map e.symm.continuous.measurable e.continuous.measurable,
    show (⇑e.symm ∘ ⇑e) = id from funext e.symm_apply_apply, Measure.map_id] at h

/-- The outward full-dimension formula is independent of which coordinate
is vertical. The change of coordinates transports the actual stopped law. -/
theorem outward_exit_dimension_eq_max_coordinate {n : ℕ} (hn : 0 < n) (j : Fin (n + 1))
    {D A : Set (Ambient (n + 1))} (hD : IsOpen D) (hConn : IsPreconnected D)
    (hCore : {x : Ambient (n + 1) | 0 < x.ofLp j} ⊆ D)
    (hK : IsCompact (closure (D \ {x : Ambient (n + 1) | 0 < x.ofLp j})))
    {p : Ambient (n + 1)} (hp : p ∈ D) (hA : MeasurableSet A)
    (hCover : frontier D ⊆ A ∪ {x : Ambient (n + 1) | x.ofLp j = 0}) :
    upperHausdorffDimension (harmonicMeasure D p) =
      max (n : ℝ≥0∞) (upperHausdorffDimension ((harmonicMeasure D p).restrict A)) := by
  let e := outwardVerticalSwap j
  let H := {x : Ambient (n + 1) | 0 < x.ofLp j}
  let P := {x : Ambient (n + 1) | x.ofLp j = 0}
  have hH : e ⁻¹' upperHalfSpace n = H := by
    ext x
    change (0 < (outwardVerticalSwap j x).ofLp (Fin.last n)) ↔ 0 < x.ofLp j
    rw [outwardVerticalSwap_last]
  have hP : e ⁻¹' range (@planeEmbed n) = P := by
    rw [range_planeEmbed_eq_zero_height]
    ext x
    change ((outwardVerticalSwap j x).ofLp (Fin.last n) = 0) ↔ x.ofLp j = 0
    rw [outwardVerticalSwap_last]
  have hImageH : e '' H = upperHalfSpace n := by
    rw [← hH]
    exact image_preimage_eq _ e.surjective
  have hImageP : e '' P = range (@planeEmbed n) := by
    rw [← hP]
    exact image_preimage_eq _ e.surjective
  have hOpen : IsOpen (e '' D) := e.toHomeomorph.isOpenMap D hD
  have hCover' : frontier (e '' D) ⊆ e '' A ∪ range (@planeEmbed n) := by
    have hf : e '' frontier D = frontier (e '' D) := e.toHomeomorph.image_frontier D
    rw [← hf, ← hImageP, ← image_union]
    exact image_mono hCover
  have hK' : IsCompact (closure ((e '' D) \ upperHalfSpace n)) := by
    have hC : e '' closure (D \ H) = closure (e '' (D \ H)) :=
      e.toHomeomorph.image_closure (D \ H)
    rw [← hImageH, ← image_sdiff e.injective, ← hC]
    exact hK.image e.continuous
  have hA' : MeasurableSet (e '' A) :=
    e.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hA
  have hFullMap : (harmonicMeasure D p).map e = harmonicMeasure (e '' D) (e p) := by
    have hMap := outward_exit_map j p hOpen
    rwa [e.injective.preimage_image] at hMap
  have hRestrictMap : ((harmonicMeasure D p).restrict A).map e =
      (harmonicMeasure (e '' D) (e p)).restrict (e '' A) := by
    rw [← hFullMap, Measure.restrict_map e.continuous.measurable hA', e.injective.preimage_image]
  calc
    upperHausdorffDimension (harmonicMeasure D p) =
        upperHausdorffDimension (harmonicMeasure (e '' D) (e p)) :=
      (upperHausdorffDimension_map_isometry_eq e _).symm.trans (congrArg _ hFullMap)
    _ = max (n : ℝ≥0∞)
        (upperHausdorffDimension ((harmonicMeasure (e '' D) (e p)).restrict (e '' A))) :=
      outward_exit_dimension_eq_max hn hOpen (hConn.image e e.continuous.continuousOn)
        (by rw [← hImageH]; exact image_mono hCore) hK' (mem_image_of_mem e hp) hA' hCover'
    _ = _ := by rw [← hRestrictMap, upperHausdorffDimension_map_isometry_eq]


/-- In a globally flat domain the full finite-pole score is zero, for
each choice of the vertical coordinate. -/
theorem wolff_coordinate_halfSpace_zero {k : ℕ} (j : Fin (k + 3)) {p : Space k}
    (hp : 0 < p.ofLp j) :
    wolff {x : Space k | 0 < x.ofLp j} p = 0 := by
  let H := {x : Space k | 0 < x.ofLp j}
  let height : Space k →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin (k + 3) ↦ ℝ) j
  have hHeight : Continuous fun x : Space k ↦ x.ofLp j :=
    PiLp.continuous_apply 2 (fun _ : Fin (k + 3) ↦ ℝ) j
  have hOpen : IsOpen H := isOpen_Ioi.preimage hHeight
  have hK : IsCompact (closure (H \ H)) := by simp
  have hCover : frontier H ⊆ (∅ : Set (Space k)) ∪ {x : Space k | x.ofLp j = 0} := by
    rw [empty_union]
    intro x hx
    have hClosure : closure H ⊆ {y : Space k | 0 ≤ y.ofLp j} :=
      closure_minimal (fun y (hy : 0 < y.ofLp j) ↦ hy.le)
        (isClosed_Ici.preimage hHeight)
    have h₁ := hClosure (frontier_subset_closure hx)
    have h₂ : ¬ 0 < x.ofLp j := by
      rw [frontier, hOpen.interior_eq] at hx
      exact hx.2
    exact le_antisymm (le_of_not_gt h₂) h₁
  have hDim := outward_exit_dimension_eq_max_coordinate (n := k + 2) (by omega) j hOpen
    (convex_halfSpace_gt height.isLinear 0).isPreconnected Subset.rfl hK hp MeasurableSet.empty hCover
  rw [Measure.restrict_empty, upperHausdorffDimension_zero, max_eq_left zero_le] at hDim
  rw [wolff_eq_dimension_sub, hDim, ENNReal.toReal_natCast, sub_self]

/-- The uncapped definition of `wolff` on the full actual exit measure
agrees with the nonnegative cap of the aperture's exit excess. -/
theorem outward_wolff_eq_capped_aperture_dimension {k : ℕ} (j : Fin (k + 3))
    {D A : Set (Space k)} (hD : IsOpen D) (hConn : IsPreconnected D)
    (hCore : {x : Space k | 0 < x.ofLp j} ⊆ D)
    (hK : IsCompact (closure (D \ {x : Space k | 0 < x.ofLp j})))
    {p : Space k} (hp : p ∈ D) (hA : MeasurableSet A)
    (hCover : frontier D ⊆ A ∪ {x : Space k | x.ofLp j = 0}) :
    wolff D p = max 0 ((upperHausdorffDimension ((harmonicMeasure D p).restrict A)).toReal -
      (k + 2 : ℕ)) := by
  have hDim := outward_exit_dimension_eq_max_coordinate (n := k + 2) (by omega)
    j hD hConn hCore hK hp hA hCover
  have hFinite : upperHausdorffDimension ((harmonicMeasure D p).restrict A) ≠ ⊤ :=
    ne_top_of_le_ne_top (exit_dimension_finite D p)
      (upperHausdorffDimension_mono Measure.restrict_le_self)
  rw [wolff_eq_dimension_sub, hDim, ENNReal.toReal_max (ENNReal.natCast_ne_top _) hFinite,
    ENNReal.toReal_natCast, ← max_sub_sub_right, sub_self]

/-- An actual exact local rate on the normalized Brownian aperture
identifies the literal finite-pole Wolff score of the outward domain. -/
theorem outward_wolff_eq_capped_aperture_rate {k : ℕ} (j : Fin (k + 3))
    {D A : Set (Space k)} (hD : IsOpen D) (hConn : IsPreconnected D)
    (hCore : {x : Space k | 0 < x.ofLp j} ⊆ D)
    (hK : IsCompact (closure (D \ {x : Space k | 0 < x.ofLp j})))
    {p : Space k} (hp : p ∈ D) (hA : MeasurableSet A)
    (hCover : frontier D ⊆ A ∪ {x : Space k | x.ofLp j = 0})
    (hMass : harmonicMeasure D p A ≠ 0) {d : ℝ} (hd : 0 ≤ d)
    (hRate : ∀ᵐ y ∂harmonicApertureMeasure D p A,
      Tendsto (localDimensionQuotient (harmonicApertureMeasure D p A) y)
        (𝓝[>] 0) (𝓝 d)) :
    wolff D p = max 0 (d - (k + 2 : ℕ)) := by
  let μ := harmonicApertureMeasure D p A
  let _ : IsFiniteMeasure (harmonicMeasure D p) := harmonicMeasure_finite D p
  let _ : IsProbabilityMeasure μ :=
    normalizeOn_isProbabilityMeasure _ _ (pos_iff_ne_zero.mpr hMass) (measure_lt_top _ _)
  let r : ℝ≥0 := ⟨d, hd⟩
  have hDim : upperHausdorffDimension μ = (r : ℝ≥0∞) :=
    upperHausdorffDimension_eq_of_ae_tendsto_localDimensionQuotient
      (Measure.measure_univ_ne_zero.mp (by simp)) hRate
  have hRestrict : upperHausdorffDimension ((harmonicMeasure D p).restrict A) = (r : ℝ≥0∞) := by
    change upperHausdorffDimension (harmonicApertureMeasure D p A) = _ at hDim
    rw [harmonicApertureMeasure, upperHausdorffDimension_smul
      (by simp [measure_ne_top (harmonicMeasure D p) A])] at hDim
    exact hDim
  rw [outward_wolff_eq_capped_aperture_dimension j hD hConn hCore hK hp hA hCover,
    hRestrict, ENNReal.coe_toReal]
  rfl


/-- A positive-side physical address coding identifies the full score
with the capped entropy to logarithmic contraction quotient of its
stationary law. -/
theorem outward_wolff_eq_stationary_aperture_score {I : Type*}
    [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
    {k : ℕ} (j : Fin (k + 3))
    {D A : Set (Space k)} (hD : IsOpen D) (hConn : IsPreconnected D)
    (hCore : {x : Space k | 0 < x.ofLp j} ⊆ D)
    (hK : IsCompact (closure (D \ {x : Space k | 0 < x.ofLp j})))
    {p : Space k} (hp : p ∈ D) (hA : MeasurableSet A)
    (hCover : frontier D ⊆ A ∪ {x : Space k | x.ofLp j = 0})
    (hMass : harmonicMeasure D p A ≠ 0)
    (root π : Measure (ℕ → I)) [IsProbabilityMeasure root] [IsProbabilityMeasure π]
    (K : AddressMetricCoding root (harmonicApertureMeasure D p A))
    (hStat : MeasurePreserving (addressShift 1) π π)
    {C a q : ℝ} {side : I → ℝ} (hC : 0 < C) (ha : 0 < a) (hq : q < 1)
    (hSide : ∀ i, 0 < side i ∧ side i ≤ q)
    (hRoot : AddressPowerComparison root root C a) (hπ : AddressPowerComparison π root C a)
    (moments : AddressMarginalMoments root C a side) (B : AddressBallTrap K side) :
    wolff D p = max 0 ((∫ x, addressInfiniteConditionalInformation π x ∂π) /
      (∫ x, addressLogContraction side x ∂π) - (k + 2 : ℕ)) := by
  obtain ⟨ν, hν, hErgodic, hνpow, _, _, hh, hχ, hRate⟩ :=
    ae_harmonicAperture_localDimension D p A hMass root K hC ha hq hSide hRoot moments B
  let := hν
  have hEq : ν = π :=
    stationary_addressLaw_unique root ν π hErgodic.toMeasurePreserving hStat hC ha hνpow hπ
  rw [hEq] at hh hχ hRate
  exact outward_wolff_eq_capped_aperture_rate j hD hConn hCore hK hp hA hCover hMass
    (div_nonneg hh hχ.le) hRate


/-- Construct the actual outward reference consumed by physical forward
selection. The continuous capped rate may be supplied by the stationary
score continuity theorem on the parameter interval. The zero endpoint is
the actual full exit law of the coordinate half-space. -/
def OutwardReference.of_continuous_aperture_rate {k : ℕ} (j : Fin (k + 3))
    (D : ℝ → Set (Space k)) (p : ℝ → Space k)
    (hGeom : ∀ t ∈ Icc (0 : ℝ) 1,
      IsOpen (D t) ∧ IsPreconnected (D t) ∧ gluingHalfSpace j ⊆ D t ∧
      IsCompact (closure (D t \ gluingHalfSpace j)) ∧ p t ∈ gluingHalfSpace j)
    (hZero : D 0 = gluingHalfSpace j)
    (A : Icc (0 : ℝ) 1 → Set (Space k)) (d : Icc (0 : ℝ) 1 → ℝ)
    (hA : ∀ t, MeasurableSet (A t))
    (hCover : ∀ t : Icc (0 : ℝ) 1, frontier (D t) ⊆ A t ∪ {x : Space k | x.ofLp j = 0})
    (hMass : ∀ t : Icc (0 : ℝ) 1, harmonicMeasure (D t) (p t) (A t) ≠ 0)
    (hd : ∀ t, 0 ≤ d t)
    (hRate : ∀ t : Icc (0 : ℝ) 1, ∀ᵐ y ∂harmonicApertureMeasure (D t) (p t) (A t),
      Tendsto (localDimensionQuotient (harmonicApertureMeasure (D t) (p t) (A t)) y)
        (𝓝[>] 0) (𝓝 (d t)))
    (hCapped : Continuous (fun t ↦ max 0 (d t - (k + 2 : ℕ)))) :
    OutwardReference k j where
  domain := D
  pole := p
  geometry := hGeom
  continuous_score := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine hCapped.congr fun t ↦ ?_
    obtain ⟨hOpen, hConn, hCore, hK, hp⟩ := hGeom t t.2
    exact (outward_wolff_eq_capped_aperture_rate j hOpen hConn hCore hK (hCore hp)
      (hA t) (hCover t) (hMass t) (hd t) (hRate t)).symm
  score_zero := by
    rw [hZero]
    exact wolff_coordinate_halfSpace_zero j (hGeom 0 (by simp)).2.2.2.2

end

end ABG5
