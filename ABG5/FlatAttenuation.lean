module

public import ABG5.ResetMotionGeometry
public import ABG5.ScoreContinuity
public import ABG5.SectorScore
public import Harmonic.MeasureClassDimension
import all ABG5.Brownian
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The flat endpoint of physical attenuation

At zero amplitude the reset fluid is the upper half-space. Its planar
entrance measure is the horizontal Lebesgue measure embedded in the
boundary plane. Positive-height exit laws have the same local exponent
on all open apertures with a nonempty trace on that plane.
-/

open Harmonic MeasureTheory Metric Filter ProbabilityTheory Set
open scoped ENNReal NNReal Topology

@[expose] public section

namespace ABG5

noncomputable section

section FlatPlane

variable {n : ℕ}

/-- The horizontal plane embedding preserves the Euclidean distance. -/
theorem isometry_flat_plane (n : ℕ) : Isometry (@planeEmbed n) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  simp [planeEmbed, Fin.sum_univ_castSucc]

private theorem planeEmbed_height_zero (x : Ambient n) :
    (planeEmbed x).ofLp (Fin.last n) = 0 := by
  rw [← horizontalLayer_zero, horizontalLayer_height]

theorem range_planeEmbed_eq_zero_height (n : ℕ) :
    range (@planeEmbed n) = {y : Ambient (n + 1) | y.ofLp (Fin.last n) = 0} := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact planeEmbed_height_zero x
  · intro hy
    exact ⟨Harmonic.dropLast y, planeEmbed_dropLast_of_last_zero hy⟩

/-- The Hausdorff dimension of the horizontal plane is the number of its
horizontal coordinates. -/
theorem dimH_flat_plane (n : ℕ) : dimH (range (@planeEmbed n)) = n := by
  rw [← image_univ, (isometry_flat_plane n).dimH_image,
    Real.dimH_univ_eq_finrank, finrank_euclideanSpace, Fintype.card_fin]

private theorem planeEmbed_notMem_upperHalfSpace (x : Ambient n) :
    planeEmbed x ∉ upperHalfSpace n := by
  change ¬ 0 < (planeEmbed x).ofLp (Fin.last n)
  rw [planeEmbed_height_zero]
  exact lt_irrefl 0

/-- Every path in the planar entrance experiment exits the flat model
at time zero, so the actual flux is precisely embedded Lebesgue measure. -/
theorem planarEntranceMeasure_upperHalfSpace (n : ℕ) :
    planarEntranceMeasure (isOpen_upperHalfSpace n) = (volume : Measure (Ambient n)).map planeEmbed := by
  ext S hS
  rw [planarEntranceMeasure_apply (isOpen_upperHalfSpace n) hS,
    Measure.map_apply (continuous_planeEmbed n).measurable hS,
    ← lintegral_indicator_one ((continuous_planeEmbed n).measurable hS)]
  exact lintegral_congr fun x ↦ by
    rw [harmonicMeasure_of_notMem (isOpen_upperHalfSpace n) (planeEmbed_notMem_upperHalfSpace x),
      Measure.dirac_apply' _ hS]
    rfl

/-- Flat planar entrance restricted to an aperture is the image of the
horizontal volume on its trace. -/
theorem flatAperture_map {A : Set (Ambient (n + 1))} (hA : MeasurableSet A) :
    (planarEntranceMeasure (isOpen_upperHalfSpace n)).restrict A =
      ((volume : Measure (Ambient n)).restrict (planeEmbed ⁻¹' A)).map planeEmbed := by
  rw [planarEntranceMeasure_upperHalfSpace, Measure.restrict_map (continuous_planeEmbed n).measurable hA]

/-- A positive-height stopped law and the planar entrance flux on the
same Borel aperture are mutually absolutely continuous. -/
theorem flatAperture_mutuallyAbsolutelyContinuous {p : Ambient (n + 1)} (hp : p ∈ upperHalfSpace n)
    (A : Set (Ambient (n + 1))) :
    (harmonicMeasure (upperHalfSpace n) p).restrict A ≪
        (planarEntranceMeasure (isOpen_upperHalfSpace n)).restrict A ∧
      (planarEntranceMeasure (isOpen_upperHalfSpace n)).restrict A ≪
        (harmonicMeasure (upperHalfSpace n) p).restrict A := by
  obtain ⟨h₁, h₂⟩ := harmonicMeasure_planarEntranceMeasure_absolutelyContinuous
    (isOpen_upperHalfSpace n) (Subset.rfl) (a := 0)
      (fun y hy ↦ (show 0 < y.ofLp (Fin.last n) from hy).le) hp
  exact ⟨h₁.restrict A, h₂.restrict A⟩

/-- The pole law of an open flat aperture has positive mass as soon as
its horizontal trace is nonempty. -/
theorem flatAperture_harmonicMeasure_pos {p : Ambient (n + 1)} (hp : p ∈ upperHalfSpace n)
    {A : Set (Ambient (n + 1))} (hA : MeasurableSet A)
    (hTraceOpen : IsOpen (planeEmbed ⁻¹' A)) (hTrace : (planeEmbed ⁻¹' A).Nonempty) :
    0 < harmonicMeasure (upperHalfSpace n) p A := by
  have hVol : 0 < planarEntranceMeasure (isOpen_upperHalfSpace n) A := by
    rw [planarEntranceMeasure_upperHalfSpace, Measure.map_apply (continuous_planeEmbed n).measurable
      hA]
    exact hTraceOpen.measure_pos volume hTrace
  have hAC := (flatAperture_mutuallyAbsolutelyContinuous hp A).2
  refine pos_iff_ne_zero.mpr fun hZero ↦ hVol.ne' ?_
  have hNull := hAC (show (harmonicMeasure (upperHalfSpace n) p).restrict A univ = 0 by
    rw [Measure.restrict_apply_univ, hZero])
  rwa [Measure.restrict_apply_univ] at hNull

private theorem flatAperture_ball_mass {A : Set (Ambient (n + 1))} (hA : MeasurableSet A)
    (x : Ambient n) {r : ℝ} (hr : 0 < r) (hBall : ball x r ⊆ planeEmbed ⁻¹' A) :
    (planarEntranceMeasure (isOpen_upperHalfSpace n)).restrict A (ball (planeEmbed x) r) =
      ENNReal.ofReal (r ^ n) * volume (ball (0 : Ambient n) 1) := by
  have hTrace : planeEmbed ⁻¹' ball (planeEmbed x) r = ball x r := by
    ext y
    change dist (planeEmbed y) (planeEmbed x) < r ↔ dist y x < r
    rw [(isometry_flat_plane n).dist_eq]
  rw [flatAperture_map hA, Measure.map_apply (continuous_planeEmbed n).measurable
    isOpen_ball.measurableSet, hTrace, Measure.restrict_eq_self _ hBall,
    Measure.addHaar_ball_of_pos volume x hr, finrank_euclideanSpace, Fintype.card_fin]

/-- At each point of the plane inside the open aperture, the local
logarithmic ball quotient of planar entrance has limit `n`. -/
theorem flatAperture_localDimension_at {A : Set (Ambient (n + 1))} (hA : MeasurableSet A)
    (hTraceOpen : IsOpen (planeEmbed ⁻¹' A)) (x : Ambient n) (hx : planeEmbed x ∈ A) :
    Tendsto (localDimensionQuotient ((planarEntranceMeasure (isOpen_upperHalfSpace n)).restrict A)
      (planeEmbed x)) (𝓝[>] 0) (𝓝 (n : ℝ)) := by
  obtain ⟨δ, hδ, hBall⟩ := Metric.isOpen_iff.mp hTraceOpen x hx
  let c := (volume : Measure (Ambient n)).real (ball 0 1)
  have hc : 0 < c :=
    ENNReal.toReal_pos (isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩).ne'
      (isBounded_ball.measure_lt_top (μ := volume)).ne
  have hLim : Tendsto (fun r : ℝ ↦ Real.log c / Real.log r + n) (𝓝[>] 0) (𝓝 (n : ℝ)) := by
    simpa only [zero_add] using
      (Real.tendsto_log_nhdsGT_zero.const_div_atBot (Real.log c)).add
        (tendsto_const_nhds (x := (n : ℝ)))
  refine hLim.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one' ℝ))] with r hr hrδ hr1
  have hBall' : ball x r ⊆ planeEmbed ⁻¹' A := (ball_subset_ball (mem_Iio.mp hrδ).le).trans hBall
  have hr₀ : 0 < r := hr
  have hlog : Real.log r ≠ 0 := (Real.log_neg hr₀ hr1).ne
  simp only [localDimensionQuotient, flatAperture_ball_mass hA x hr₀ hBall', ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr₀.le _), ← measureReal_def, c,
    Real.log_mul (pow_ne_zero _ hr₀.ne') hc.ne', Real.log_pow]
  field_simp
  ring

/-- The flat planar aperture has local exponent `n` almost everywhere,
even when the aperture is unbounded. -/
theorem flatAperture_exactDimension {A : Set (Ambient (n + 1))} (hA : MeasurableSet A)
    (hTraceOpen : IsOpen (planeEmbed ⁻¹' A)) :
    ∀ᵐ y ∂(planarEntranceMeasure (isOpen_upperHalfSpace n)).restrict A,
      Tendsto (localDimensionQuotient ((planarEntranceMeasure (isOpen_upperHalfSpace n)).restrict A) y)
        (𝓝[>] 0) (𝓝 (n : ℝ)) := by
  let S := A ∩ {y : Ambient (n + 1) | y.ofLp (Fin.last n) = 0}
  have hS : MeasurableSet S := hA.inter
    (isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n))
      continuous_const).measurableSet
  have hAE : ∀ᵐ y ∂(planarEntranceMeasure (isOpen_upperHalfSpace n)).restrict A, y ∈ S := by
    rw [flatAperture_map hA]
    apply (ae_map_iff (p := fun y ↦ y ∈ S) (continuous_planeEmbed n).measurable.aemeasurable hS).mpr
    filter_upwards [ae_restrict_mem ((continuous_planeEmbed n).measurable hA)] with x hx
    exact ⟨hx, planeEmbed_height_zero x⟩
  filter_upwards [hAE] with y hy
  have hEq : planeEmbed (Harmonic.dropLast y) = y := planeEmbed_dropLast_of_last_zero hy.2
  exact hEq ▸ flatAperture_localDimension_at hA hTraceOpen _ (hEq.symm ▸ hy.1)

private theorem pole_flatAperture_exactDimension_bounded {p : Ambient (n + 1)}
    (hp : p ∈ upperHalfSpace n) {A : Set (Ambient (n + 1))}
    (hA : MeasurableSet A) (hTraceOpen : IsOpen (planeEmbed ⁻¹' A))
    (hBounded : Bornology.IsBounded A) :
    let μ := (harmonicMeasure (upperHalfSpace n) p).restrict A
    ∀ᵐ y ∂μ, Tendsto (localDimensionQuotient μ y) (𝓝[>] 0) (𝓝 (n : ℝ)) := by
  have : IsFiniteMeasure (harmonicMeasure (upperHalfSpace n) p) :=
    harmonicMeasure_finite _ _
  let ν := (planarEntranceMeasure (isOpen_upperHalfSpace n)).restrict A
  have hTraceBounded : Bornology.IsBounded (planeEmbed ⁻¹' A) :=
    (isometry_flat_plane n).antilipschitzWith.isBounded_preimage hBounded
  have : IsFiniteMeasure ν := by
    constructor
    change ((planarEntranceMeasure (isOpen_upperHalfSpace n)).restrict A) univ < ∞
    rw [Measure.restrict_apply_univ, planarEntranceMeasure_upperHalfSpace,
      Measure.map_apply (continuous_planeEmbed n).measurable hA]
    exact hTraceBounded.measure_lt_top
  exact ae_tendsto_localDimensionQuotient_of_absolutelyContinuous
    (flatAperture_mutuallyAbsolutelyContinuous hp A).1 (flatAperture_exactDimension hA hTraceOpen)

private theorem locally_localDimensionQuotient_restrict {Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) {B : Set Y} (hB : IsOpen B) {x : Y}
    (hx : x ∈ B) :
    localDimensionQuotient (μ.restrict B) x =ᶠ[𝓝[>] 0] localDimensionQuotient μ x := by
  obtain ⟨δ, hδ, hSub⟩ := Metric.isOpen_iff.mp hB x hx
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with r hr
  have hBall : ball x r ⊆ B := (ball_subset_ball (mem_Iio.mp hr).le).trans hSub
  rw [localDimensionQuotient, localDimensionQuotient, Measure.restrict_apply isOpen_ball.measurableSet,
    inter_eq_left.mpr hBall]

/-- A positive-height pole sees exponent `n` on every open planar
aperture, with boundedness removed by exhausting the aperture by balls. -/
theorem pole_flatAperture_exactDimension {p : Ambient (n + 1)} (hp : p ∈ upperHalfSpace n)
    {A : Set (Ambient (n + 1))} (hA : MeasurableSet A) (hTraceOpen : IsOpen (planeEmbed ⁻¹' A)) :
    let μ := (harmonicMeasure (upperHalfSpace n) p).restrict A
    ∀ᵐ y ∂μ, Tendsto (localDimensionQuotient μ y) (𝓝[>] 0) (𝓝 (n : ℝ)) := by
  let μ := (harmonicMeasure (upperHalfSpace n) p).restrict A
  let B (j : ℕ) : Set (Ambient (n + 1)) := ball 0 ((j : ℝ) + 1)
  have hLocal (j : ℕ) : ∀ᵐ y ∂μ.restrict (B j),
      Tendsto (localDimensionQuotient (μ.restrict (B j)) y) (𝓝[>] 0) (𝓝 (n : ℝ)) := by
    have hRestrict : μ.restrict (B j) = (harmonicMeasure (upperHalfSpace n) p).restrict (A ∩ B j) := by
      change ((harmonicMeasure (upperHalfSpace n) p).restrict A).restrict (B j) = _
      rw [Measure.restrict_restrict isOpen_ball.measurableSet, inter_comm]
    rw [hRestrict]
    exact pole_flatAperture_exactDimension_bounded hp (hA.inter isOpen_ball.measurableSet)
      (hTraceOpen.inter (isOpen_ball.preimage (continuous_planeEmbed n)))
      (isBounded_ball.subset inter_subset_right)
  have hAll : ∀ᵐ y ∂μ, ∀ j, y ∈ B j →
      Tendsto (localDimensionQuotient μ y) (𝓝[>] 0) (𝓝 (n : ℝ)) := by
    apply ae_all_iff.mpr
    intro j
    filter_upwards [(ae_restrict_iff' isOpen_ball.measurableSet).mp (hLocal j)] with y hy hB
    exact (hy hB).congr' (locally_localDimensionQuotient_restrict μ isOpen_ball hB)
  refine hAll.mono fun y hy ↦ ?_
  obtain ⟨j, hj⟩ := exists_nat_gt (dist y (0 : Ambient (n + 1)))
  exact hy j (mem_ball.mpr (by linarith))

/-- A finite-pole restriction to a nonempty open planar aperture has
upper Hausdorff dimension exactly the horizontal dimension. -/
theorem pole_flatAperture_upperHausdorffDimension {p : Ambient (n + 1)} (hp : p ∈ upperHalfSpace n)
    {A : Set (Ambient (n + 1))} (hA : MeasurableSet A) (hTraceOpen : IsOpen (planeEmbed ⁻¹' A))
    (hTrace : (planeEmbed ⁻¹' A).Nonempty) :
    upperHausdorffDimension ((harmonicMeasure (upperHalfSpace n) p).restrict A) = n := by
  have : IsFiniteMeasure (harmonicMeasure (upperHalfSpace n) p) :=
    harmonicMeasure_finite _ _
  have hMass : (harmonicMeasure (upperHalfSpace n) p).restrict A univ ≠ 0 := by
    rw [Measure.restrict_apply_univ]
    exact (flatAperture_harmonicMeasure_pos hp hA hTraceOpen hTrace).ne'
  have hNonzero : (harmonicMeasure (upperHalfSpace n) p).restrict A ≠ 0 := by
    intro h
    exact hMass (by simp [h])
  exact upperHausdorffDimension_eq_of_ae_tendsto_localDimensionQuotient (d := (n : ℝ≥0)) hNonzero
    (by simpa only [NNReal.coe_natCast] using pole_flatAperture_exactDimension hp hA hTraceOpen)

/-- Normalizing the flat finite-pole aperture also preserves its exact
local exponent. -/
theorem normalized_flatAperture_exactDimension {p : Ambient (n + 1)} (hp : p ∈ upperHalfSpace n)
    {A : Set (Ambient (n + 1))} (hA : MeasurableSet A) (hTraceOpen : IsOpen (planeEmbed ⁻¹' A))
    (hTrace : (planeEmbed ⁻¹' A).Nonempty) :
    let μ := harmonicApertureMeasure (upperHalfSpace n) p A
    ∀ᵐ y ∂μ, Tendsto (localDimensionQuotient μ y) (𝓝[>] 0) (𝓝 (n : ℝ)) := by
  have : IsFiniteMeasure (harmonicMeasure (upperHalfSpace n) p) := harmonicMeasure_finite _ _
  have : IsProbabilityMeasure (harmonicApertureMeasure (upperHalfSpace n) p A) :=
    normalizeOn_isProbabilityMeasure _ _ (flatAperture_harmonicMeasure_pos hp hA hTraceOpen hTrace)
      (measure_lt_top _ _)
  exact ae_tendsto_localDimensionQuotient_of_absolutelyContinuous
    (μ := harmonicApertureMeasure (upperHalfSpace n) p A) Measure.smul_absolutelyContinuous
    (pole_flatAperture_exactDimension hp hA hTraceOpen)

end FlatPlane

section ResetEndpoint

variable {n : ℕ} {X ι : Type*} [TopologicalSpace X]

/-- The planar exit measure of the actual reset domain at zero attenuation
is the image of horizontal Lebesgue measure. -/
theorem reset_zero_amplitude_planarEntrance (G : ResetMotion (n + 1) X ι)
    (hBase : G.base = upperHalfSpace n) {t : X} (ht : G.amplitude t = 0) :
    planarEntranceMeasure (G.open_fluid t) = (volume : Measure (Ambient n)).map planeEmbed := by
  ext S hS
  rw [planarEntranceMeasure_apply (G.open_fluid t) hS,
    G.fluid_eq_base_of_amplitude_zero ht, hBase, ← planarEntranceMeasure_apply (isOpen_upperHalfSpace n) hS,
    planarEntranceMeasure_upperHalfSpace]

/-- The aperture restriction of the actual reset domain at zero
attenuation is exact dimensional with the horizontal exponent. -/
theorem reset_zero_amplitude_aperture_dimension (G : ResetMotion (n + 1) X ι)
    (hBase : G.base = upperHalfSpace n) {t : X} (ht : G.amplitude t = 0)
    {p : Ambient (n + 1)} (hp : p ∈ upperHalfSpace n)
    {A : Set (Ambient (n + 1))} (hA : MeasurableSet A) (hTraceOpen : IsOpen (planeEmbed ⁻¹' A))
    (hTrace : (planeEmbed ⁻¹' A).Nonempty) :
    let μ := (harmonicMeasure (G.fluid t) p).restrict A
    upperHausdorffDimension μ = n ∧
      ∀ᵐ y ∂μ, Tendsto (localDimensionQuotient μ y) (𝓝[>] 0) (𝓝 (n : ℝ)) := by
  rw [G.fluid_eq_base_of_amplitude_zero ht, hBase]
  exact ⟨pole_flatAperture_upperHausdorffDimension hp hA hTraceOpen hTrace,
    pole_flatAperture_exactDimension hp hA hTraceOpen⟩

/-- The ordinary exit dimension gives exactly zero Wolff excess for
the actual flat reset at every positive-height pole. -/
theorem wolff_reset_zero_amplitude {k : ℕ} (G : ResetMotion (k + 3) X ι)
    (hBase : G.base = upperHalfSpace (k + 2)) {t : X} (ht : G.amplitude t = 0)
    {p : Space k} (hp : p ∈ upperHalfSpace (k + 2)) : wolff (G.fluid t) p = 0 := by
  have hFull := (reset_zero_amplitude_aperture_dimension G hBase ht hp MeasurableSet.univ
    (by rw [preimage_univ]; exact isOpen_univ) (by rw [preimage_univ]; exact univ_nonempty)).1
  rw [Measure.restrict_univ] at hFull
  rw [wolff, hFull, ENNReal.toReal_natCast, sub_self]

/-- If the local coding gives an entropy-to-scale exact rate at the
actual flat aperture, that rate must be its horizontal dimension. -/
theorem flat_attenuation_score_zero_of_actual_rate (G : ResetMotion (n + 1) X ι)
    (hBase : G.base = upperHalfSpace n) {t : X} (ht : G.amplitude t = 0)
    {p : Ambient (n + 1)} (hp : p ∈ upperHalfSpace n)
    {A : Set (Ambient (n + 1))} (hA : MeasurableSet A) (hTraceOpen : IsOpen (planeEmbed ⁻¹' A))
    (hTrace : (planeEmbed ⁻¹' A).Nonempty) {h χ : ℝ}
    (hRate : ∀ᵐ y ∂harmonicApertureMeasure (G.fluid t) p A,
      Tendsto (localDimensionQuotient (harmonicApertureMeasure (G.fluid t) p A) y)
        (𝓝[>] 0) (𝓝 (h / χ))) : max 0 (h / χ - n) = 0 := by
  rw [G.fluid_eq_base_of_amplitude_zero ht, hBase] at hRate
  have : IsFiniteMeasure (harmonicMeasure (upperHalfSpace n) p) := harmonicMeasure_finite _ _
  have : IsProbabilityMeasure (harmonicApertureMeasure (upperHalfSpace n) p A) :=
    normalizeOn_isProbabilityMeasure _ _ (flatAperture_harmonicMeasure_pos hp hA hTraceOpen hTrace)
      (measure_lt_top _ _)
  obtain ⟨z, hFirst, hSecond⟩ :=
    (hRate.and (normalized_flatAperture_exactDimension hp hA hTraceOpen hTrace)).exists
  rw [tendsto_nhds_unique hFirst hSecond, sub_self, max_self]

/-- The stationary score used in the continuity theorem vanishes at a
zero-amplitude reset whenever its positive-side address coding satisfies
the physical aperture rate theorem. -/
theorem flat_attenuation_stationary_score_zero {I : Type*}
    [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
    (G : ResetMotion (n + 1) X ι) (hBase : G.base = upperHalfSpace n)
    {t : X} (ht : G.amplitude t = 0)
    {p : Ambient (n + 1)} (hp : p ∈ upperHalfSpace n)
    {A : Set (Ambient (n + 1))} (hA : MeasurableSet A) (hTraceOpen : IsOpen (planeEmbed ⁻¹' A))
    (hTrace : (planeEmbed ⁻¹' A).Nonempty)
    (root π : Measure (ℕ → I)) [IsProbabilityMeasure root] [IsProbabilityMeasure π]
    (K : AddressMetricCoding root (harmonicApertureMeasure (G.fluid t) p A))
    (hstat : MeasurePreserving (addressShift 1) π π)
    {C a q : ℝ} {side : I → ℝ} (hC : 0 < C) (ha : 0 < a) (hq : q < 1)
    (hside : ∀ i, 0 < side i ∧ side i ≤ q)
    (hroot : AddressPowerComparison root root C a) (hπ : AddressPowerComparison π root C a)
    (moments : AddressMarginalMoments root C a side) (B : AddressBallTrap K side) :
    max 0 ((∫ x, addressInfiniteConditionalInformation π x ∂π) /
      (∫ x, addressLogContraction side x ∂π) - n) = 0 := by
  have hmass : harmonicMeasure (G.fluid t) p A ≠ 0 := by
    rw [G.fluid_eq_base_of_amplitude_zero ht, hBase]
    exact (flatAperture_harmonicMeasure_pos hp hA hTraceOpen hTrace).ne'
  obtain ⟨ν, hν, hErgodic, hνpow, _, _, _, _, hRate⟩ :=
    ae_harmonicAperture_localDimension (G.fluid t) p A hmass root K
      hC ha hq hside hroot moments B
  let := hν
  have hEq : ν = π :=
    stationary_addressLaw_unique root ν π hErgodic.toMeasurePreserving hstat hC ha hνpow hπ
  rw [hEq] at hRate
  exact flat_attenuation_score_zero_of_actual_rate G hBase ht hp hA hTraceOpen hTrace hRate

end ResetEndpoint

section GluedEndpoint

/-- Upper bounds on the active restriction, inherited restriction, and
flat boundary carrier bound the dimension of the whole exit measure. -/
theorem upperHausdorffDimension_le_of_glued_cover {Y : Type*} [EMetricSpace Y] [MeasurableSpace Y]
    {μ : Measure Y} {S L F : Set Y} {d : ℝ≥0∞}
    (hF : MeasurableSet F) (hFull : μ (S ∪ L ∪ F)ᶜ = 0)
    (hActive : upperHausdorffDimension (μ.restrict S) ≤ d)
    (hInherited : upperHausdorffDimension (μ.restrict L) ≤ d) (hFlat : dimH F ≤ d) :
    upperHausdorffDimension μ ≤ d := by
  have hRest : upperHausdorffDimension (μ.restrict F) ≤ d :=
    (upperHausdorffDimension_le_dimH hF (by rw [Measure.restrict_apply hF.compl]; simp)).trans hFlat
  have hDom : μ ≤ (μ.restrict S + μ.restrict L) + μ.restrict F := by
    calc
      μ = μ.restrict (S ∪ L ∪ F) :=
        (Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hFull)).symm
      _ ≤ μ.restrict (S ∪ L) + μ.restrict F := Measure.restrict_union_le _ _
      _ ≤ (μ.restrict S + μ.restrict L) + μ.restrict F :=
        add_le_add (Measure.restrict_union_le S L) le_rfl
  calc
    _ ≤ upperHausdorffDimension ((μ.restrict S + μ.restrict L) + μ.restrict F) :=
      upperHausdorffDimension_mono hDom
    _ ≤ _ := by
      rw [upperHausdorffDimension_add, upperHausdorffDimension_add]
      exact max_le (max_le hActive hInherited) hRest

/-- If every piece of a glued boundary carries exit dimension at most
the flat dimension, its capped Wolff excess is zero. -/
theorem capped_wolff_eq_zero_of_glued_cover {k : ℕ}
    {U S L F : Set (Space k)} (hU : IsOpen U) {p : Space k} (hp : p ∈ U)
    (hCover : frontier U ⊆ S ∪ L ∪ F) (hF : MeasurableSet F)
    (hActive : upperHausdorffDimension ((harmonicMeasure U p).restrict S) ≤ (k + 2 : ℕ))
    (hInherited : upperHausdorffDimension ((harmonicMeasure U p).restrict L) ≤ (k + 2 : ℕ))
    (hFlat : dimH F ≤ (k + 2 : ℕ)) : max 0 (wolff U p) = 0 := by
  have hFull := measure_mono_null (compl_subset_compl.mpr hCover)
    (harmonicMeasure_frontier_compl hU hp)
  have hDim := upperHausdorffDimension_le_of_glued_cover hF hFull hActive hInherited hFlat
  have hReal := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hDim
  rw [ENNReal.toReal_natCast] at hReal
  rw [wolff]
  exact max_eq_left (sub_nonpos.mpr hReal)

/-- The inherited part may be treated by its meridional projection instead
of assuming a boundary dimension for that lifted part. The flat active
part and the clipping/seam pieces enter through their geometric bounds. -/
theorem capped_wolff_eq_zero_of_flat_active_and_lateral_lift {k : ℕ}
    (base : Ambient (k + 2) ≃L[ℝ] ℝ × Ambient (k + 1))
    {U S L F : Set (Space k)} (hU : IsOpen U) {p : Space k} (hp : p ∈ U)
    (hCover : frontier U ⊆ S ∪ L ∪ F)
    (hS : MeasurableSet S) (hL : MeasurableSet L) (hF : MeasurableSet F)
    (hActive : dimH S ≤ (k + 2 : ℕ)) (hFlat : dimH F ≤ (k + 2 : ℕ))
    (old : Measure (Ambient (k + 2))) [IsFiniteMeasure old]
    (hOld : upperHausdorffDimension old ≤ (k + 1 : ℕ))
    {R : ℝ} {B : ℝ≥0}
    (hPos : ∀ v ∈ L, 0 < (sectorCoordinates base v).1.1 + R)
    (hRad : ∀ v ∈ L, Real.sqrt
      (((sectorCoordinates base v).1.1 + R)^2 + (sectorCoordinates base v).2^2) ≤ B)
    (hProj : ((harmonicMeasure U p).restrict L).map
      (base.symm ∘ meridional R ∘ sectorCoordinates base) ≪ old) :
    max 0 (wolff U p) = 0 := by
  have hLat := euclidean_lateral_dimension_le base hL hPos hRad hProj
  have hInherited : upperHausdorffDimension ((harmonicMeasure U p).restrict L) ≤ (k + 2 : ℕ) := by
    calc
      _ ≤ upperHausdorffDimension old + 1 := hLat
      _ ≤ ((k + 1 : ℕ) : ℝ≥0∞) + 1 := add_le_add hOld le_rfl
      _ = _ := by norm_cast
  have hActive' : upperHausdorffDimension ((harmonicMeasure U p).restrict S) ≤ (k + 2 : ℕ) :=
    (upperHausdorffDimension_le_dimH hS (by rw [Measure.restrict_apply hS.compl]; simp)).trans hActive
  exact capped_wolff_eq_zero_of_glued_cover hU hp hCover hF hActive' hInherited hFlat

/-- If a nonempty flat aperture remains visible in the glued domain,
its measure class supplies the matching lower bound and the ordinary
Wolff excess is zero. -/
theorem wolff_eq_zero_of_glued_flat_aperture {k : ℕ}
    {U S L F A : Set (Space k)} (hU : IsOpen U) {p q : Space k} (hp : p ∈ U)
    (hq : q ∈ upperHalfSpace (k + 2)) (hCover : frontier U ⊆ S ∪ L ∪ F)
    (hS : MeasurableSet S) (hL : MeasurableSet L) (hF : MeasurableSet F)
    (hA : MeasurableSet A) (hTraceOpen : IsOpen (planeEmbed ⁻¹' A))
    (hTrace : (planeEmbed ⁻¹' A).Nonempty)
    (hClass₁ : (harmonicMeasure U p).restrict S ≪ (harmonicMeasure (upperHalfSpace (k + 2)) q).restrict A)
    (hClass₂ : (harmonicMeasure (upperHalfSpace (k + 2)) q).restrict A ≪ (harmonicMeasure U p).restrict S)
    (hInherited : upperHausdorffDimension ((harmonicMeasure U p).restrict L) ≤ (k + 2 : ℕ))
    (hFlat : dimH F ≤ (k + 2 : ℕ)) : wolff U p = 0 := by
  have hActive : upperHausdorffDimension ((harmonicMeasure U p).restrict S) = (k + 2 : ℕ) :=
    (upperHausdorffDimension_eq_of_mutuallyAbsolutelyContinuous hClass₁ hClass₂).trans
      (pole_flatAperture_upperHausdorffDimension hq hA hTraceOpen hTrace)
  have hFull := measure_mono_null (compl_subset_compl.mpr hCover)
    (harmonicMeasure_frontier_compl hU hp)
  have hDim := upperHausdorffDimension_eq_active_patch hS hL hF hFull
    (hInherited.trans_eq hActive.symm) (hFlat.trans_eq hActive.symm)
  rw [wolff, hDim, hActive, ENNReal.toReal_natCast, sub_self]

end GluedEndpoint

end

end ABG5
