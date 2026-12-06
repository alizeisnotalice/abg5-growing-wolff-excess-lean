module

public import ABG5.G26IndexedSweptCoding
public import ABG5.PlacedActiveRoot

/-! Geometry and actual finite-pole rates of the full G26 cap in the raise coordinates. -/

@[expose] public section

namespace ABG5

open Filter Harmonic MeasureTheory Metric Set
open scoped Topology NNReal

noncomputable section

variable {k : ℕ} {η : ℝ} {cap : Set (Space k)} {p : Space k}

local notation "full" => (⟨1, by simp⟩ : Icc (0 : ℝ) 1)
local notation "centeredPole" => Homeomorph.symm (horizontalTranslate (centeredAttenuationMidpoint (k+2))) p
local notation "swap" => capVerticalSwap (k+1)
local notation "capIndex" => Fin.castSucc (Fin.last (k+1))
local notation "centerCylinder" => frameCylinder (centeredAttenuationRootBox (k+2))

private theorem g26CapRaise_swap_height (z : Space k) :
    (swap z).ofLp capIndex = planarHeight z := by
  change z.ofLp (Equiv.swap (Fin.last (k+2)) capIndex capIndex) = z.ofLp (Fin.last (k+2))
  rw [Equiv.swap_apply_right]

private theorem g26CapRaise_preimage_upper :
    swap ⁻¹' upperHalfSpace (k+2) = gluingHalfSpace capIndex := by
  ext z
  change 0 < (swap z).ofLp (Fin.last (k+2)) ↔ 0 < z.ofLp capIndex
  change 0 < z.ofLp (Equiv.swap (Fin.last (k+2)) capIndex (Fin.last (k+2))) ↔ _
  rw [Equiv.swap_apply_left]

/-- A positive centered pyramid lies in the same physical root cylinder. -/
theorem g26_centered_pyramid_subset_rootCylinder {c : ℝ} (hc : 0 < c) :
    rootDoublePyramid (0 : Space k) 1 c ⊆ centerCylinder := by
  rw [centeredAttenuationRootCylinder_eq]
  intro z hz i
  have hi := hz i
  simp only [pyramidHeight, pyramidWallGap, PiLp.zero_apply, sub_zero, one_div] at hi
  change |z i.castSucc| < 1/2
  by_contra! h
  have hp := mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.mpr h)
  linarith [abs_nonneg (z (Fin.last (k+2)))]

theorem g26_sweptObservation_subset_moved_rootCylinder {c : ℝ} (hc : 0 < c) :
    g26SweptObservation k c ⊆ swap ⁻¹' centerCylinder :=
  preimage_mono (g26_centered_pyramid_subset_rootCylinder (k := k) hc)

/-- A rigid motion carries every marked disk to the image frontier
in the transported chart. -/
theorem MarkedResetFace.isometricImage {n : ℕ} {F : Set (Ambient (n+1))}
    {Q : Set (Ambient n)} {pose : Ambient (n+1) ≃ᵢ Ambient (n+1)} {s A : ℝ}
    (h : MarkedResetFace F Q pose s A) (e : Ambient (n+1) ≃ᵢ Ambient (n+1)) :
    MarkedResetFace (e '' F) Q (pose.trans e) s A := by
  refine ⟨h.scale_pos, h.wall_le, ?_⟩
  intro u hu x hx hHeight
  have hBall : e.symm x ∈ ball (pose (resetFrameFoot u)) (A*s) := by
    rw [mem_ball, ← e.dist_eq, e.apply_symm_apply]
    exact hx
  have hHeight' : resetFrameHeight pose (e.symm x) = 0 := hHeight
  have hDisk := h.disk u hu (e.symm x) hBall hHeight'
  have hImage := mem_image_of_mem e hDisk
  change e (e.symm x) ∈ e.toHomeomorph '' frontier F at hImage
  rwa [e.toHomeomorph.image_frontier, e.apply_symm_apply] at hImage

namespace G26LiteralReferenceData

variable (r : G26LiteralReferenceData k η cap p)

/-- The entire frontier over the centered cylinder lies in every pyramid
with width exceeding the actual thinness of the motion. -/
theorem full_centered_frontier_pyramid {c : ℝ} (hc : η < c) :
    centerCylinder ∩ frontier (r.motion.fluid full) ⊆ rootDoublePyramid (0 : Space k) 1 c := by
  rw [centeredAttenuationRootCylinder_eq]
  exact r.full_frontier_carrier hc

theorem full_centered_frontier_cover_pyramid {c : ℝ} (hc : η < c) :
    frontier (r.motion.fluid full) ⊆
      rootDoublePyramid 0 1 c ∪ {z | z (Fin.last (k+2)) = 0} := by
  intro z hz
  rcases r.full_frontier_cover hz with hz' | hz'
  · exact Or.inl (r.full_centered_frontier_pyramid hc ⟨hz', hz⟩)
  · exact Or.inr hz'

/-- The full fluid, including its closure, has the explicit vertical floor. -/
theorem full_centered_closed_floor :
    closure (r.motion.fluid full) ⊆ {z | -(η/2) ≤ planarHeight z} := by
  refine closure_minimal ?_ (isClosed_le continuous_const (PiLp.continuous_apply 2 _ _))
  intro z hz
  by_cases hUp : z ∈ upperHalfSpace (k+2)
  · change -(η/2) ≤ planarHeight z
    have hz₀ : 0 < planarHeight z := hUp
    linarith [r.thin_positive]
  · have ht := r.lower_thin full ⟨hz,hUp⟩
    have h := (ht (0 : Fin (k+2))).2
    simp only [pyramidHeight, pyramidWallGap, PiLp.zero_apply, sub_zero] at h
    have hη := mul_nonneg r.thin_positive.le (abs_nonneg (z (0 : Fin (k+2)).castSucc))
    change -(η/2) ≤ z (Fin.last (k+2))
    linarith [neg_abs_le (z (Fin.last (k+2)))]

/-- The actual full-amplitude cap has the required geometry in the raise coordinates. -/
theorem full_cap_raise_geometry {c : ℝ} (hc : η < c) :
    let U := r.sweptPhase
    let q := swap centeredPole
    let B := g26SweptObservation k c
    IsOpen U ∧ IsPreconnected U ∧
    upperHalfSpace (k+2) ⊆ swap ⁻¹' U ∧ gluingHalfSpace capIndex ⊆ U ∧
    closure U ⊆ {z | -(η/2) ≤ z.ofLp capIndex} ∧
    IsCompact (closure (U \ gluingHalfSpace capIndex)) ∧
    swap q ∈ upperHalfSpace (k+2) ∧ q ∈ U ∧ IsOpen B ∧
    frontier U ⊆ B ∪ {z | z.ofLp capIndex = 0} := by
  let e := (g26SweptCoordinateSwap k).toHomeomorph
  have hUpper : upperHalfSpace (k+2) ⊆ r.motion.fluid full := (r.phase full).upper
  have hPreconn : IsPreconnected r.sweptPhase := by
    change IsPreconnected (e ⁻¹' r.motion.fluid full)
    rw [← e.image_symm]
    exact r.full_preconnected.image e.symm e.symm.continuous.continuousOn
  have hCore : gluingHalfSpace capIndex ⊆ r.sweptPhase := by
    rw [← g26CapRaise_preimage_upper]
    exact preimage_mono hUpper
  have hFloor : closure r.sweptPhase ⊆ {z | -(η/2) ≤ z.ofLp capIndex} := by
    intro z hz
    change z ∈ closure (e ⁻¹' r.motion.fluid full) at hz
    rw [← e.preimage_closure] at hz
    have hf := r.full_centered_closed_floor hz
    have hEq := g26CapRaise_swap_height (swap z)
    rw [capVerticalSwap_involutive] at hEq
    change -(η/2) ≤ z.ofLp capIndex
    rw [hEq]
    exact hf
  have hComp : IsCompact (closure (r.sweptPhase \ gluingHalfSpace capIndex)) := by
    rw [← g26CapRaise_preimage_upper]
    change IsCompact (closure (e ⁻¹' r.motion.fluid full \ e ⁻¹' upperHalfSpace (k+2)))
    rw [← preimage_sdiff, ← e.preimage_closure, ← e.image_symm]
    exact r.full_compact_lower.image e.symm.continuous
  have hPole : swap (swap centeredPole) ∈ upperHalfSpace (k+2) := by
    rw [capVerticalSwap_involutive]
    exact r.center_pole_upper
  refine ⟨r.isOpen_sweptPhase, hPreconn, r.sweptPhase_preimage_swap.symm ▸ hUpper, hCore,
    hFloor, hComp, hPole, hUpper hPole,
    (isOpen_rootDoublePyramid (0 : Space k) 1 c).preimage (continuous_capVerticalSwap _), ?_⟩
  intro z hz
  change z ∈ frontier (e ⁻¹' r.motion.fluid full) at hz
  rw [← e.preimage_frontier] at hz
  rcases r.full_centered_frontier_cover_pyramid hc hz with h | h
  · exact Or.inl h
  · have hEq := g26CapRaise_swap_height (swap z)
    rw [capVerticalSwap_involutive] at hEq
    exact Or.inr (hEq.trans h)

/-- The actual harmonic aperture is unchanged when restricted to the smaller pyramid. -/
theorem full_centered_pyramid_rate {c : ℝ} (hc : η < c) {δ : ℝ≥0}
    (hRate : FinitePoleApertureRate (r.motion.fluid full) centeredPole centerCylinder δ) :
    FinitePoleApertureRate (r.motion.fluid full) centeredPole (rootDoublePyramid 0 1 c) δ := by
  let μ := harmonicMeasure (r.motion.fluid full) centeredPole
  have hPole := (r.phase full).upper r.center_pole_upper
  have hFront : ∀ᵐ x ∂μ, x ∈ frontier (r.motion.fluid full) := by
    rw [ae_iff]
    exact harmonicMeasure_frontier_compl (r.motion.open_fluid full) hPole
  have hSame : rootDoublePyramid (0 : Space k) 1 c =ᵐ[μ] centerCylinder :=
    hFront.mono fun _ hz => ⟨fun h =>
      g26_centered_pyramid_subset_rootCylinder (k := k) (r.thin_positive.trans hc) h,
      fun h => r.full_centered_frontier_pyramid hc ⟨h, hz⟩⟩
  unfold FinitePoleApertureRate harmonicApertureMeasure at hRate ⊢
  change μ (rootDoublePyramid 0 1 c) ≠ 0 ∧ _
  rw [measure_congr hSame, Measure.restrict_congr_set hSame]
  exact hRate

theorem full_centered_pyramid_rate_of_positive_score {c : ℝ} (hc : η < c)
    (hPos : 0 < r.reference.score 1) :
    ∃ δ : ℝ≥0, (k+2:ℕ) < (δ : ℝ) ∧
      FinitePoleApertureRate (r.motion.fluid full) centeredPole (rootDoublePyramid 0 1 c) δ := by
  obtain ⟨δ, hδ, hRate⟩ := r.full_centered_rate_of_positive_score hPos
  exact ⟨δ, hδ, r.full_centered_pyramid_rate hc hRate⟩

private def g26CapRaiseLinearSwap (k : ℕ) : Space k ≃ₗᵢ[ℝ] Space k :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (Equiv.swap (Fin.last (k+2)) (Fin.last (k+1)).castSucc).symm

private theorem g26CapRaise_similarity_eq_swap (k : ℕ) :
    ⇑(exitSimilarity 0 zero_lt_one (g26CapRaiseLinearSwap k)) = capVerticalSwap (k+1) := by
  funext z
  rw [exitSimilarity_apply, one_smul, zero_add]
  rfl

private theorem g26CapRaise_swap_image (A : Set (Space k)) : swap '' A = swap ⁻¹' A := by
  let e := (g26SweptCoordinateSwap k).toHomeomorph
  change e.symm '' A = e ⁻¹' A
  rw [e.image_symm]

/-- The same exact local exponent holds for the moved Brownian law on the
moved physical pyramid. -/
theorem full_cap_pyramid_rate {c : ℝ} (hc : η < c) {δ : ℝ≥0}
    (hRate : FinitePoleApertureRate (r.motion.fluid full) centeredPole centerCylinder δ) :
    FinitePoleApertureRate r.sweptPhase (swap centeredPole) (g26SweptObservation k c) δ := by
  let f := exitSimilarity 0 zero_lt_one (g26CapRaiseLinearSwap k)
  have hRate' := r.full_centered_pyramid_rate hc hRate
  have hMeas := (isOpen_rootDoublePyramid (0 : Space k) 1 c).measurableSet
  have hMass := harmonicMeasure_similarity_apply_image 0 zero_lt_one (g26CapRaiseLinearSwap k)
    (r.motion.open_fluid full) hMeas centeredPole
  have hDim := harmonicAperture_exact_dimension_similarity (r.motion.open_fluid full) hMeas
    centeredPole 0 zero_lt_one (g26CapRaiseLinearSwap k) hRate'.2
  have hMoved : FinitePoleApertureRate (f '' r.motion.fluid full) (f centeredPole)
      (f '' rootDoublePyramid 0 1 c) δ := ⟨hMass.trans_ne hRate'.1, hDim⟩
  simpa only [f, g26CapRaise_similarity_eq_swap, g26CapRaise_swap_image,
    sweptPhase, g26SweptObservation] using hMoved

theorem full_cap_pyramid_rate_of_positive_score {c : ℝ} (hc : η < c)
    (hPos : 0 < r.reference.score 1) :
    ∃ δ : ℝ≥0, (k+2:ℕ) < (δ : ℝ) ∧
      FinitePoleApertureRate r.sweptPhase (swap centeredPole) (g26SweptObservation k c) δ := by
  obtain ⟨δ, hδ, hRate⟩ := r.full_centered_rate_of_positive_score hPos
  exact ⟨δ, hδ, r.full_cap_pyramid_rate hc hRate⟩

/-- The moved pole and domain give exactly the full-amplitude reference score. -/
theorem full_cap_wolff_eq_reference_score :
    wolff r.sweptPhase (swap centeredPole) = r.reference.score 1 := by
  rw [show r.reference.score 1 = wolff (r.motion.fluid full) centeredPole from r.centered_score full]
  apply wolff_eq_of_exit_dimensions
  simpa only [g26CapRaise_similarity_eq_swap, g26CapRaise_swap_image, sweptPhase] using
    upperHausdorffDimension_harmonicMeasure_similarity 0 zero_lt_one (g26CapRaiseLinearSwap k)
      (r.motion.open_fluid full) centeredPole

end G26LiteralReferenceData

/-- The native full site has the required disk on the actual
predecessor frontier, in the raise coordinates. -/
theorem G26LiteralChartReferenceData.sweptMark
    {Faces : Type} {charts : Faces → TiltedTerminalChart (k+2)}
    {A b K M τ : ℝ} {minLevel : ℕ}
    (r : G26LiteralChartReferenceData k η cap p charts A b minLevel K M τ)
    (i : r.data.FullSite) :
    MarkedResetFace (swap ⁻¹' (upperHalfSpace (k+2) ∪ cap)) (r.sweptCube i) (r.sweptPose i)
      (r.data.fullActiveMotion.ratio () i) A := by
  rw [← G26LiteralReferenceData.g26CapRaise_swap_image, r.terminalFullEquiv_ratio]
  exact (r.terminal_centered_mark (r.terminalFullEquiv.symm i)).isometricImage
    (g26SweptCoordinateSwap k)

/-- The small-cap hypothesis leaves strict room below the width-one-eighth
geometric threshold. -/
theorem g26_small_cap_thinness_le_one_thirtysecond {B K : ℝ} (hK : 3 ≤ K)
    (hBsmall : B ≤ (1/(16*K^2))/(64*((K+3)*(32*K)))) : 2*B ≤ 1/32 := by
  let M := (K+3)*(32*K)
  let τ := 1/(16*K^2)
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hτ : τ ≤ 1 := by
    apply (div_le_one (show 0 < (16:ℝ)*K^2 by positivity)).mpr
    have hSq : 1 ≤ K^2 := one_le_pow₀ (by linarith)
    linarith
  have hDiv : τ / (64*M) ≤ 1/64 := by
    apply (div_le_iff₀ (show 0 < 64*M by positivity)).mpr
    linarith
  linarith [hBsmall.trans hDiv]

end

end ABG5
