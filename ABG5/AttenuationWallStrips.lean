module

public import ABG5.AttenuationPrefixReference

/-!
# Uniform relative wall strips for the actual planar entrance law
-/

@[expose] public section

namespace ABG5

open Filter Harmonic MeasureTheory Metric Set
open scoped ENNReal Topology BigOperators InnerProductSpace

noncomputable section

namespace ResetMotion

variable {n : ℕ} {X I : Type*} [TopologicalSpace X] (G : ResetMotion ((n+1)+1) X I)

/-- The normalized true root law has a uniform power bound for small
distance to the base walls. The numerator is a finite sum of affine
codimension-two tubes, and the denominator is bounded below at the
actual boundary point over the center. -/
theorem UnitRootGeometry.uniform_initialRoot_wallStrip
    {η b K M τ : ℝ} (h : G.UnitRootGeometry η) (hη : 0 ≤ η) (hηb : η < b)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hShape : ∀ t, OutwardPhaseModels (n+1) K M τ (G.fluid t)) :
    ∃ C γ : ℝ, 1 ≤ C ∧ 0 < γ ∧ ∀ t δ, 0 < δ →
      (normalizeOn (planarEntranceMeasure (G.open_fluid t))
          (frameCylinder (initialRootBox (n+1)))).real
        {z | resetWall (frameUnitOpenCube (n+1)) z < δ} ≤ C * δ^γ := by
  let o := attenuationUnitCenter (n+1)
  let R := (((n+1):ℝ)+2)*(1+η)
  let r := ((b-η)/(1+b))*(1/2)
  let H := G.heightBound/(1-G.contraction) + 1
  let J := Fin (n+1) × Bool
  have hb := hη.trans_lt hηb
  have hR : 0 < R := by dsimp [R]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hH₀ : 0 ≤ G.heightBound/(1-G.contraction) :=
    div_nonneg G.heightBound_nonneg (sub_nonneg.mpr G.contraction_lt_one.le)
  have hH : 0 < H := by dsimp [H]; positivity
  have hLower (t : X) (z : Ambient ((n+1)+1)) (hz : z ∈ G.fluid t) :
      -H ≤ planarHeight z := by
    have ht := G.lower_height_of_planar_base h.base h.mounted t hz
    dsimp [H, planarHeight]
    linarith
  obtain ⟨U,hU⟩ := uniform_planar_ball_mass_upper (n := n) hH.le
    (norm_nonneg o) (show 0 < 2*R by positivity)
  obtain ⟨L,hL,hLbound⟩ := uniform_phase_planar_ball_mass_lower (n := n)
    (R := R+‖o‖) hK hM hτ hτK hH hr
  obtain ⟨A,γ,hA,hγ,hTube⟩ := uniform_phase_planar_affine_tube_decay
    (n := n) hK hM hτ hτK
  let C := max 1 ((Fintype.card J : ℝ) * A * U / L)
  refine ⟨C, γ, le_max_left _ _, hγ, fun t δ hδ => ?_⟩
  let D := G.fluid t
  let m := planarEntranceMeasure (G.open_fluid t)
  let F := doublePyramidRoot D o 1 b
  let E := {z : Ambient ((n+1)+1) | resetWall (frameUnitOpenCube (n+1)) z < δ}
  let ν := normalizeOn m F
  have hE : MeasurableSet E := measurableSet_lt
    ((continuous_infDist_pt _).comp (continuous_dropLast _)).measurable measurable_const
  have hEq : normalizeOn m (frameCylinder (initialRootBox (n+1))) = ν :=
    h.normalizeOn_initialRoot_eq_return G hη hηb t
  change (normalizeOn m (frameCylinder (initialRootBox (n+1)))).real E ≤ _
  rw [hEq]
  obtain ⟨hThin,x,hx,hGap⟩ := h.thin_center_for_return G hη hηb t
  have hF : F ⊆ ball o R := by
    simpa only [R, Nat.cast_succ, mul_one] using
      hThin.trans (closedThinPyramid_subset_ball (Nat.succ_pos n) one_pos hη)
  have hNormX : ‖x‖ ≤ R + ‖o‖ := by
    have hh := dist_triangle x o 0
    rw [dist_zero_right, dist_zero_right] at hh
    linarith [mem_ball.mp (hF hx)]
  have hLower' := hLbound (G.open_fluid t) (hShape t) (hLower t) x hx.1 hNormX
  have hSupp : m (frontier D)ᶜ = 0 := mem_ae_iff.mp
    (planarEntranceMeasure_ae_frontier (G.open_fluid t) (hShape t).upper (hLower t))
  have hBracket := doublePyramidRoot_mass_bracket (Nat.succ_pos n) hSupp one_pos hη hηb hThin (hThin hx) hGap
  have hMass : (L:ENNReal) ≤ m F := hLower'.trans hBracket.1
  have hPos : 0 < m F := (show 0 < (L:ENNReal) by exact_mod_cast hL).trans_le hMass
  have := (planarEntranceMeasure_distributionalFlux (G.open_fluid t) (hShape t).upper (hLower t)).1
  have hFin : m F < ∞ := (measure_ne_top_of_subset hF measure_ball_lt_top.ne).lt_top
  have : IsProbabilityMeasure ν := normalizeOn_isProbabilityMeasure m F hPos hFin
  by_cases hδ₁ : δ ≤ 1
  · let u := ((1+η)*δ)/R
    have hu : 0 < u := by dsimp [u]; positivity
    have huR : u*R = (1+η)*δ := div_mul_cancel₀ _ hR.ne'
    have huδ : u ≤ δ := by
      apply (div_le_iff₀ hR).mpr
      dsimp [R]
      have hnn : (1:ℝ) ≤ ((n+1):ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      calc
        (1+η)*δ = δ*1*(1+η) := by ring
        _ ≤ δ*(((n+1):ℝ)+2)*(1+η) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnn hδ.le) (by linarith)
        _ = _ := mul_assoc _ _ _
    have hu₁ : u < 1 := by
      apply (div_lt_one hR).mpr
      dsimp [R]
      have hc : (1:ℝ) < ((n+1):ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact (mul_le_of_le_one_right (by linarith : 0 ≤ 1+η) hδ₁).trans_lt
        (by simpa only [one_mul] using mul_lt_mul_of_pos_right hc (show 0 < 1+η by linarith))
    let Q (j : J) := entryTube (pyramidWallEdge o 1 j.1 j.2) ((1+η)*δ) ∩ ball o R
    have hCover : E ∩ F ⊆ ⋃ j, Q j := by
      intro z hz
      obtain ⟨j,hj⟩ := exists_facetGap_le_resetWall_initialRoot z
      obtain ⟨s,hs⟩ := thin_pyramid_wall_tube hη (hThin hz.2) j (hj.trans_lt hz.1)
      exact mem_iUnion.mpr ⟨(j,s),hs,hF hz.2⟩
    have hOuter : m.real (ball o (2*R)) ≤ (U:ℝ) := ENNReal.toReal_mono ENNReal.coe_ne_top
      (hU (G.open_fluid t) (hShape t).upper (hLower t) o le_rfl)
    have hOne (j : J) : m.real (Q j) ≤ A * δ^γ * (U:ℝ) := by
      have hhit := hTube (G.open_fluid t) (hShape t) (pyramidWallDirection j.1)
        (pyramidWallDirection_codim j.1) (pyramidWallOrigin o 1 j.1 j.2) o R hR u hu hu₁
      have hQ : m.real (Q j) ≤ A*u^γ*m.real (ball o (2*R)) := by
        simpa only [Q, pyramidWallEdge, huR] using hhit
      exact hQ.trans (by gcongr)
    have hSum : m.real (E ∩ F) ≤ (Fintype.card J : ℝ) * (A * δ^γ * (U:ℝ)) := by
      have hUnion : (⋃ j, Q j) ⊆ ball o R := iUnion_subset fun _ => inter_subset_right
      exact (measureReal_mono hCover (measure_ne_top_of_subset hUnion measure_ball_lt_top.ne)).trans
        ((measureReal_iUnion_fintype_le _).trans (by
          simpa using Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hOne j)))
    have hMass' : (L:ℝ) ≤ m.real F := ENNReal.toReal_mono hFin.ne hMass
    have hL₀ : 0 < (L:ℝ) := by exact_mod_cast hL
    have hDiv : ν.real E = m.real (E ∩ F) / m.real F := by
      change (normalizeOn m F).real E = _
      rw [normalizeOn, measureReal_ennreal_smul_apply, ENNReal.toReal_inv,
        measureReal_restrict_apply hE, inv_mul_eq_div]
      rfl
    rw [hDiv]
    calc
      _ ≤ ((Fintype.card J : ℝ) * (A * δ^γ * (U:ℝ))) / L := by
        exact (div_le_div_of_nonneg_right hSum (hL₀.le.trans hMass')).trans
          (div_le_div_of_nonneg_left (by positivity) hL₀ hMass')
      _ = ((Fintype.card J : ℝ) * A * U / L) * δ^γ := by ring
      _ ≤ C * δ^γ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hδ.le _)
  · have hpow : 1 ≤ δ^γ := Real.one_le_rpow (le_of_not_ge hδ₁) hγ.le
    exact measureReal_le_one.trans (by
      simpa only [one_mul] using mul_le_mul (le_max_left _ _) hpow zero_le_one
        (zero_le_one.trans (le_max_left _ _)))

/-- The ambient distance to the sloped support wall dominates the base
wall distance on the retained thin frontier, with the same explicit
factor used by the local return comparison. -/
theorem unitRoot_ambient_margin_ge_wall {η b : ℝ} (hb : 0 ≤ b) (hηb : η < b)
    {z : Ambient ((n+1)+1)}
    (hThin : |z (Fin.last (n+1))| ≤ η * resetWall (frameUnitOpenCube (n+1)) z) :
    ((b-η)/(1+b))*resetWall (frameUnitOpenCube (n+1)) z ≤
      infDist z (resetDoublePyramid (frameUnitOpenCube (n+1)) b)ᶜ := by
  let Q := frameUnitOpenCube (n+1)
  have hOut : (resetDoublePyramid Q b)ᶜ.Nonempty := by
    refine ⟨0, fun hz => ?_⟩
    have hZero : resetWall Q (0 : Ambient ((n+1)+1)) = 0 := by
      apply infDist_zero_of_mem
      intro hx
      have h0 := (hx (0 : Fin (n+1))).1
      simp [dropLast] at h0
    have h' : |(0 : Ambient ((n+1)+1)) (Fin.last (n+1))| < b * resetWall Q 0 := hz
    rw [hZero, mul_zero] at h'
    exact (abs_nonneg _).not_gt h'
  apply (Metric.le_infDist hOut).2
  intro y hy
  by_contra! hh
  apply hy
  apply resetDoublePyramid_ball_of_thin Q hb hηb hThin
  change dist y z < _
  rwa [dist_comm]

/-- The actual normalized root has a uniform power tail for small
ambient distance to the complement of the open support aperture. -/
theorem UnitRootGeometry.uniform_initialRoot_ambient_margin
    {η b K M τ : ℝ} (h : G.UnitRootGeometry η) (hη : 0 ≤ η) (hηb : η < b)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hShape : ∀ t, OutwardPhaseModels (n+1) K M τ (G.fluid t)) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ t δ, 0 < δ →
      (normalizeOn (planarEntranceMeasure (G.open_fluid t))
          (frameCylinder (initialRootBox (n+1)))).real
        {z | infDist z (resetDoublePyramid (frameUnitOpenCube (n+1)) b)ᶜ < δ} ≤ C * δ^γ := by
  obtain ⟨A,γ,hA,hγ,hStrip⟩ := h.uniform_initialRoot_wallStrip G hη hηb hK hM hτ hτK hShape
  let κ := (b-η)/(1+b)
  have hb := hη.trans_lt hηb
  have hκ : 0 < κ := by dsimp [κ]; positivity
  refine ⟨A/κ^γ, γ, by positivity, hγ, fun t δ hδ => ?_⟩
  let m := planarEntranceMeasure (G.open_fluid t)
  let B := frameCylinder (initialRootBox (n+1))
  let R := resetDoublePyramid (frameUnitOpenCube (n+1)) b
  let F := doublePyramidRoot (G.fluid t) (attenuationUnitCenter (n+1)) 1 b
  let ν := normalizeOn m B
  let E := {z | infDist z Rᶜ < δ}
  have hNorm : ν = normalizeOn m F := h.normalizeOn_initialRoot_eq_return G hη hηb t
  obtain ⟨hPos,hFin⟩ := initialRoot_planar_flux_pos_finite hK hM hτ hτK (G.open_fluid t) (hShape t)
  have : IsProbabilityMeasure ν := normalizeOn_isProbabilityMeasure _ _ hPos hFin
  have hSupport : ∀ᵐ z ∂ν, z ∈ F := by
    rw [hNorm]
    exact Measure.ae_smul_measure (ae_restrict_mem (measurableSet_doublePyramidRoot _ _ _ _)) _
  have hSub : E ∩ F ⊆ {z | resetWall (frameUnitOpenCube (n+1)) z < δ/κ} := by
    intro z hz
    have hThin := h.frontier_wall_thin G hη t hz.2.1
    have hGap := unitRoot_ambient_margin_ge_wall hb.le hηb hThin
    apply (lt_div_iff₀ hκ).2
    rw [mul_comm]
    exact hGap.trans_lt hz.1
  calc
    ν.real E = ν.real (E ∩ F) :=
      measureReal_congr (hSupport.mono fun _ hz => ⟨fun he => ⟨he,hz⟩, And.left⟩)
    _ ≤ ν.real {z | resetWall (frameUnitOpenCube (n+1)) z < δ/κ} := measureReal_mono hSub
    _ ≤ A * (δ/κ)^γ := hStrip t (δ/κ) (div_pos hδ hκ)
    _ = (A/κ^γ)*δ^γ := by rw [Real.div_rpow hδ.le hκ.le]; ring

/-- Distance to a transformed set scales exactly with physical word
width. This applies to the complement as well as the aperture itself. -/
theorem wordSimilarity_infDist_image (t : X) (w : List I) (hw : 0 < G.siteWidth t w)
    (z : Ambient ((n+1)+1)) (S : Set (Ambient ((n+1)+1))) :
    let e := G.wordSimilarity t w hw
    infDist (e z) (e '' S) = G.siteWidth t w * infDist z S := by
  intro e
  simp only [infDist_eq_iInf, Real.mul_iInf_of_nonneg hw.le]
  have he (y : Ambient ((n+1)+1)) : dist (e z) (e y) = G.siteWidth t w * dist z y := by
    change dist (G.wordSimilarity t w hw z) (G.wordSimilarity t w hw y) = _
    rw [G.wordSimilarity_apply, G.wordSimilarity_apply, G.wordMap_dist]
  let E : S ≃ (e '' S) := e.toEquiv.image S
  calc
    (⨅ y : (e '' S), dist (e z) (y : Ambient ((n+1)+1))) = ⨅ y : S, dist (e z) (e y) :=
      (E.iInf_comp (g := fun y : (e '' S) => dist (e z) (y : Ambient ((n+1)+1)))).symm
    _ = ⨅ y : S, G.siteWidth t w * dist z y := by simp_rw [he]

set_option maxHeartbeats 1000000 in
/-- The true conditional measure in a positive word aperture, pulled
back by the physical similarity, satisfies the same return comparison
as the encoded future. The estimate is uniform over words and parameters. -/
theorem UnitRootGeometry.uniform_wordAperture_flux_power
    {η b K M τ : ℝ} (h : G.UnitRootGeometry η) (hη : 0 ≤ η) (hηb : η < b)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hShape : ∀ t, OutwardPhaseModels (n+1) K M τ (G.fluid t)) :
    let R := resetDoublePyramid (frameUnitOpenCube (n+1)) b
    let μ (t : X) := normalizeOn (planarEntranceMeasure (G.open_fluid t))
      (frameCylinder (initialRootBox (n+1)))
    (∀ t i, 0 < G.ratio t i → G.wordMap t [i] '' R ⊆ R) →
    (∀ t i j, i ≠ j → 0 < G.ratio t i → 0 < G.ratio t j →
      Disjoint (G.wordMap t [i] '' R) (G.wordMap t [j] '' R)) →
    (∀ t i, 0 < G.ratio t i → ∀ x ∈ R,
      G.wordMap t [i] x ∈ G.base ∪ G.piece t [] ↔ x ∈ G.base) →
    ∃ C θ : ℝ, 0 ≤ C ∧ 0 < θ ∧ θ < 1 ∧ ∀ t w (hw : 0 < G.siteWidth t w),
      let e := G.wordSimilarity t w hw
      let wordLaw := (normalizeOn (μ t) (G.wordAperture t R w)).map e.symm
      MeasurePowerBound wordLaw (μ t) C θ ∧ MeasurePowerBound (μ t) wordLaw C θ := by
  intro R μ hChild hSibling hFlat
  let o := attenuationUnitCenter (n+1)
  have hb := hη.trans_lt hηb
  have hR : R = rootDoublePyramid o 1 b := initialUnit_resetDoublePyramid_eq_rootDoublePyramid hb
  have hRB : R ⊆ frameCylinder (initialRootBox (n+1)) := by
    have hh := resetDoublePyramid_subset_resetWallCylinder (frameUnitOpenCube (n+1))
      (IsometryEquiv.refl _) b
    change id '' R ⊆ resetWallCylinder (frameUnitOpenCube (n+1)) (IsometryEquiv.refl _) at hh
    rwa [image_id, ← attenuationRootCylinder_eq_resetWallCylinder] at hh
  obtain ⟨C,θ,hC,hθ,hθ₁,hCmp⟩ := uniform_phase_aperture_power_comparison_similarity
    (n+1) (Nat.succ_pos n) hK hM hτ hτK hη hηb (show 0 < (1/2:ℝ) by norm_num)
  refine ⟨C,θ,hC,hθ,hθ₁,fun t w hw => ?_⟩
  intro e wordLaw
  let D := G.fluid t
  let m := planarEntranceMeasure (G.open_fluid t)
  let W := G.wordAperture t R w
  let F := chartDoublePyramidRoot D e o b
  let B := doublePyramidRoot D o 1 b
  have hNorm : μ t = normalizeOn m B := h.normalizeOn_initialRoot_eq_return G hη hηb t
  have hCap : G.piece t [] ⊆ R := by
    intro z hz
    have h' : |z (Fin.last (n+1))| < η * resetWall (frameUnitOpenCube (n+1)) z :=
      h.frozen_inside t hz
    have hWall := pos_of_mul_pos_right ((abs_nonneg _).trans_lt h') hη
    exact h'.trans (mul_lt_mul_of_pos_right hηb hWall)
  have hCell : F = frontier D ∩ W := by
    rw [show W = e '' R from G.wordAperture_eq_image t R w hw, hR]
    rfl
  have hSub : F ⊆ B := by
    rw [hCell]
    exact inter_subset_inter_right _ ((G.wordAperture_subset t R (hChild t) w).trans hR.le)
  have hBSub : B ⊆ frameCylinder (initialRootBox (n+1)) :=
    inter_subset_right.trans (hR ▸ hRB)
  have hFMeas : MeasurableSet F := isClosed_frontier.measurableSet.inter
    (e.isOpenMap _ (isOpen_rootDoublePyramid o 1 b)).measurableSet
  obtain ⟨_,hFin⟩ := initialRoot_planar_flux_pos_finite hK hM hτ hτK (G.open_fluid t) (hShape t)
  have hFront := planarEntranceMeasure_ae_frontier (G.open_fluid t) (hShape t).upper
    (fun y hy => G.lower_height_of_planar_base h.base h.mounted t hy)
  have hFront' : ∀ᵐ z ∂normalizeOn m B, z ∈ frontier D :=
    Measure.ae_smul_measure (hFront.filter_mono ae_restrict_le) _
  have hCellAE : W =ᵐ[normalizeOn m B] F := by
    rw [hCell]
    exact hFront'.mono fun _ hz => ⟨fun hy => ⟨hz,hy⟩, And.right⟩
  have hCond : normalizeOn (μ t) W = normalizeOn m F := by
    rw [hNorm]
    exact normalizeOn_cell_eq_aperture_of_ae (measurableSet_doublePyramidRoot _ _ _ _)
      hFMeas (measure_ne_top_of_subset hBSub hFin.ne) hSub hCellAE
  have hAgree := G.fluid_word_agrees_of_first_generation t R hCap (hChild t)
    (hSibling t) (hFlat t) w hw
  have hThin := h.thin_center_for_return G hη hηb t
  change MeasurePowerBound ((normalizeOn (μ t) W).map e.symm) (μ t) C θ ∧
    MeasurePowerBound (μ t) ((normalizeOn (μ t) W).map e.symm) C θ
  rw [hCond, hNorm]
  exact hCmp (G.open_fluid t) (G.open_fluid t) (hShape t) (hShape t)
    o (G.wordMap t w 0) hw (G.wordTurn w) (hR ▸ hAgree) hThin.1 hThin.2

set_option maxHeartbeats 1500000 in
/-- At every positive or dormant physical word, the flux within a
fractional distance `δ` of its aperture wall is at most a uniform
power of `δ` times that word's root mass. -/
theorem UnitRootGeometry.uniform_wordAperture_ambient_margin
    {η b K M τ : ℝ} (h : G.UnitRootGeometry η) (hη : 0 ≤ η) (hηb : η < b)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hShape : ∀ t, OutwardPhaseModels (n+1) K M τ (G.fluid t)) :
    let R := resetDoublePyramid (frameUnitOpenCube (n+1)) b
    let μ (t : X) := normalizeOn (planarEntranceMeasure (G.open_fluid t))
      (frameCylinder (initialRootBox (n+1)))
    (∀ t i, 0 < G.ratio t i → G.wordMap t [i] '' R ⊆ R) →
    (∀ t i j, i ≠ j → 0 < G.ratio t i → 0 < G.ratio t j →
      Disjoint (G.wordMap t [i] '' R) (G.wordMap t [j] '' R)) →
    (∀ t i, 0 < G.ratio t i → ∀ x ∈ R,
      G.wordMap t [i] x ∈ G.base ∪ G.piece t [] ↔ x ∈ G.base) →
    ∃ C γ : ℝ, 1 ≤ C ∧ 0 < γ ∧ ∀ t w δ, 0 < δ →
      let W := G.wordAperture t R w
      μ t ({z | infDist z Wᶜ < δ * G.siteWidth t w} ∩ W) ≤
        ENNReal.ofReal (C * δ^γ) * μ t W := by
  intro R μ hChild hSibling hFlat
  obtain ⟨A,γ,hA,hγ,hRoot⟩ := h.uniform_initialRoot_ambient_margin G hη hηb
    hK hM hτ hτK hShape
  obtain ⟨B,θ,hB,hθ,_,hPower⟩ := h.uniform_wordAperture_flux_power G hη hηb
    hK hM hτ hτK hShape hChild hSibling hFlat
  let C := max 1 (B*A^θ)
  refine ⟨C,γ*θ,le_max_left _ _,mul_pos hγ hθ,fun t w δ hδ => ?_⟩
  intro W
  let L := {z | infDist z Wᶜ < δ * G.siteWidth t w} ∩ W
  let E := {z | infDist z Rᶜ < δ}
  change μ t L ≤ ENNReal.ofReal (C * δ^(γ*θ)) * μ t W
  by_cases hMassW : μ t W = 0
  · rw [measure_mono_null inter_subset_right hMassW, hMassW, mul_zero]
  have hw : 0 < G.siteWidth t w := by
    by_contra hn
    rw [show W = ∅ by simp [W, wordAperture, hn], measure_empty] at hMassW
    exact hMassW rfl
  let e := G.wordSimilarity t w hw
  let condLaw := normalizeOn (μ t) W
  let wordLaw := condLaw.map e.symm
  obtain ⟨hPos,hFin⟩ := initialRoot_planar_flux_pos_finite hK hM hτ hτK (G.open_fluid t) (hShape t)
  have : IsProbabilityMeasure (μ t) := normalizeOn_isProbabilityMeasure _ _ hPos hFin
  have : IsProbabilityMeasure condLaw :=
    normalizeOn_isProbabilityMeasure _ _ (pos_iff_ne_zero.mpr hMassW) (measure_ne_top _ _).lt_top
  have : IsProbabilityMeasure wordLaw :=
    (Measure.isProbabilityMeasure_map_iff e.symm.measurable.aemeasurable).2 inferInstance
  have hE : MeasurableSet E := measurableSet_lt measurable_infDist measurable_const
  have hL : MeasurableSet L :=
    (measurableSet_lt measurable_infDist measurable_const).inter (G.isOpen_wordAperture t
      (isOpen_resetDoublePyramid _ _) w).measurableSet
  have heComp : e '' Rᶜ = Wᶜ := by
    rw [show W = e '' R from G.wordAperture_eq_image t R w hw]
    exact e.toEquiv.image_compl R
  have hSub : L ⊆ e.symm ⁻¹' E := by
    intro z hz
    have hEq := G.wordSimilarity_infDist_image t w hw (e.symm z) Rᶜ
    change infDist (e (e.symm z)) (e '' Rᶜ) = _ at hEq
    rw [e.apply_symm_apply, heComp] at hEq
    have h' := hz.1
    change infDist z Wᶜ < δ * G.siteWidth t w at h'
    rw [hEq, mul_comm δ] at h'
    exact lt_of_mul_lt_mul_left h' hw.le
  have hTail : wordLaw.real E ≤ C * δ^(γ*θ) := by
    have hp := (hPower t w hw).1 E hE
    have hRoot' : (μ t).real E ≤ A * δ^γ := hRoot t δ hδ
    calc
      _ ≤ B * ((μ t).real E)^θ := hp
      _ ≤ B * (A * δ^γ)^θ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow measureReal_nonneg hRoot' hθ.le) hB
      _ = (B*A^θ)*δ^(γ*θ) := by
        rw [Real.mul_rpow hA.le (Real.rpow_nonneg hδ.le _), ← Real.rpow_mul hδ.le]
        ring
      _ ≤ C * δ^(γ*θ) := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hδ.le _)
  have hTail' : wordLaw E ≤ ENNReal.ofReal (C * δ^(γ*θ)) := by
    rw [← ofReal_measureReal (measure_ne_top wordLaw E)]
    exact ENNReal.ofReal_le_ofReal hTail
  have hSmall : condLaw L ≤ ENNReal.ofReal (C * δ^(γ*θ)) := by
    rw [show wordLaw E = condLaw (e.symm ⁻¹' E) from Measure.map_apply e.symm.measurable hE] at hTail'
    exact (measure_mono hSub).trans hTail'
  have hRestore : condLaw L * μ t W = μ t L := by
    change ((μ t W)⁻¹ • (μ t).restrict W) L * μ t W = _
    rw [smul_apply, Measure.restrict_apply hL, smul_eq_mul,
      inter_eq_left.mpr inter_subset_right]
    rw [mul_right_comm, ENNReal.inv_mul_cancel hMassW (measure_ne_top _ _), one_mul]
  rw [← hRestore]
  exact mul_le_mul_left hSmall _

end ResetMotion

end
end ABG5
