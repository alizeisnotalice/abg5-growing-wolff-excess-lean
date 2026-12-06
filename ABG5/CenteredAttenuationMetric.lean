module

public import ABG5.CenteredAttenuationPrefix
public import ABG5.AttenuationMetricTrap

@[expose] public section

namespace ABG5

open Filter Function Harmonic MeasureTheory Metric Set
open scoped ENNReal Topology BigOperators InnerProductSpace

noncomputable section

namespace ResetMotion

variable {n : ℕ} {X I : Type*} [TopologicalSpace X] (G : ResetMotion ((n+1)+1) X I)

local notation "Q" => sweepUnitBase (n+1)
local notation "Root" => frameCylinder (centeredAttenuationRootBox (n+1))


private theorem centeredAperture_compl_nonempty (b : ℝ) :
    (resetDoublePyramid Q b)ᶜ.Nonempty := by
  obtain ⟨q,hq⟩ := sweepUnitBase_compl_nonempty (n := n)
  use planeEmbed q
  intro hz
  apply hq
  have h := centeredAperture_subset_root b hz
  rw [centeredAttenuationRootCylinder_eq] at h
  change Harmonic.dropLast (planeEmbed q) ∈ Q at h
  rwa [← horizontalLayer_zero, dropLast_horizontalLayer] at h

private theorem centeredRoot_flux_pos_finite (t : X) {K M τ : ℝ}
    (hShape : OutwardPhaseModels (n+1) K M τ (G.fluid t))
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2)) :
    0 < planarEntranceMeasure (G.open_fluid t) Root ∧ planarEntranceMeasure (G.open_fluid t) Root < ∞ := by
  obtain ⟨floor,hFloor⟩ := hShape.lower
  refine ⟨?_,frameCylinder_planarFlux_lt_top (G.open_fluid t) hShape.upper
    (H := -floor) (by simpa only [neg_neg] using hFloor) _⟩
  by_contra! hh
  have hn := le_antisymm hh bot_le
  have hh' := centeredRoot_planar_flux_pos (G.open_fluid t) hShape hK hM hτ hτK
  rw [measureReal_def,hn,ENNReal.toReal_zero] at hh'
  exact (lt_irrefl _ hh')

theorem uniform_centeredRoot_facetStrip
    {η b K M τ : ℝ} (hη : 0 ≤ η) (hηb : η < b) (hBase : G.base = upperHalfSpace (n+1))
    (hMounted : G.Mounted)
    (hThin : ∀ t, G.fluid t \ upperHalfSpace (n+1) ⊆ closedThinPyramid 0 1 η)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hShape : ∀ t, OutwardPhaseModels (n+1) K M τ (G.fluid t)) :
    ∃ C γ : ℝ, 1 ≤ C ∧ 0 < γ ∧ ∀ t δ, 0 < δ →
      (G.centeredRootMeasure t).real
        {z | ∃ j, pyramidWallGap (0 : Ambient ((n+1)+1)) 1 j z < δ} ≤ C * δ^γ := by
  let o : Ambient ((n+1)+1) := 0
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
    have ht := G.lower_height_of_planar_base hBase hMounted t hz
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
  let E := {z : Ambient ((n+1)+1) | ∃ j, pyramidWallGap o 1 j z < δ}
  let ν := normalizeOn m F
  have hE : MeasurableSet E := by
    have he : E = ⋃ j : Fin (n+1), {z | pyramidWallGap o 1 j z < δ} := by
      ext z
      simp [E]
    rw [he]
    exact MeasurableSet.iUnion fun j =>
      (isOpen_lt (continuous_const.sub (((PiLp.continuous_apply 2 _ j.castSucc).sub continuous_const).abs))
        continuous_const).measurableSet
  have hEq : G.centeredRootMeasure t = ν :=
    G.centeredRootMeasure_eq_return t hη hηb hBase (hThin t) (hShape t)
  change (G.centeredRootMeasure t).real E ≤ _
  rw [hEq]
  obtain ⟨hThin,x,hx,hGap⟩ := G.centeredThinCenter_for_return t hη hηb hBase (hThin t) (hShape t)
  have hF : F ⊆ ball o R := by
    simpa only [R, Nat.cast_succ, mul_one] using
      hThin.trans (closedThinPyramid_subset_ball (Nat.succ_pos n) one_pos hη)
  have hNormX : ‖x‖ ≤ R + ‖o‖ := by
    have hh := mem_ball.mp (hF hx)
    simpa only [o, dist_zero_right, norm_zero, add_zero] using hh.le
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
    let tubes (j : J) := entryTube (pyramidWallEdge o 1 j.1 j.2) ((1+η)*δ) ∩ ball o R
    have hCover : E ∩ F ⊆ ⋃ j, tubes j := by
      intro z hz
      obtain ⟨j,hj⟩ := hz.1
      obtain ⟨s,hs⟩ := thin_pyramid_wall_tube hη (hThin hz.2) j hj
      exact mem_iUnion.mpr ⟨(j,s),hs,hF hz.2⟩
    have hOuter : m.real (ball o (2*R)) ≤ (U:ℝ) := ENNReal.toReal_mono ENNReal.coe_ne_top
      (hU (G.open_fluid t) (hShape t).upper (hLower t) o le_rfl)
    have hOne (j : J) : m.real (tubes j) ≤ A * δ^γ * (U:ℝ) := by
      have hhit := hTube (G.open_fluid t) (hShape t) (pyramidWallDirection j.1)
        (pyramidWallDirection_codim j.1) (pyramidWallOrigin o 1 j.1 j.2) o R hR u hu hu₁
      have hQ : m.real (tubes j) ≤ A*u^γ*m.real (ball o (2*R)) := by
        simpa only [tubes, pyramidWallEdge, huR] using hhit
      exact hQ.trans (by gcongr)
    have hSum : m.real (E ∩ F) ≤ (Fintype.card J : ℝ) * (A * δ^γ * (U:ℝ)) := by
      have hUnion : (⋃ j, tubes j) ⊆ ball o R := iUnion_subset fun _ => inter_subset_right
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

set_option maxHeartbeats 1000000 in
/-- The true conditional measure in a positive word aperture, pulled
back by the physical similarity, satisfies the same return comparison
as the encoded future. The estimate is uniform over words and parameters. -/
theorem uniform_centeredWordAperture_flux_power
    {η b K M τ : ℝ} (hη : 0 ≤ η) (hηb : η < b) (hBase : G.base = upperHalfSpace (n+1))
    (hThin : ∀ t, G.fluid t \ upperHalfSpace (n+1) ⊆ closedThinPyramid 0 1 η)
    (hLayout : ∀ t, G.CenteredFirstGeneration t b η)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hShape : ∀ t, OutwardPhaseModels (n+1) K M τ (G.fluid t)) :
    let R := resetDoublePyramid Q b
    let μ := G.centeredRootMeasure
    ∃ C θ : ℝ, 0 ≤ C ∧ 0 < θ ∧ θ < 1 ∧ ∀ t w (hw : 0 < G.siteWidth t w),
      let e := G.wordSimilarity t w hw
      let wordLaw := (normalizeOn (μ t) (G.wordAperture t R w)).map e.symm
      MeasurePowerBound wordLaw (μ t) C θ ∧ MeasurePowerBound (μ t) wordLaw C θ := by
  intro R μ
  let o : Ambient ((n+1)+1) := 0
  have hb := hη.trans_lt hηb
  have hR : R = rootDoublePyramid o 1 b := centered_resetDoublePyramid_eq_rootDoublePyramid hb
  have hRB : R ⊆ Root := centeredAperture_subset_root b
  obtain ⟨C,θ,hC,hθ,hθ₁,hCmp⟩ := uniform_phase_aperture_power_comparison_similarity
    (n+1) (Nat.succ_pos n) hK hM hτ hτK hη hηb (show 0 < (1/2:ℝ) by norm_num)
  refine ⟨C,θ,hC,hθ,hθ₁,fun t w hw => ?_⟩
  intro e wordLaw
  let D := G.fluid t
  let m := planarEntranceMeasure (G.open_fluid t)
  let W := G.wordAperture t R w
  let F := chartDoublePyramidRoot D e o b
  let B := doublePyramidRoot D o 1 b
  have hNorm : μ t = normalizeOn m B := G.centeredRootMeasure_eq_return t hη hηb hBase (hThin t) (hShape t)
  have hChild := (hLayout t).wordMap_subset G
  have hCell : F = frontier D ∩ W := by
    rw [show W = e '' R from G.wordAperture_eq_image t R w hw, hR]
    rfl
  have hSub : F ⊆ B := by
    rw [hCell]
    exact inter_subset_inter_right _ ((G.wordAperture_subset t R hChild w).trans hR.le)
  have hBSub : B ⊆ Root :=
    inter_subset_right.trans (hR ▸ hRB)
  have hFMeas : MeasurableSet F := isClosed_frontier.measurableSet.inter
    (e.isOpenMap _ (isOpen_rootDoublePyramid o 1 b)).measurableSet
  obtain ⟨floor,hFloor⟩ := (hShape t).lower
  have hFin : m Root < ∞ := frameCylinder_planarFlux_lt_top (G.open_fluid t) (hShape t).upper
    (H := -floor) (by simpa only [neg_neg] using hFloor) _
  have hFront := planarEntranceMeasure_ae_frontier (G.open_fluid t) (hShape t).upper hFloor
  have hFront' : ∀ᵐ z ∂normalizeOn m B, z ∈ frontier D :=
    Measure.ae_smul_measure (hFront.filter_mono ae_restrict_le) _
  have hCellAE : W =ᵐ[normalizeOn m B] F := by
    rw [hCell]
    exact hFront'.mono fun _ hz => ⟨fun hy => ⟨hz,hy⟩, And.right⟩
  have hCond : normalizeOn (μ t) W = normalizeOn m F := by
    rw [hNorm]
    exact normalizeOn_cell_eq_aperture_of_ae (measurableSet_doublePyramidRoot _ _ _ _)
      hFMeas (measure_ne_top_of_subset hBSub hFin.ne) hSub hCellAE
  have hAgree := G.fluid_word_agrees_of_first_generation t R ((hLayout t).cap_subset G) hChild
    ((hLayout t).wordMap_disjoint G) ((hLayout t).wordMap_flat G) w hw
  have hThin := G.centeredThinCenter_for_return t hη hηb hBase (hThin t) (hShape t)
  change MeasurePowerBound ((normalizeOn (μ t) W).map e.symm) (μ t) C θ ∧
    MeasurePowerBound (μ t) ((normalizeOn (μ t) W).map e.symm) C θ
  rw [hCond, hNorm]
  exact hCmp (G.open_fluid t) (G.open_fluid t) (hShape t) (hShape t)
    o (G.wordMap t w 0) hw (G.wordTurn w) (hR ▸ hAgree) hThin.1 hThin.2


/-- Ambient clearance of the centered aperture has a uniform power tail
under the original root normalization. -/
theorem uniform_centeredRoot_ambient_margin {η b K M τ : ℝ}
    (hη : 0 ≤ η) (hηb : η < b) (hBase : G.base = upperHalfSpace (n+1))
    (hMounted : G.Mounted)
    (hThin : ∀ t, G.fluid t \ upperHalfSpace (n+1) ⊆ closedThinPyramid 0 1 η)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hShape : ∀ t, OutwardPhaseModels (n+1) K M τ (G.fluid t)) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ t δ, 0 < δ →
      (G.centeredRootMeasure t).real {z | infDist z (resetDoublePyramid Q b)ᶜ < δ} ≤ C*δ^γ := by
  obtain ⟨B,γ,hB,hγ,hStrip⟩ := G.uniform_centeredRoot_facetStrip hη hηb hBase hMounted hThin
    hK hM hτ hτK hShape
  let c := (b-η)/(1+b)
  have hb := hη.trans_lt hηb
  have hc : 0 < c := div_pos (sub_pos.mpr hηb) (by positivity)
  let R := resetDoublePyramid Q b
  have hE : Rᶜ.Nonempty := centeredAperture_compl_nonempty b
  refine ⟨B*(c⁻¹)^γ,γ,by positivity,hγ,fun t δ hδ => ?_⟩
  let F := doublePyramidRoot (G.fluid t) 0 1 b
  let μ := G.centeredRootMeasure t
  let E := {z : Ambient ((n+1)+1) | infDist z Rᶜ < δ}
  let S := {z : Ambient ((n+1)+1) | ∃ j, pyramidWallGap 0 1 j z < δ/c}
  have hEq : μ = normalizeOn (planarEntranceMeasure (G.open_fluid t)) F :=
    G.centeredRootMeasure_eq_return t hη hηb hBase (hThin t) (hShape t)
  have hFMeas : MeasurableSet F := measurableSet_doublePyramidRoot _ _ _ _
  have hSupport : ∀ᵐ z ∂μ, z ∈ F := by
    rw [hEq]
    exact Measure.ae_smul_measure (ae_restrict_mem hFMeas) _
  obtain ⟨hGeom,-⟩ := G.centeredThinCenter_for_return t hη hηb hBase (hThin t) (hShape t)
  have hES : E ≤ᵐ[μ] S := by
    filter_upwards [hSupport] with z hzF hzE
    by_contra hn
    have hGap (i : Fin (n+1)) : δ/c ≤ pyramidWallGap 0 1 i z :=
      le_of_not_gt (fun hi => hn ⟨i,hi⟩)
    have hBall := ball_subset_rootDoublePyramid_of_clearance hη hηb (hGeom hzF) hGap
    have hδEq : c*(δ/c) = δ := by field_simp
    rw [show (b-η)/(1+b)*(δ/c) = δ from hδEq, ← centered_resetDoublePyramid_eq_rootDoublePyramid hb] at hBall
    have hBound : δ ≤ infDist z Rᶜ := by
      apply (le_infDist hE).2
      intro y hy
      by_contra! hDist
      exact hy (hBall (by rwa [mem_ball,dist_comm]))
    exact hBound.not_gt hzE
  obtain ⟨hPos,hFin⟩ := G.centeredRoot_flux_pos_finite t (hShape t) hK hM hτ hτK
  have : IsProbabilityMeasure μ := normalizeOn_isProbabilityMeasure _ _ hPos hFin
  calc
    μ.real E ≤ μ.real S := ENNReal.toReal_mono (measure_ne_top μ S) (measure_mono_ae hES)
    _ ≤ B * (δ/c)^γ := hStrip t (δ/c) (div_pos hδ hc)
    _ = (B * (c⁻¹)^γ)*δ^γ := by rw [div_eq_mul_inv, Real.mul_rpow hδ.le (inv_nonneg.mpr hc.le)]; ring

set_option maxHeartbeats 1500000 in
/-- At every positive or dormant physical word, the flux within a
fractional distance `δ` of its aperture wall is at most a uniform
power of `δ` times that word's root mass. -/
theorem uniform_centeredWordAperture_ambient_margin
    {η b K M τ : ℝ} (hη : 0 ≤ η) (hηb : η < b) (hBase : G.base = upperHalfSpace (n+1))
    (hMounted : G.Mounted)
    (hThin : ∀ t, G.fluid t \ upperHalfSpace (n+1) ⊆ closedThinPyramid 0 1 η)
    (hLayout : ∀ t, G.CenteredFirstGeneration t b η)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hShape : ∀ t, OutwardPhaseModels (n+1) K M τ (G.fluid t)) :
    let R := resetDoublePyramid Q b
    let μ := G.centeredRootMeasure
    ∃ C γ : ℝ, 1 ≤ C ∧ 0 < γ ∧ ∀ t w δ, 0 < δ →
      let W := G.wordAperture t R w
      μ t ({z | infDist z Wᶜ < δ * G.siteWidth t w} ∩ W) ≤
        ENNReal.ofReal (C * δ^γ) * μ t W := by
  intro R μ
  obtain ⟨A,γ,hA,hγ,hRoot⟩ := G.uniform_centeredRoot_ambient_margin hη hηb hBase hMounted hThin
    hK hM hτ hτK hShape
  obtain ⟨B,θ,hB,hθ,_,hPower⟩ := G.uniform_centeredWordAperture_flux_power hη hηb hBase hThin hLayout
    hK hM hτ hτK hShape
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
  obtain ⟨hPos,hFin⟩ := G.centeredRoot_flux_pos_finite t (hShape t) hK hM hτ hτK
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
        rw [Real.mul_rpow hA (Real.rpow_nonneg hδ.le _), ← Real.rpow_mul hδ.le]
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

variable [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I]

set_option maxHeartbeats 2500000 in
/-- Uniform physical phase data and first-generation geometry provide
metric coding and a ball trap for the actual normalized root law. The
proof uses open word cells, whose cylinder masses equal those of the
frontier cells. No lower bound on individual nonzero widths is needed. -/
theorem exists_centeredPhysical_metricTrap
    {η b K M τ : ℝ} (hη : 0 ≤ η) (hηb : η < b) (hBase : G.base = upperHalfSpace (n+1))
    (hMounted : G.Mounted)
    (hThin : ∀ t, G.fluid t \ upperHalfSpace (n+1) ⊆ closedThinPyramid 0 1 η)
    (hLayout : ∀ t, G.CenteredFirstGeneration t b η)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hShape : ∀ t, OutwardPhaseModels (n+1) K M τ (G.fluid t)) (a₀ : I)
    (root : X → ProbabilityMeasure (ℕ → I)) :
    let R := resetDoublePyramid Q b
    let μ := G.centeredRootMeasure
    (∀ t m, ∀ᵐ z ∂μ t, ∃ w : Fin m → I, z ∈ G.wordBoundaryCell t R (List.ofFn w)) →
    (∀ t m (w : Fin m → I), (root t : Measure (ℕ → I)) (addressCylinder w) =
      μ t (G.wordBoundaryCell t R (List.ofFn w))) →
    ∀ t, ∃ metric : AddressMetricCoding (root t : Measure (ℕ → I)) (μ t),
      (∀ m w, metric.cell m w = G.wordAperture t R (List.ofFn w)) ∧
      Nonempty (AddressBallTrap metric (G.ratio t)) := by
  intro R μ hCover hLaw t
  have hb := hη.trans_lt hηb
  have hROpen : IsOpen R := isOpen_resetDoublePyramid _ _
  have hRne : Rᶜ.Nonempty := centeredAperture_compl_nonempty b
  obtain ⟨d,hD,hDiam⟩ := centeredAperture_bounded (n := n) hb
  let C := G.nestedWordApertureCells t hROpen hD hDiam ((hLayout t).wordMap_subset G) ((hLayout t).wordMap_disjoint G) (hCover t)
  have hCell (m : ℕ) (w : Fin m → I) :
      C.cell m w = G.wordAperture t R (List.ofFn w) := rfl
  obtain ⟨hPos,hFin⟩ := G.centeredRoot_flux_pos_finite t (hShape t) hK hM hτ hτK
  have : IsProbabilityMeasure (μ t) := normalizeOn_isProbabilityMeasure _ _ hPos hFin
  have : IsProbabilityMeasure (C.addressLaw a₀) := C.addressLaw_isProbabilityMeasure a₀
  have hFront := planarEntranceMeasure_ae_frontier (G.open_fluid t) (hShape t).upper
    (fun y hy => G.lower_height_of_planar_base hBase hMounted t hy)
  have hRootEq : (root t : Measure (ℕ → I)) = C.addressLaw a₀ := by
    apply addressLaw_eq_of_cylinder_eq
    intro m w
    rw [hLaw, C.addressLaw_cylinder_eq_cell, hCell]
    exact G.normalizeOn_wordBoundaryCell_eq_aperture t _ R hFront (List.ofFn w)
  obtain ⟨A,γ,hA,hγ,hStrip⟩ := G.uniform_centeredWordAperture_ambient_margin hη hηb hBase hMounted hThin hLayout
    hK hM hτ hτK hShape
  have hDisjoint (m : ℕ) : Pairwise (Disjoint on fun w : Fin m → I =>
      G.wordAperture t R (List.ofFn w)) := C.disjoint_cells m
  let gap := G.wordApertureGap t R
  have hClear (m : ℕ) (w : Fin m → I) (z) (hz : z ∈ C.cell m w) :
      G.siteWidth t (List.ofFn w) * gap m z ≤ infDist z (C.cell m w)ᶜ := by
    rw [hCell] at hz ⊢
    have hw := G.siteWidth_pos_of_mem_wordAperture t _ hz
    rw [show gap m z = _ from G.wordApertureGap_eq_on_cell t (hDisjoint m) w hz]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hw.le).trans_eq
      (mul_div_cancel₀ _ hw.ne')
  have hExp (m : ℕ) (w : Fin m → I) (a : ℝ) (ha : 0 ≤ a) :
      μ t ({z | gap m z < Real.exp (-a)} ∩ C.cell m w) ≤
        ENNReal.ofReal (A * Real.exp (-γ*a)) * μ t (C.cell m w) := by
    rw [hCell]
    let W := G.wordAperture t R (List.ofFn w)
    change μ t ({z | gap m z < Real.exp (-a)} ∩ W) ≤
      ENNReal.ofReal (A * Real.exp (-γ*a)) * μ t W
    have hSubset : {z | gap m z < Real.exp (-a)} ∩ W ⊆
        {z | infDist z Wᶜ < Real.exp (-a) * G.siteWidth t (List.ofFn w)} ∩ W := by
      intro z hz
      refine ⟨?_,hz.2⟩
      have hW := G.siteWidth_pos_of_mem_wordAperture t _ hz.2
      have hz' := hz.1
      change gap m z < Real.exp (-a) at hz'
      rw [show gap m z = _ from G.wordApertureGap_eq_on_cell t (hDisjoint m) w hz.2] at hz'
      have hexp : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
      exact (div_lt_iff₀ hW).1 ((min_lt_iff.mp hz').resolve_left (not_lt.mpr hexp))
    have hBound := hStrip t (List.ofFn w) (Real.exp (-a)) (Real.exp_pos _)
    have hEq : (Real.exp (-a)) ^ γ = Real.exp (-γ*a) := by rw [← Real.exp_mul]; ring_nf
    exact (measure_mono hSubset).trans (by rwa [hEq] at hBound)
  rw [hRootEq]
  refine ⟨C.toAddressMetricCoding a₀ 0, hCell, ⟨?_⟩⟩
  exact G.addressBallTrap_of_open_word_gaps t hD hDiam C hCell a₀ 0 gap
    (G.measurable_wordApertureGap t hROpen)
    (fun m z => G.wordApertureGap_bounds t hROpen hRne (hDisjoint m) z)
    hClear hA hγ hExp


end ResetMotion

end

end ABG5
