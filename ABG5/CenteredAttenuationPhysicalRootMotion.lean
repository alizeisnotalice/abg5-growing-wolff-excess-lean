module

public import ABG5.CenteredAttenuationWordWall

@[expose] public section

namespace ABG5

open Filter Harmonic MeasureTheory Metric Set
open scoped ENNReal Pointwise Topology

noncomputable section

variable {n : ℕ}

/-- The physical root cylinder in the centered coordinates of the marked
attenuation motion. -/
def centeredAttenuationRootBox (d : ℕ) : Box (Fin d) := ⟨fun _ => -(1/2), fun _ => 1⟩

theorem centeredAttenuationRootCylinder_eq (d : ℕ) :
    frameCylinder (centeredAttenuationRootBox d) = dropLast ⁻¹' sweepUnitBase d := by
  ext z
  constructor
  · intro hz i
    obtain ⟨hl, hu⟩ := hz i
    change -(1/2:ℝ) < z i.castSucc at hl
    change z i.castSucc < -(1/2:ℝ)+1 at hu
    change |z i.castSucc| < 1/2
    exact abs_lt.mpr ⟨hl, by linarith⟩
  · intro hz i
    obtain ⟨hl,hu⟩ := abs_lt.mp (hz i)
    change z i.castSucc < 1/2 at hu
    change -(1/2:ℝ) < z i.castSucc ∧ z i.castSucc < -(1/2:ℝ)+1
    exact ⟨hl, by linarith⟩

def centeredAttenuationClosedProjection (d : ℕ) : Set (Ambient d) :=
  WithLp.toLp 2 '' Set.pi univ (fun _ : Fin d => Icc (-(1/2):ℝ) (1/2))

theorem isCompact_centeredAttenuationClosedProjection (d : ℕ) :
    IsCompact (centeredAttenuationClosedProjection d) :=
  (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)

private theorem mem_centeredAttenuationClosedProjection {d : ℕ} {z : Ambient (d+1)}
    (hz : z ∈ frameCylinder (centeredAttenuationRootBox d)) :
    dropLast z ∈ centeredAttenuationClosedProjection d := by
  have hs : dropLast z ∈ sweepUnitBase d := by rwa [centeredAttenuationRootCylinder_eq] at hz
  exact ⟨(dropLast z).ofLp, fun i _ => abs_le.mp (hs i).le, WithLp.toLp_ofLp 2 _⟩

private theorem centered_root_edge_cover {D : Set (Ambient ((n+1)+1))} {η : ℝ}
    (hThin : ∀ z ∈ frontier D, |z (Fin.last (n+1))| ≤ η*resetWall (sweepUnitBase (n+1)) z) :
    frontier (frameCylinder (centeredAttenuationRootBox (n+1))) ∩ frontier D ⊆
      ⋃ j : Fin (n+1) × Bool, pyramidWallEdge 0 1 j.1 j.2 := by
  intro z hz
  let B := frameCylinder (centeredAttenuationRootBox (n+1))
  have hNot : z ∉ B := by
    have h := hz.1
    rw [frontier, (isOpen_frameCylinder _).interior_eq] at h
    exact h.2
  have hProj : dropLast z ∉ sweepUnitBase (n+1) := by
    change z ∉ dropLast ⁻¹' sweepUnitBase (n+1)
    rwa [← centeredAttenuationRootCylinder_eq]
  have hWall : resetWall (sweepUnitBase (n+1)) z = 0 := infDist_zero_of_mem hProj
  have hAbs := hThin z hz.2
  rw [hWall, mul_zero, abs_nonpos_iff] at hAbs
  have hBound (i : Fin (n+1)) : |z i.castSucc| ≤ 1/2 := by
    change z ∈ {y : Ambient ((n+1)+1) | |y i.castSucc| ≤ 1/2}
    refine closure_minimal (s := B) ?_ ?_ (frontier_subset_closure hz.1)
    · intro y hy
      have hp : dropLast y ∈ sweepUnitBase (n+1) := by
        change y ∈ frameCylinder (centeredAttenuationRootBox (n+1)) at hy
        rwa [centeredAttenuationRootCylinder_eq] at hy
      exact (hp i).le
    · exact isClosed_le (PiLp.continuous_apply 2 _ i.castSucc).abs continuous_const
  obtain ⟨i, hi⟩ : ∃ i : Fin (n+1), (1:ℝ)/2 ≤ |z i.castSucc| := by
    by_contra! hn
    exact hProj hn
  have he := (hBound i).antisymm hi
  by_cases hp : 0 ≤ z i.castSucc
  · refine mem_iUnion.mpr ⟨(i,true), ?_⟩
    rw [abs_of_nonneg hp] at he
    rw [mem_pyramidWallEdge_iff]
    simpa only [PiLp.zero_apply, ite_eq_left rfl, zero_add] using ⟨he,hAbs⟩
  · refine mem_iUnion.mpr ⟨(i,false), ?_⟩
    rw [abs_of_neg (lt_of_not_ge hp)] at he
    rw [mem_pyramidWallEdge_iff]
    simp [hAbs]
    linarith

theorem planarEntranceMeasure_centeredRoot_wall_null {D : Set (Ambient ((n+1)+1))}
    (hD : IsOpen D) {K M τ η : ℝ} (shape : OutwardPhaseModels (n+1) K M τ D)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hThin : ∀ z ∈ frontier D, |z (Fin.last (n+1))| ≤ η*resetWall (sweepUnitBase (n+1)) z) :
    planarEntranceMeasure hD (frontier (frameCylinder (centeredAttenuationRootBox (n+1)))) = 0 := by
  obtain ⟨floor,hFloor⟩ := shape.lower
  let S := frontier (frameCylinder (centeredAttenuationRootBox (n+1)))
  have hFront := planarEntranceMeasure_ae_frontier hD shape.upper hFloor
  change planarEntranceMeasure hD S = 0
  rw [show planarEntranceMeasure hD S = planarEntranceMeasure hD (S ∩ frontier D) from
    measure_congr (hFront.mono fun _ hz => ⟨fun h => ⟨h,hz⟩, And.left⟩)]
  exact measure_mono_null (centered_root_edge_cover hThin) (measure_iUnion_null fun j : Fin (n+1) × Bool =>
    planarEntranceMeasure_affine_codim_two_null hK hM hτ hτK hD shape _
      (pyramidWallDirection_codim j.1) (pyramidWallOrigin 0 1 j.1 j.2))

theorem centeredRoot_planar_flux_pos {D : Set (Ambient ((n+1)+1))} (hD : IsOpen D)
    {K M τ : ℝ} (shape : OutwardPhaseModels (n+1) K M τ D)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2)) :
    0 < (planarEntranceMeasure hD).real (frameCylinder (centeredAttenuationRootBox (n+1))) := by
  obtain ⟨floor,hFloor⟩ := shape.lower
  have hf : ∀ z ∈ D, -(-floor) ≤ planarHeight z := by simpa only [neg_neg] using hFloor
  obtain ⟨z,hz,hCenter⟩ := exists_frontier_on_frame_vertical hD shape.upper hFloor 0
  have hBall : ball z (1/4) ⊆ frameCylinder (centeredAttenuationRootBox (n+1)) := by
    rw [centeredAttenuationRootCylinder_eq]
    intro p hp i
    have hZ : z i.castSucc = 0 := by
      change (dropLast z) i = 0
      simp [hCenter]
    have hProj := (PiLp.dist_apply_le p z i.castSucc).trans_lt (show dist p z < 1/4 from hp)
    rw [Real.dist_eq, hZ, sub_zero] at hProj
    exact hProj.trans (by norm_num)
  obtain ⟨_,_,hDouble⟩ :=
    planarEntranceMeasure_doubling_of_bilateral_phase_models (n+1) hK hM hτ hτK
  have hp := ((hDouble hD shape.connected shape.upper hf shape.localModels z hz _ (by norm_num) :
    0 < planarEntranceMeasure hD (ball z (1/4)) ∧ _).1).trans_le (measure_mono hBall)
  exact ENNReal.toReal_pos hp.ne' (frameCylinder_planarFlux_lt_top hD shape.upper hf _).ne

namespace ResetMotion

variable {X I : Type*} [TopologicalSpace X] (G : ResetMotion ((n+1)+1) X I)
local notation "Q" => sweepUnitBase (n+1)
local notation "RootCylinder" => frameCylinder (centeredAttenuationRootBox (n+1))

def centeredPlanarMotionAlong {K M τ : ℝ}
    (hBase : G.base = upperHalfSpace (n+1)) (hMounted : G.Mounted)
    (hShape : ∀ x, OutwardPhaseModels (n+1) K M τ (G.fluid x))
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    {s : ℕ → X} {x : X} (hs : Tendsto s atTop (𝓝 x)) :
    PlanarMotionAlong (G.fluid ∘ s) (G.fluid x) := by
  have hM₀ : 1 ≤ M := by nlinarith
  have hτ₀ : τ ≤ 1/(4*K) := hτK.trans (one_div_le_one_div_of_le (by positivity) (by nlinarith))
  have hBalls := twoSidedPhaseBalls_of_local_comparison (G.open_fluid x)
    hK hM₀ hτ hτ₀ (hShape x).localModels
  have hC := hasExteriorCorkscrews_of_twoSidedPhaseBalls (by positivity) hBalls
  exact (G.planarMotionAlong hBase hMounted hs hC).enlargeFootprint
    ((isCompact_closedBall 0 _).union (isCompact_centeredAttenuationClosedProjection (n+1)))
      subset_union_left

theorem centeredRootPatchMotion {η K M τ : ℝ}
    (hBase : G.base = upperHalfSpace (n+1)) (hMounted : G.Mounted)
    (hShape : ∀ x, OutwardPhaseModels (n+1) K M τ (G.fluid x)) (hη : 0 ≤ η)
    (hThin : ∀ x, G.fluid x \ upperHalfSpace (n+1) ⊆ closedThinPyramid 0 1 η)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    {s : ℕ → X} {x : X} (hs : Tendsto s atTop (𝓝 x)) :
    PlanarPatchMotion (G.centeredPlanarMotionAlong hBase hMounted hShape hK hM hτ hτK hs)
      (fun _ => RootCylinder) RootCylinder := by
  let m := G.centeredPlanarMotionAlong hBase hMounted hShape hK hM hτ hτK hs
  have hOut (p : Ambient (n+1)) (hp : p ∉ m.footprint) : planeEmbed p ∉ RootCylinder := by
    intro hpB
    have he := mem_centeredAttenuationClosedProjection hpB
    have hpDrop : dropLast (planeEmbed p) = p := by
      change Harmonic.dropLast (planeEmbed p) = p
      rw [← horizontalLayer_zero, dropLast_horizontalLayer]
    rw [hpDrop] at he
    exact hp (Or.inr he)
  exact ⟨fun _ => (isOpen_frameCylinder _).measurableSet, (isOpen_frameCylinder _).measurableSet,
    ⟨fun _ _ hK => Eventually.of_forall fun _ => hK.trans interior_subset,
      fun _ _ hK => Eventually.of_forall fun _ => hK⟩,
    fun _ => hOut, hOut,
    planarEntranceMeasure_centeredRoot_wall_null (G.open_fluid x) (hShape x) hK hM hτ hτK
      (fun _ hz => G.centered_frontier_thin_from_global_lower hη x hBase (hThin x) hz)⟩

theorem uniform_wordAperture_mass_of_mounted {K M τ : ℝ}
    (hBase : G.base = upperHalfSpace (n+1)) (hMounted : G.Mounted)
    (hShape : ∀ x, OutwardPhaseModels (n+1) K M τ (G.fluid x))
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    {R : Set (Ambient ((n+1)+1))} (hR : R.Nonempty) {D : ℝ} (hD : 0 ≤ D)
    (hRad : ∀ y ∈ R, ‖y‖ ≤ D)
    (hChild : ∀ t i, 0 < G.ratio t i → G.wordMap t [i] '' R ⊆ R) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ ∀ t w,
      (planarEntranceMeasure (G.open_fluid t)).real (G.wordAperture t R w) ≤
        C * (G.siteWidth t w)^β := by
  let H := G.heightBound / (1-G.contraction)
  let r := 2*(D+1)
  have hr : 0 < r := by dsimp [r]; linarith
  have hH : 0 ≤ H := div_nonneg G.heightBound_nonneg (sub_nonneg.mpr G.contraction_lt_one.le)
  obtain ⟨C,β,hC,hβ,hTube⟩ := uniform_phase_planar_affine_tube_decay (n := n) hK hM hτ hτK
  obtain ⟨U,hUpper⟩ := uniform_planar_ball_mass_upper (n := n) hH
    (show 0 ≤ 2*D by positivity) (show 0 < 2*r by positivity)
  refine ⟨C*((U:ℝ)+1),β, by positivity, hβ, fun t w => ?_⟩
  let μ := planarEntranceMeasure (G.open_fluid t)
  let s := G.siteWidth t w
  by_cases hs : 0 < s
  · let z₀ := G.wordMap t w 0
    let V := pyramidWallDirection (0 : Fin (n+1))
    have hV : 2 ≤ Module.finrank ℝ Vᗮ := pyramidWallDirection_codim _
    obtain ⟨y,hy⟩ := hR
    have hy' := G.wordMap_image_subset_aperture t R (hChild t) w hs (mem_image_of_mem _ hy)
    have hCenter : ‖z₀‖ ≤ 2*D := by
      calc
        ‖z₀‖ ≤ dist z₀ (G.wordMap t w y) + ‖G.wordMap t w y‖ := by
          simpa only [dist_zero_right] using dist_triangle z₀ (G.wordMap t w y) 0
        _ = s*‖y‖ + ‖G.wordMap t w y‖ := by
          rw [dist_comm z₀]
          rw [show dist (G.wordMap t w y) z₀ = s * dist y 0 from G.wordMap_dist t w y 0]
          rw [dist_zero_right]
        _ ≤ 2*D := by
          have hY := hRad y hy
          have hY' := hRad _ hy'
          have hS : s ≤ 1 := G.siteWidth_le_one t w
          linarith [mul_le_of_le_one_left (norm_nonneg y) hS]
    let E : Set (Ambient ((n+1)+1)) := {z | z-z₀ ∈ V}
    have hSub : G.wordAperture t R w ⊆ entryTube E ((s/2)*r) ∩ ball z₀ r := by
      rw [wordAperture, ite_eq_left hs]
      rintro q ⟨v,hv,rfl⟩
      have hd : dist (G.wordMap t w v) z₀ ≤ s*D := by
        change dist (G.wordMap t w v) (G.wordMap t w 0) ≤ _
        rw [G.wordMap_dist, dist_zero_right]
        exact mul_le_mul_of_nonneg_left (hRad v hv) hs.le
      have hsmall : s*D < (s/2)*r := by dsimp [r]; nlinarith
      have hhalf : (s/2)*r ≤ r := mul_le_of_le_one_left hr.le (by linarith [G.siteWidth_le_one t w])
      have hzE : z₀ ∈ E := by simp [E]
      exact ⟨(infDist_le_dist_of_mem hzE).trans_lt (hd.trans_lt hsmall),
        (hd.trans_lt hsmall).trans_le hhalf⟩
    have hUpper' : μ.real (ball z₀ (2*r)) ≤ (U:ℝ) := ENNReal.toReal_mono ENNReal.coe_ne_top
      (hUpper (G.open_fluid t) (hShape t).upper
        (fun y hy => G.lower_height_of_planar_base hBase hMounted t hy) z₀ hCenter)
    obtain ⟨floor,hFloor⟩ := (hShape t).lower
    have := (planarEntranceMeasure_distributionalFlux (G.open_fluid t) (hShape t).upper
      (H := -floor) (by simpa only [neg_neg] using hFloor)).1
    have hsHalf : s/2 < 1 := by linarith [G.siteWidth_le_one t w]
    have hPow : (s/2)^β ≤ s^β := Real.rpow_le_rpow (by positivity) (by linarith) hβ.le
    calc
      μ.real (G.wordAperture t R w) ≤ μ.real (entryTube E ((s/2)*r) ∩ ball z₀ r) :=
        measureReal_mono hSub (measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne)
      _ ≤ C * (s/2)^β * μ.real (ball z₀ (2*r)) :=
        hTube (G.open_fluid t) (hShape t) V hV z₀ z₀ r hr (s/2) (half_pos hs) hsHalf
      _ ≤ C * s^β * ((U:ℝ)+1) := by gcongr; linarith
      _ = C * ((U:ℝ)+1) * s^β := by ring
  · rw [wordAperture, ite_eq_right hs, measureReal_empty]
    exact mul_nonneg (mul_nonneg hC.le (by positivity))
      (Real.rpow_nonneg (G.siteWidth_bounds t w).1 _)


variable [MeasurableSpace I]

/-- The centered motion has the original marked cylinder law on its
narrower apertures. Their walls are null by exact agreement on the
larger windows. The result can be transported by horizontal translation. -/
def physicalCenteredRootMotion_of_wide_windows {η b B K M τ : ℝ}
    (hBase : G.base = upperHalfSpace (n+1)) (hMounted : G.Mounted)
    (hη : 0 ≤ η) (hηb : η < b) (hbB : b < B)
    (hThin : ∀ t, G.fluid t \ upperHalfSpace (n+1) ⊆ closedThinPyramid 0 1 η)
    (hShape : ∀ t, OutwardPhaseModels (n+1) K M τ (G.fluid t))
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hFit : ∀ t i, 0 < G.ratio t i →
      G.wordMap t [i] '' resetDoublePyramid Q b ⊆ resetDoublePyramid Q b)
    (hAgree : ∀ t w (hw : 0 < G.siteWidth t w),
      (G.wordSimilarity t w hw) ⁻¹' G.fluid t ∩ resetDoublePyramid Q B =
        G.fluid t ∩ resetDoublePyramid Q B)
    {root : X → ProbabilityMeasure (ℕ → I)}
    (hLaw : ∀ t m (w : Fin m → I), (root t : Measure (ℕ → I)) (addressCylinder w) =
      (normalizeOn (planarEntranceMeasure (G.open_fluid t)) RootCylinder)
        (G.wordBoundaryCell t (resetDoublePyramid Q B) (List.ofFn w))) :
    PhysicalRootMotion (n+1) root := by
  let R := resetDoublePyramid Q b
  have hb : 0 < b := hη.trans_lt hηb
  have hB : R ⊆ RootCylinder := by
    rw [centeredAttenuationRootCylinder_eq]
    have h := resetDoublePyramid_subset_resetWallCylinder Q (IsometryEquiv.refl _) b
    change id '' R ⊆ id '' (dropLast ⁻¹' Q) at h
    simpa only [image_id] using h
  have hOpen : IsOpen R := isOpen_resetDoublePyramid Q b
  have hSub (t : X) (v : List I) : G.wordAperture t R v ⊆ RootCylinder :=
    (G.wordAperture_subset t R (hFit t) v).trans hB
  refine {
    domain := G.fluid
    rootPatch := fun _ => RootCylinder
    cylinder := fun t m w => G.wordAperture t R (List.ofFn w)
    open_domain := G.open_fluid
    measurable_cylinder := fun t _ w => (G.isOpen_wordAperture t hOpen (List.ofFn w)).measurableSet
    cylinder_inside_root := fun t _ w => hSub t (List.ofFn w)
    positive_root := fun t => centeredRoot_planar_flux_pos (G.open_fluid t) (hShape t) hK hM hτ hτK
    cylinder_law := ?_
    motion := fun hs => G.centeredPlanarMotionAlong hBase hMounted hShape hK hM hτ hτK hs
    root_motion := fun hs => G.centeredRootPatchMotion hBase hMounted hShape hη hThin hK hM hτ hτK hs
    cylinder_motion := ?_
  }
  · intro t m w
    obtain ⟨floor,hFloor⟩ := (hShape t).lower
    have hFront := planarEntranceMeasure_ae_frontier (G.open_fluid t) (hShape t).upper hFloor
    have hEq := G.centered_word_cells_eq_shrunk hη hηb hbB.le t (List.ofFn w) hBase (hThin t)
      (hAgree t (List.ofFn w))
    rw [measureReal_def, measureReal_def, hLaw, ← hEq, G.normalizeOn_wordBoundaryCell_eq_aperture t _ _ hFront]
  · intro s t hs m w
    let v := List.ofFn w
    let obs := G.centeredPlanarMotionAlong hBase hMounted hShape hK hM hτ hτK hs
    by_cases hw : 0 < G.siteWidth t v
    · apply Or.inl
      have hWall := G.centered_word_wall_null_of_wide_windows hη hηb hbB t v hw hBase (hThin t)
        (hAgree t v hw) (hShape t) hK hM hτ hτK
      have hOut (x : X) (p : Ambient (n+1)) (hp : p ∉ obs.footprint) :
          planeEmbed p ∉ G.wordAperture x R v := by
        intro hpW
        have hRoot := G.centeredRootPatchMotion hBase hMounted hShape hη hThin hK hM hτ hτK hs
        exact hRoot.exterior_limit p hp (hSub x v hpW)
      change PlanarPatchMotion obs (fun j => G.wordAperture (s j) R v) (G.wordAperture t R v)
      simp_rw [G.wordAperture_eq_motionPiece] at hWall ⊢
      apply PlanarPatchMotion.of_motionPiece (S := G.wordTurn v '' R) hs
        (G.continuous_wordMap v 0).continuousAt (G.continuous_siteWidth v).continuousAt hw
        (((G.wordTurn v).toHomeomorph.isOpenMap _ hOpen)).measurableSet
      · intro j p hp
        simpa only [← G.wordAperture_eq_motionPiece] using hOut (s j) p hp
      · intro p hp
        simpa only [← G.wordAperture_eq_motionPiece] using hOut t p hp
      · exact hWall
    · have hRne : R.Nonempty := by
        refine ⟨0, ?_⟩
        change |(0 : Ambient ((n+1)+1)) (Fin.last (n+1))| < b*resetWall Q 0
        have hIn : dropLast (0 : Ambient ((n+1)+1)) ∈ Q := by
          intro i
          change |(0:ℝ)| < 1/2
          norm_num
        have hp : 0 < resetWall Q (0 : Ambient ((n+1)+1)) :=
          ((isOpen_centered_unit_base (n+1)).isClosed_compl.notMem_iff_infDist_pos
            sweepUnitBase_compl_nonempty).mp (by simpa using hIn)
        simpa only [PiLp.zero_apply, abs_zero] using mul_pos hb hp
      let D : ℝ := ((n+1 : ℕ)+2)*(1+b)
      have hD : 0 ≤ D := by dsimp [D]; positivity
      have hRad (z : Ambient ((n+1)+1)) (hz : z ∈ R) : ‖z‖ ≤ D := by
        have hc := unitResetDoublePyramid_subset_closedThin hb hz
        have hBall := closedThinPyramid_subset_ball (n := n+1) (Nat.succ_pos n)
          (show (0:ℝ) < 1 by norm_num) hb.le hc
        have hLess : dist z 0 < D := by simpa [D, Nat.cast_add] using hBall
        simpa only [dist_zero_right] using hLess.le
      obtain ⟨C,β,hC,hβ,hBound⟩ :=
        G.uniform_wordAperture_mass_of_mounted hBase hMounted hShape hK hM hτ hτK hRne hD hRad hFit
      refine Or.inr ⟨by simp [wordAperture, v, hw], fun j => G.siteWidth (s j) v, C, β,
        hβ, ?_, fun j => hBound (s j) v⟩
      have hZero : G.siteWidth t v = 0 := le_antisymm (le_of_not_gt hw) (G.siteWidth_bounds t v).1
      rw [← hZero]
      exact (G.continuous_siteWidth v).continuousAt.tendsto.comp hs


/-- The active marked site data at aperture B supply the centered
physical motion at B/2 while retaining the cylinder law at B. -/
def physicalCenteredRootMotion_of_active_marks
    (hBase : G.base = upperHalfSpace (n+1)) (hMounted : G.Mounted)
    {A clearance K M τ B η₀ η : ℝ} (hη : 0 < η) (hηB : 2*η < B)
    (hη₀ : η₀ < η) (hFit : B ≤ ((η-η₀)/(1+η))*A)
    (hDisk : (1+2*K)*(2*B) ≤ clearance)
    (hK : 3 ≤ K) (hProto : UniformPhaseModel (upperHalfSpace (n+1) ∪ G.prototype) K)
    (hPiece : ∀ t, G.piece t [] ⊆ resetDoublePyramid Q B)
    (marks : ∀ t i, UnitResetSiteMarking (G.activeMotion t) () i A clearance B η₀)
    (hFeet : ∀ t (i j : G.ActiveSite t), i ≠ j → ∀ u v,
      dropLast u ∈ (G.activeMotion t).siteWidth () [i] • Q →
      dropLast v ∈ (G.activeMotion t).siteWidth () [j] • Q →
      (G.activeMotion t).placedWordPose () [i] (resetFrameFoot u) ≠
        (G.activeMotion t).placedWordPose () [j] (resetFrameFoot v))
    (hThin : ∀ t, G.fluid t \ upperHalfSpace (n+1) ⊆ closedThinPyramid 0 1 η)
    (hShape : ∀ t, OutwardPhaseModels (n+1) K M τ (G.fluid t))
    (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    {root : X → ProbabilityMeasure (ℕ → I)}
    (hLaw : ∀ t m (w : Fin m → I), (root t : Measure (ℕ → I)) (addressCylinder w) =
      (normalizeOn (planarEntranceMeasure (G.open_fluid t)) RootCylinder)
        (G.wordBoundaryCell t (resetDoublePyramid Q B) (List.ofFn w))) :
    PhysicalRootMotion (n+1) root := by
  have hb : η < B/2 := by linarith
  have hbB : B/2 < B := by linarith
  have hWin (t : X) := G.centered_word_windows_of_active_marks t hBase hη hb hbB hη₀ hFit
    hDisk hK hProto (hPiece t) (marks t) (hFeet t)
  exact G.physicalCenteredRootMotion_of_wide_windows hBase hMounted hη.le hb hbB hThin hShape
    (by linarith) hM hτ hτK (fun t => (hWin t).2) (fun t => (hWin t).1) hLaw

end ResetMotion

end

end ABG5
