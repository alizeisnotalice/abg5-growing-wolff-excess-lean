module

public import ABG5.AttenuationResetMotion

/-!
# Positive and disappearing word apertures in the actual planar experiment
-/

@[expose] public section

namespace ABG5

open Filter Harmonic MeasureTheory Metric Set
open scoped ENNReal Topology InnerProductSpace

noncomputable section

namespace ResetMotion

variable {n : ℕ} {X I : Type*} [TopologicalSpace X] (G : ResetMotion ((n+1)+1) X I)

/-- The actual word aperture is one moving homothetic patch, including
the convention that a dormant word has an empty patch. -/
theorem wordAperture_eq_motionPiece (t : X) (R : Set (Ambient ((n+1)+1))) (w : List I) :
    G.wordAperture t R w = motionPiece (G.wordTurn w '' R) (G.wordMap t w 0) (G.siteWidth t w) := by
  by_cases hw : 0 < G.siteWidth t w
  · rw [wordAperture, motionPiece, ite_eq_left hw, ite_eq_left hw, image_image]
    congr 1
    exact funext (G.wordMap_eq t w)
  · simp [wordAperture, motionPiece, hw]

/-- The open support wall is flux-null once the actual frontier on that
wall obeys the strict thin bound in the word's normalized coordinates.
The affine edges are transported back to the global Brownian coordinates. -/
theorem planarEntranceMeasure_frontier_word_eq_zero_of_thin_wall
    (t : X) (w : List I) (hw : 0 < G.siteWidth t w) {b η K M τ : ℝ} (hηb : η < b)
    (hShape : OutwardPhaseModels (n+1) K M τ (G.fluid t))
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2)) :
    let Q := frameUnitOpenCube (n+1)
    let R := resetDoublePyramid Q b
    let e := G.wordSimilarity t w hw
    (∀ x ∈ frontier (G.fluid t) ∩ frontier (G.wordAperture t R w),
      |(e.symm x) (Fin.last (n+1))| ≤ η * resetWall Q (e.symm x)) →
    planarEntranceMeasure (G.open_fluid t) (frontier (G.wordAperture t R w)) = 0 := by
  intro Q R e hThin
  have hQ : IsOpen Q := by
    have he : Q = ⋂ j : Fin (n+1), {z : Ambient (n+1) | 0 < z j ∧ z j < 1} := by
      ext z
      simp [Q, frameUnitOpenCube]
    rw [he]
    exact isOpen_iInter_of_finite fun j =>
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ j)).inter
        (isOpen_lt (PiLp.continuous_apply 2 _ j) continuous_const)
  have hQne : Qᶜ.Nonempty := by
    refine ⟨0, fun hz => ?_⟩
    have hp := (hz (0 : Fin (n+1))).1
    simp at hp
  have hRB : R ⊆ frameCylinder (initialRootBox (n+1)) := by
    have h := resetDoublePyramid_subset_resetWallCylinder Q (IsometryEquiv.refl _) b
    change id '' R ⊆ resetWallCylinder Q (IsometryEquiv.refl _) at h
    rwa [image_id, ← attenuationRootCylinder_eq_resetWallCylinder] at h
  have hCuts (q : Fin (n+1) × Bool) :
      (G.wordCut t w hw (initialRootEdge q)).points = e '' (initialRootEdge q).points := by
    rw [ResetMotion.wordCut, TerminalAffineCut.points_map]
    congr 1
  have hCover : frontier (G.wordAperture t R w) ∩ frontier (G.fluid t) ⊆
      ⋃ q, (G.wordCut t w hw (initialRootEdge q)).points := by
    intro x hx
    let y := e.symm x
    have hyR : y ∈ frontier R := by
      have h : y ∈ e ⁻¹' frontier (G.wordAperture t R w) := by
        change e (e.symm x) ∈ frontier (G.wordAperture t R w)
        rw [e.apply_symm_apply]
        exact hx.1
      rwa [e.preimage_frontier, G.wordAperture_eq_image t R w hw, e.injective.preimage_image] at h
    have hyNot : y ∉ R := by
      rw [frontier, (isOpen_resetDoublePyramid Q b).interior_eq] at hyR
      exact hyR.2
    have hHeight := hThin x ⟨hx.2, hx.1⟩
    change |y (Fin.last (n+1))| ≤ η * resetWall Q y at hHeight
    have hWall : resetWall Q y = 0 := by
      apply le_antisymm _ infDist_nonneg
      by_contra! hp
      exact hyNot (hHeight.trans_lt (mul_lt_mul_of_pos_right hηb hp))
    have hZero : y (Fin.last (n+1)) = 0 := by
      rw [hWall, mul_zero, abs_nonpos_iff] at hHeight
      exact hHeight
    have hyB : y ∈ frontier (frameCylinder (initialRootBox (n+1))) := by
      rw [frontier, (isOpen_frameCylinder _).interior_eq]
      refine ⟨closure_mono hRB (frontier_subset_closure hyR), ?_⟩
      intro hB
      rw [attenuationRootCylinder_eq_resetWallCylinder] at hB
      change y ∈ id '' (dropLast ⁻¹' Q) at hB
      rw [image_id] at hB
      have hPos : 0 < resetWall Q y :=
        (hQ.isClosed_compl.notMem_iff_infDist_pos hQne).mp (by simpa using hB)
      simp [hWall] at hPos
    obtain ⟨q,hq⟩ := mem_iUnion.mp (initialRootCylinder_frontier_plane_subset_edges ⟨hyB,hZero⟩)
    exact mem_iUnion.mpr ⟨q, hCuts q ▸ ⟨y,hq,e.apply_symm_apply x⟩⟩
  obtain ⟨floor,hFloor⟩ := hShape.lower
  have hFront := planarEntranceMeasure_ae_frontier (G.open_fluid t) hShape.upper hFloor
  calc
    _ = planarEntranceMeasure (G.open_fluid t)
          (frontier (G.wordAperture t R w) ∩ frontier (G.fluid t)) :=
      measure_congr (hFront.mono fun _ hz => ⟨fun hy => ⟨hy,hz⟩, And.left⟩)
    _ = 0 := measure_mono_null hCover (measure_iUnion_null fun q =>
      (G.wordCut t w hw (initialRootEdge q)).planarEntranceMeasure_eq_zero
        (G.open_fluid t) hShape hK hM hτ hτK)

/-- A positive word moves on both compact sides. Its limiting wall
nullity is the one extra geometrical input for the positive column. -/
theorem UnitRootGeometry.positive_wordPatchMotion {η K M τ : ℝ} (h : G.UnitRootGeometry η)
    (hShape : ∀ x, OutwardPhaseModels (n+1) K M τ (G.fluid x))
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    {R : Set (Ambient ((n+1)+1))} (hR : IsOpen R)
    (hRB : R ⊆ frameCylinder (initialRootBox (n+1)))
    (hChild : ∀ t i, 0 < G.ratio t i → G.wordMap t [i] '' R ⊆ R)
    {s : ℕ → X} {x : X} (hs : Tendsto s atTop (𝓝 x)) (w : List I) (hw : 0 < G.siteWidth x w)
    (hWall : planarEntranceMeasure (G.open_fluid x) (frontier (G.wordAperture x R w)) = 0) :
    PlanarPatchMotion (h.planarMotionAlong G hShape hK hM hτ hτK hs)
      (fun j => G.wordAperture (s j) R w) (G.wordAperture x R w) := by
  let m := h.planarMotionAlong G hShape hK hM hτ hτK hs
  have hOut (t : X) (p : Ambient (n+1)) (hp : p ∉ m.footprint) :
      planeEmbed p ∉ G.wordAperture t R w := by
    intro hpW
    have hpB : planeEmbed p ∈ frameCylinder (initialRootBox (n+1)) :=
      hRB (G.wordAperture_subset t R (hChild t) w hpW)
    have hRoot := h.initialRootPatchMotion G hShape hK hM hτ hτK hs
    exact hRoot.exterior_limit p hp hpB
  simp_rw [G.wordAperture_eq_motionPiece] at hWall ⊢
  apply PlanarPatchMotion.of_motionPiece (S := G.wordTurn w '' R) hs
    (G.continuous_wordMap w 0).continuousAt (G.continuous_siteWidth w).continuousAt hw
    (((G.wordTurn w).toHomeomorph.isOpenMap _ hR)).measurableSet
  · intro j p hp
    simpa only [← G.wordAperture_eq_motionPiece] using hOut (s j) p hp
  · intro p hp
    simpa only [← G.wordAperture_eq_motionPiece] using hOut x p hp
  · exact hWall

/-- A uniform upper bound on the planar flux of a word aperture follows
from the point tube bound. This gives a disappearing-word column without
having to derive a new conditional estimate for each depth. -/
theorem UnitRootGeometry.uniform_wordAperture_mass {η K M τ : ℝ} (h : G.UnitRootGeometry η)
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
        (fun y hy => G.lower_height_of_planar_base h.base h.mounted t hy) z₀ hCenter)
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

end ResetMotion

end
end ABG5
