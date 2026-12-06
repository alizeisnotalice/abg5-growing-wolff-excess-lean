module

public import ABG5.MountedAttenuationReference

/-!
# Uniform prefix return comparison on the mounted attenuation
-/

@[expose] public section

namespace ABG5

open Filter Harmonic MeasureTheory Metric Set
open scoped ENNReal Topology BigOperators InnerProductSpace

noncomputable section

variable {n : ℕ}

@[simp] private theorem attenuationUnitCenter_last :
    attenuationUnitCenter (n+1) (Fin.last (n+1)) = 0 := by
  simp [attenuationUnitCenter, resetFrameBasePoint]

@[simp] private theorem attenuationUnitCenter_castSucc (j : Fin (n+1)) :
    attenuationUnitCenter (n+1) j.castSucc = 1/2 := by
  simp [attenuationUnitCenter, resetFrameBasePoint]

private theorem isOpen_frameUnitOpenCube : IsOpen (frameUnitOpenCube (n+1)) := by
  have he : frameUnitOpenCube (n+1) = ⋂ j : Fin (n+1),
      {z : Ambient (n+1) | 0 < z j ∧ z j < 1} := by
    ext z
    simp [frameUnitOpenCube]
  rw [he]
  exact isOpen_iInter_of_finite fun j =>
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ j)).inter
      (isOpen_lt (PiLp.continuous_apply 2 _ j) continuous_const)

private theorem frameUnitOpenCube_compl_nonempty :
    (frameUnitOpenCube (n+1))ᶜ.Nonempty := by
  refine ⟨0, fun h => ?_⟩
  have h' := (h (0 : Fin (n+1))).1
  simp at h'

/-- The metric distance to the open base complement is bounded by every
facet gap of the literal initial box. -/
theorem resetWall_initialRoot_le_facetGap (z : Ambient ((n+1)+1))
    (hz : dropLast z ∈ frameUnitOpenCube (n+1)) (j : Fin (n+1)) :
    resetWall (frameUnitOpenCube (n+1)) z ≤ pyramidWallGap (attenuationUnitCenter (n+1)) 1 j z := by
  let p := dropLast z
  let a : ℝ := if p j < 1/2 then 0 else 1
  let q : Ambient (n+1) := WithLp.toLp 2 (Function.update p.ofLp j a)
  have hOut : q ∈ (frameUnitOpenCube (n+1))ᶜ := by
    intro h
    have hj := h j
    change 0 < (Function.update p.ofLp j a) j ∧ (Function.update p.ofLp j a) j < 1 at hj
    rw [Function.update_self] at hj
    dsimp [a] at hj
    split at hj <;> simp_all
  have hDist : dist p q = |p j-a| := by
    rw [EuclideanSpace.dist_eq, Finset.sum_eq_single j]
    · simp [q, Real.dist_eq, Real.sqrt_sq_eq_abs]
    · intro i _ hi
      simp [q, Function.update_of_ne hi]
    · simp
  have hCoord : p j = z j.castSucc := rfl
  calc
    resetWall (frameUnitOpenCube (n+1)) z ≤ dist p q := infDist_le_dist_of_mem hOut
    _ = |p j-a| := hDist
    _ = pyramidWallGap (attenuationUnitCenter (n+1)) 1 j z := by
      simp only [pyramidWallGap, attenuationUnitCenter_castSucc, ← hCoord]
      have hBounds := hz j
      by_cases ha : p j < 1/2
      · rw [show a = 0 from ite_eq_left ha, sub_zero, abs_of_pos hBounds.1,
          abs_of_neg (sub_neg.mpr ha)]
        ring
      · rw [show a = 1 from ite_eq_right ha, abs_of_neg (sub_neg.mpr hBounds.2),
          abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt ha))]
        ring

/-- A closest point of the complement lies beyond some facet, which
supplies the converse bound for at least one coordinate. -/
theorem exists_facetGap_le_resetWall_initialRoot (z : Ambient ((n+1)+1)) :
    ∃ j : Fin (n+1), pyramidWallGap (attenuationUnitCenter (n+1)) 1 j z ≤
      resetWall (frameUnitOpenCube (n+1)) z := by
  let p := dropLast z
  obtain ⟨q,hq,hd⟩ := isOpen_frameUnitOpenCube.isClosed_compl.exists_infDist_eq_dist
    frameUnitOpenCube_compl_nonempty p
  have hOut : ∃ j : Fin (n+1), q j ≤ 0 ∨ 1 ≤ q j := by
    by_contra! h
    exact hq (fun j => ⟨(h j).1, (h j).2⟩)
  obtain ⟨j,hj⟩ := hOut
  refine ⟨j, ?_⟩
  have hCoord : p j = z j.castSucc := rfl
  simp only [pyramidWallGap, attenuationUnitCenter_castSucc, resetWall]
  rw [← hCoord,hd]
  have hDist := PiLp.dist_apply_le p q j
  rw [Real.dist_eq] at hDist
  refine le_trans ?_ hDist
  rcases hj with hL | hU
  · linarith [le_abs_self (-(p j - 1/2)), le_abs_self (p j - q j), abs_neg (p j - 1/2)]
  · linarith [le_abs_self (p j - 1/2), le_abs_self (-(p j - q j)), abs_neg (p j - q j)]

/-- The distance-defined physical aperture is exactly the unit facet
pyramid used by the verified boundary-Harnack return theorem. -/
theorem initialUnit_resetDoublePyramid_eq_rootDoublePyramid {b : ℝ} (hb : 0 < b) :
    resetDoublePyramid (frameUnitOpenCube (n+1)) b =
      rootDoublePyramid (attenuationUnitCenter (n+1)) 1 b := by
  ext z
  constructor
  · intro hz j
    have hBase : dropLast z ∈ frameUnitOpenCube (n+1) := by
      have hu := resetDoublePyramid_subset_resetWallCylinder (frameUnitOpenCube (n+1))
        (IsometryEquiv.refl _) b ⟨z,hz,rfl⟩
      change z ∈ id '' (dropLast ⁻¹' frameUnitOpenCube (n+1)) at hu
      rwa [image_id] at hu
    have h := (show |z (Fin.last (n+1))| < b * resetWall (frameUnitOpenCube (n+1)) z from hz).trans_le
      (mul_le_mul_of_nonneg_left (resetWall_initialRoot_le_facetGap z hBase j) hb.le)
    simpa only [pyramidHeight, attenuationUnitCenter_last, sub_zero] using h
  · intro hz
    obtain ⟨j,hj⟩ := exists_facetGap_le_resetWall_initialRoot z
    have h := (show pyramidHeight (attenuationUnitCenter (n+1)) z <
      b * pyramidWallGap (attenuationUnitCenter (n+1)) 1 j z from hz j).trans_le
        (mul_le_mul_of_nonneg_left hj hb.le)
    exact (show |z (Fin.last (n+1))| < b * resetWall (frameUnitOpenCube (n+1)) z by
      simpa only [pyramidHeight, attenuationUnitCenter_last, sub_zero] using h)

private theorem normalizeOn_eq_of_ae_sets {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) {A B : Set Y} (h : A =ᵐ[μ] B) : normalizeOn μ A = normalizeOn μ B := by
  rw [normalizeOn, normalizeOn, measure_congr h, Measure.restrict_congr_set h]

namespace ResetMotion

variable {X I : Type*} [TopologicalSpace X] (G : ResetMotion ((n+1)+1) X I)

/-- The actual frontier satisfies the retained bound above each point of
the flat root box. The plane belongs to the same estimate at zero amplitude. -/
theorem UnitRootGeometry.frontier_wall_thin {η : ℝ} (h : G.UnitRootGeometry η) (hη : 0 ≤ η)
    (t : X) {z : Ambient ((n+1)+1)} (hz : z ∈ frontier (G.fluid t)) :
    |z (Fin.last (n+1))| ≤ η * resetWall (frameUnitOpenCube (n+1)) z := by
  have hNonpos : z (Fin.last (n+1)) ≤ 0 := by
    apply le_of_not_gt
    intro hPos
    have hBase : z ∈ G.base := by rw [h.base]; exact hPos
    rw [frontier, (G.open_fluid t).interior_eq] at hz
    exact hz.2 (G.base_subset_fluid t hBase)
  rcases eq_or_lt_of_le hNonpos with he | hNeg
  · rw [he, abs_zero]
    exact mul_nonneg hη infDist_nonneg
  · exact h.closed_lower_thin G t (G.lower_frontier_mem_closure_diff t hz hNeg)

/-- The preferred normalized aperture is thin and has a boundary point
directly over the center. Both statements hold uniformly down to the
flat zero-amplitude domain. -/
theorem UnitRootGeometry.thin_center_for_return {η b : ℝ}
    (h : G.UnitRootGeometry η) (hη : 0 ≤ η) (hηb : η < b) (t : X) :
    let o := attenuationUnitCenter (n+1)
    let F := doublePyramidRoot (G.fluid t) o 1 b
    F ⊆ closedThinPyramid o 1 η ∧ (∃ x ∈ F, ∀ j, (1/2:ℝ) ≤ pyramidWallGap o 1 j x) := by
  intro o F
  have hb := hη.trans_lt hηb
  have hBR : frontier (G.fluid t) ∩ frameCylinder (initialRootBox (n+1)) ⊆
      resetDoublePyramid (frameUnitOpenCube (n+1)) b :=
    attenuationRootFrontier_subset_pyramid_of_thin hηb (fun _ hz => h.frontier_wall_thin G hη t hz.1)
  have hRB : resetDoublePyramid (frameUnitOpenCube (n+1)) b ⊆ frameCylinder (initialRootBox (n+1)) := by
    have hh := resetDoublePyramid_subset_resetWallCylinder (frameUnitOpenCube (n+1)) (IsometryEquiv.refl _) b
    change id '' resetDoublePyramid (frameUnitOpenCube (n+1)) b ⊆
      resetWallCylinder (frameUnitOpenCube (n+1)) (IsometryEquiv.refl _) at hh
    rwa [image_id, ← attenuationRootCylinder_eq_resetWallCylinder] at hh
  refine ⟨?_, ?_⟩
  · intro z hz j
    have hzR : z ∈ resetDoublePyramid (frameUnitOpenCube (n+1)) b := by
      rw [initialUnit_resetDoublePyramid_eq_rootDoublePyramid hb]; exact hz.2
    have hCoord : dropLast z ∈ frameUnitOpenCube (n+1) := by
      have ht := hRB hzR
      rw [attenuationRootCylinder_eq_resetWallCylinder] at ht
      change z ∈ id '' (dropLast ⁻¹' frameUnitOpenCube (n+1)) at ht
      rwa [image_id] at ht
    have hGap := resetWall_initialRoot_le_facetGap z hCoord j
    refine ⟨infDist_nonneg.trans hGap, ?_⟩
    have hHeight := (h.frontier_wall_thin G hη t hz.1).trans
      (mul_le_mul_of_nonneg_left hGap hη)
    simpa only [o, pyramidHeight, attenuationUnitCenter_last, sub_zero] using hHeight
  · let p : Ambient (n+1) := WithLp.toLp 2 (fun _ => (1/2:ℝ))
    have hUpper : upperHalfSpace (n+1) ⊆ G.fluid t := h.base ▸ G.base_subset_fluid t
    obtain ⟨z,hz,hproj⟩ := exists_frontier_on_frame_vertical (G.open_fluid t) hUpper
      (fun y hy => G.lower_height_of_planar_base h.base h.mounted t hy) p
    have hCenter (j : Fin (n+1)) : z j.castSucc = 1/2 :=
      congrArg (fun q : Ambient (n+1) => q j) hproj
    have hzB : z ∈ frameCylinder (initialRootBox (n+1)) := by
      intro j
      change 0 < z j.castSucc ∧ z j.castSucc < 0 + 1
      rw [hCenter]
      norm_num
    have hzR := hBR ⟨hz,hzB⟩
    rw [initialUnit_resetDoublePyramid_eq_rootDoublePyramid hb] at hzR
    refine ⟨z, ⟨hz,hzR⟩, fun j => ?_⟩
    simp [pyramidWallGap, o, hCenter]

/-- Normalizing planar flux on the observed root cylinder is precisely
normalizing it on the active return aperture of the actual frontier. -/
theorem UnitRootGeometry.normalizeOn_initialRoot_eq_return {η b : ℝ}
    (h : G.UnitRootGeometry η) (hη : 0 ≤ η) (hηb : η < b) (t : X) :
    normalizeOn (planarEntranceMeasure (G.open_fluid t)) (frameCylinder (initialRootBox (n+1))) =
      normalizeOn (planarEntranceMeasure (G.open_fluid t))
        (doublePyramidRoot (G.fluid t) (attenuationUnitCenter (n+1)) 1 b) := by
  let R := resetDoublePyramid (frameUnitOpenCube (n+1)) b
  have hb := hη.trans_lt hηb
  have hBR : frontier (G.fluid t) ∩ frameCylinder (initialRootBox (n+1)) ⊆ R :=
    attenuationRootFrontier_subset_pyramid_of_thin hηb (fun _ hz => h.frontier_wall_thin G hη t hz.1)
  have hRB : R ⊆ frameCylinder (initialRootBox (n+1)) := by
    have hh := resetDoublePyramid_subset_resetWallCylinder (frameUnitOpenCube (n+1)) (IsometryEquiv.refl _) b
    change id '' R ⊆ resetWallCylinder (frameUnitOpenCube (n+1)) (IsometryEquiv.refl _) at hh
    rwa [image_id, ← attenuationRootCylinder_eq_resetWallCylinder] at hh
  have hUpper : upperHalfSpace (n+1) ⊆ G.fluid t := h.base ▸ G.base_subset_fluid t
  have hAE := planarEntranceMeasure_ae_frontier (G.open_fluid t) hUpper
    (fun y hy => G.lower_height_of_planar_base h.base h.mounted t hy)
  apply normalizeOn_eq_of_ae_sets
  filter_upwards [hAE] with z hz
  change z ∈ frameCylinder (initialRootBox (n+1)) ↔
    z ∈ frontier (G.fluid t) ∩ rootDoublePyramid (attenuationUnitCenter (n+1)) 1 b
  rw [← initialUnit_resetDoublePyramid_eq_rootDoublePyramid hb]
  exact ⟨fun h => ⟨hz, hBR ⟨hz,h⟩⟩, fun h => hRB h.2⟩

variable [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I]

/-- Probability laws on a countable address alphabet are determined by
the cylinder masses of their finite initial words. -/
theorem addressLaw_eq_of_cylinder_eq {μ ν : Measure (ℕ → I)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ m (w : Fin m → I), μ (addressCylinder w) = ν (addressCylinder w)) :
    μ = ν := by
  let S : Set (Set (ℕ → I)) := ⋃ m, {A | MeasurableSet[addressFiltration (ι := I) m] A}
  have hGen : (inferInstance : MeasurableSpace (ℕ → I)) = MeasurableSpace.generateFrom S := by
    rw [← iSup_addressFiltration (ι := I)]
    exact (MeasurableSpace.generateFrom_iUnion_measurableSet
      (fun m => addressFiltration (ι := I) m)).symm
  have hPi : IsPiSystem S :=
    isPiSystem_iUnion_of_monotone _ (fun m => @MeasurableSpace.isPiSystem_measurableSet _
      (addressFiltration (ι := I) m))
      (fun a b hab _ hA => (addressFiltration (ι := I)).mono hab _ hA)
  refine Measure.ext_of_generateFrom_of_cover (T := {univ}) hGen (countable_singleton _) hPi
    (by simp) (fun A hA => by simp_all) ?_ (fun A hA => by simp_all)
  intro A hA B hB
  have hA' : A = univ := mem_singleton_iff.mp hA
  subst A
  rw [inter_univ]
  obtain ⟨m, hm⟩ := mem_iUnion.mp hB
  obtain ⟨V, hV, rfl⟩ := hm
  have hMap : μ.map (addressPrefix m) = ν.map (addressPrefix m) := by
    apply Measure.ext_of_singleton
    intro w
    rw [Measure.map_apply (measurable_addressPrefix m) (measurableSet_singleton w),
      Measure.map_apply (measurable_addressPrefix m) (measurableSet_singleton w)]
    exact h m w
  calc
    μ (addressPrefix m ⁻¹' V) = (μ.map (addressPrefix m)) V :=
      (Measure.map_apply (measurable_addressPrefix m) hV).symm
    _ = (ν.map (addressPrefix m)) V := by rw [hMap]
    _ = ν (addressPrefix m ⁻¹' V) := Measure.map_apply (measurable_addressPrefix m) hV

omit [Countable I] [MeasurableSingletonClass I] in
/-- The dormant cylinder has exactly zero root mass whenever the given
root law records the actual frontier cells. -/
theorem addressCylinder_eq_zero_of_dormant_word (t : X) (R : Set (Ambient ((n+1)+1)))
    (μ : Measure (Ambient ((n+1)+1))) (root : Measure (ℕ → I))
    (hLaw : ∀ m (w : Fin m → I), root (addressCylinder w) =
      μ (G.wordBoundaryCell t R (List.ofFn w))) {m : ℕ} (w : Fin m → I)
    (hw : G.siteWidth t (List.ofFn w) = 0) : root (addressCylinder w) = 0 := by
  rw [hLaw m w]
  simp [wordBoundaryCell, wordAperture, hw]

set_option maxHeartbeats 2000000 in
/-- A single pair of constants compares every positive prefix future to
the actual root law at every attenuation parameter. Only the first
generation placement and flatness, genuine coverage, and the common
bilateral models are used. -/
theorem UnitRootGeometry.uniform_addressPowerComparison {η b K M τ : ℝ}
    (h : G.UnitRootGeometry η) (hη : 0 ≤ η) (hηb : η < b)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hShape : ∀ t, OutwardPhaseModels (n+1) K M τ (G.fluid t)) (a₀ : I)
    (root : X → ProbabilityMeasure (ℕ → I)) :
    let R := resetDoublePyramid (frameUnitOpenCube (n+1)) b
    let μ (t : X) := normalizeOn (planarEntranceMeasure (G.open_fluid t))
      (frameCylinder (initialRootBox (n+1)))
    (∀ t i, 0 < G.ratio t i → G.wordMap t [i] '' R ⊆ R) →
    (∀ t i j, i ≠ j → 0 < G.ratio t i → 0 < G.ratio t j →
      Disjoint (G.wordMap t [i] '' R) (G.wordMap t [j] '' R)) →
    (∀ t i, 0 < G.ratio t i → ∀ x ∈ R,
      G.wordMap t [i] x ∈ G.base ∪ G.piece t [] ↔ x ∈ G.base) →
    (∀ t m, ∀ᵐ z ∂μ t, ∃ w : Fin m → I, z ∈ G.wordBoundaryCell t R (List.ofFn w)) →
    (∀ t m (w : Fin m → I), (root t : Measure (ℕ → I)) (addressCylinder w) =
      μ t (G.wordBoundaryCell t R (List.ofFn w))) →
    ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ < 1 ∧ ∀ t,
      AddressPowerComparison (root t : Measure (ℕ → I)) (root t : Measure (ℕ → I)) C θ := by
  intro R μ hChild hSiblings hFlat hCover hLaw
  have hb := hη.trans_lt hηb
  let o := attenuationUnitCenter (n+1)
  have hR : R = rootDoublePyramid o 1 b := initialUnit_resetDoublePyramid_eq_rootDoublePyramid hb
  have hROpen : IsOpen R := isOpen_resetDoublePyramid _ _
  have hRBall : R ⊆ ball o (((n+1)+2 : ℝ)*(1+b)) := by
    rw [hR]
    have hThin : rootDoublePyramid o 1 b ⊆ closedThinPyramid o 1 b := by
      intro z hz i
      have hh := hz i
      exact ⟨(pos_of_mul_pos_right ((abs_nonneg _).trans_lt hh) hb.le).le, hh.le⟩
    simpa only [mul_one, Nat.cast_succ] using hThin.trans (closedThinPyramid_subset_ball (Nat.succ_pos n) one_pos hb.le)
  have hD₀ : 0 ≤ 2*(((n+1)+2 : ℝ)*(1+b)) := by positivity
  have hDiam (y) (hy : y ∈ R) (z) (hz : z ∈ R) :
      dist y z ≤ 2*(((n+1)+2 : ℝ)*(1+b)) := by
    have hy' := mem_ball.mp (hRBall hy)
    have hz' := mem_ball.mp (hRBall hz)
    exact (dist_triangle y o z).trans (by rw [dist_comm o z]; linarith)
  obtain ⟨C,θ,hC,hθ,hθ₁,hCompare⟩ :=
    uniform_phase_aperture_power_comparison_similarity (n+1) (Nat.succ_pos n)
      hK hM hτ hτK hη hηb (show 0 < (1/2:ℝ) by norm_num)
  refine ⟨max 1 C, θ, lt_of_lt_of_le zero_lt_one (le_max_left ..), hθ, hθ₁, fun t => ?_⟩
  let cells := G.nestedWordBoundaryCells t hROpen hD₀ hDiam (hChild t)
    (hSiblings t) (hCover t)
  have hNorm := h.normalizeOn_initialRoot_eq_return G hη hηb t
  obtain ⟨hMass,hFin⟩ := initialRoot_planar_flux_pos_finite hK hM hτ hτK
    (G.open_fluid t) (hShape t)
  have : IsProbabilityMeasure (μ t) := normalizeOn_isProbabilityMeasure _ _ hMass hFin
  have : IsProbabilityMeasure (cells.addressLaw a₀) := cells.addressLaw_isProbabilityMeasure a₀
  have hRootEq : (root t : Measure (ℕ → I)) = cells.addressLaw a₀ := by
    apply addressLaw_eq_of_cylinder_eq
    intro m w
    rw [hLaw, cells.addressLaw_cylinder_eq_cell]
    rfl
  have hCap : G.piece t [] ⊆ R := by
    intro z hz
    have hy := h.frozen_inside t hz
    have hWall : 0 < resetWall (frameUnitOpenCube (n+1)) z := by
      have ht : |z (Fin.last (n+1))| < η * resetWall (frameUnitOpenCube (n+1)) z := hy
      exact pos_of_mul_pos_right ((abs_nonneg _).trans_lt ht) hη
    exact (show |z (Fin.last (n+1))| < η * resetWall (frameUnitOpenCube (n+1)) z from hy).trans
      (mul_lt_mul_of_pos_right hηb hWall)
  have hPower : AddressPowerComparison (cells.addressLaw a₀) (cells.addressLaw a₀) C θ := by
    apply cells.addressPowerComparison_of_aperture_charts (Y := Ambient ((n+1)+1)) a₀ _
    intro m w hw
    let v := List.ofFn w
    have hv : 0 < G.siteWidth t v := by
      by_contra hNot
      have hEmpty : cells.cell m w = ∅ := by
        change G.wordBoundaryCell t R v = ∅
        simp [wordBoundaryCell, wordAperture, hNot]
      rw [cells.addressLaw_cylinder_eq_cell, hEmpty, measure_empty] at hw
      exact hw rfl
    let e := G.wordSimilarity t v hv
    let F := chartDoublePyramidRoot (G.fluid t) e o b
    let B := doublePyramidRoot (G.fluid t) o 1 b
    let m₀ := planarEntranceMeasure (G.open_fluid t)
    have hCell : cells.cell m w = F := by
      change G.wordBoundaryCell t R v = _
      rw [wordBoundaryCell, G.wordAperture_eq_image t R v hv, hR]
      rfl
    have hSub : F ⊆ B := by
      rw [← hCell]
      change frontier (G.fluid t) ∩ G.wordAperture t R v ⊆
        frontier (G.fluid t) ∩ rootDoublePyramid o 1 b
      rw [← hR]
      exact inter_subset_inter_right _ (G.wordAperture_subset t R (hChild t) v)
    have hBSub : B ⊆ frameCylinder (initialRootBox (n+1)) := by
      have hh := resetDoublePyramid_subset_resetWallCylinder (frameUnitOpenCube (n+1))
        (IsometryEquiv.refl _) b
      change id '' R ⊆ resetWallCylinder (frameUnitOpenCube (n+1)) (IsometryEquiv.refl _) at hh
      rw [image_id, ← attenuationRootCylinder_eq_resetWallCylinder] at hh
      exact inter_subset_right.trans (hR ▸ hh)
    have hMeas : MeasurableSet F := isClosed_frontier.measurableSet.inter
      (e.isOpenMap _ (isOpen_rootDoublePyramid o 1 b)).measurableSet
    have hNorm' : μ t = normalizeOn m₀ B := hNorm
    have hCond : normalizeOn (μ t) (cells.cell m w) = normalizeOn m₀ F := by
      rw [hCell, hNorm']
      exact normalizeOn_cell_eq_aperture_of_ae (measurableSet_doublePyramidRoot _ _ _ _)
        hMeas (measure_ne_top_of_subset hBSub hFin.ne) hSub (Eventually.of_forall fun _ => Iff.rfl)
    have hAgree := G.fluid_word_agrees_of_first_generation t R hCap (hChild t)
      (hSiblings t) (hFlat t) v hv
    have hThin := h.thin_center_for_return G hη hηb t
    obtain ⟨hFor,hBack⟩ := hCompare (G.open_fluid t) (G.open_fluid t) (hShape t) (hShape t)
      o (G.wordMap t v 0) hv (G.wordTurn v) (hR ▸ hAgree) hThin.1 hThin.2
    refine ⟨(normalizeOn m₀ F).map e.symm, normalizeOn m₀ B, cells.encode a₀,
      cells.measurable_encode a₀, hFor, hBack, ?_, ?_⟩
    · have hLabel := cells.ae_addressShift_encode_eq_encode_chartSymm a₀ w e.toMeasurableEquiv
        (fun k z => by
          change G.wordBoundaryCell t R (List.ofFn (Fin.addCases w z))
            =ᵐ[_] e '' G.wordBoundaryCell t R (List.ofFn z)
          have he : List.ofFn (Fin.addCases w z) = v ++ List.ofFn z :=
            List.ofFn_fin_append w z
          rw [he, G.wordBoundaryCell_append_of_agreement t hROpen (hChild t)
            v (List.ofFn z) hv hAgree])
      rw [hCond] at hLabel
      rw [hCond, Measure.map_map (cells.measurable_encode a₀) e.symm.measurable]
      exact Measure.map_congr hLabel
    · exact congrArg (fun μ' => μ'.map (cells.encode a₀)) hNorm
  intro m w hm A hA
  rw [hRootEq] at hm ⊢
  obtain ⟨h₁,h₂⟩ := hPower m w hm A hA
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (measureReal_nonneg) _)),
    h₂.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (measureReal_nonneg) _))⟩

end ResetMotion

end
end ABG5
