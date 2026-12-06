module

public import ABG5.AttenuationPhysicalRootMotion
public import ABG5.CenteredAttenuationGeometry

@[expose] public section

namespace ABG5

open Harmonic MeasureTheory Metric Set
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The closed wall inequality for a point reached from inside an open
pyramid. This assertion concerns the pyramid, and places no hypothesis on
which side of its wall the domain approaches from. -/
theorem abs_height_le_of_mem_closure_resetDoublePyramid {Q : Set (Ambient d)} {b : ℝ}
    {x : Ambient (d+1)} (hx : x ∈ closure (resetDoublePyramid Q b)) :
    |x (Fin.last d)| ≤ b * resetWall Q x := by
  exact closure_minimal
    (fun y hy => (show |y (Fin.last d)| < b * resetWall Q y from hy).le)
    (isClosed_le (PiLp.continuous_apply 2 _ _).abs
      (continuous_const.mul ((continuous_infDist_pt _).comp (continuous_dropLast d)))) hx

theorem resetDoublePyramid_mono_aperture (Q : Set (Ambient d)) {b B : ℝ} (hbB : b ≤ B) :
    resetDoublePyramid Q b ⊆ resetDoublePyramid Q B :=
  fun _ hz => hz.trans_le (mul_le_mul_of_nonneg_right hbB infDist_nonneg)

namespace ResetMotion

variable {X I : Type*} [TopologicalSpace X] (G : ResetMotion (d+1) X I)

/-- Equality with the transported prototype throughout the open marked
window controls the global frontier at every point inside the window. -/
theorem word_frontier_preimage_of_open_window_agreement (t : X) (w : List I)
    (hw : 0 < G.siteWidth t w) {P : Set (Ambient (d+1))} (hP : IsOpen P)
    (hAgree : (G.wordSimilarity t w hw) ⁻¹' G.fluid t ∩ P = G.fluid t ∩ P)
    {x : Ambient (d+1)} (hx : x ∈ frontier (G.fluid t))
    (hxP : (G.wordSimilarity t w hw).symm x ∈ P) :
    (G.wordSimilarity t w hw).symm x ∈ frontier (G.fluid t) := by
  let e := G.wordSimilarity t w hw
  have hY : e.symm x ∈ frontier (e ⁻¹' G.fluid t) ∩ P := by
    rw [← e.preimage_frontier]
    exact ⟨by simpa using hx, hxP⟩
  rw [← frontier_inter_open_inter hP, hAgree, frontier_inter_open_inter hP] at hY
  exact hY.1

/-- A smaller aperture wall either lies in the open marked window or has
zero normalized height. The full-domain frontier at the former points
is controlled by the normalized prototype, even for approaches from
outside the smaller aperture. -/
theorem word_wall_thin_of_open_window_agreement (t : X) (w : List I)
    (hw : 0 < G.siteWidth t w) (Q : Set (Ambient d)) {η b B : ℝ} (hbB : b < B)
    (hAgree : (G.wordSimilarity t w hw) ⁻¹' G.fluid t ∩ resetDoublePyramid Q B =
      G.fluid t ∩ resetDoublePyramid Q B)
    (hLocal : ∀ y ∈ frontier (G.fluid t), |y (Fin.last d)| ≤ η*resetWall Q y)
    {x : Ambient (d+1)}
    (hx : x ∈ frontier (G.fluid t) ∩ frontier (G.wordAperture t (resetDoublePyramid Q b) w)) :
    |((G.wordSimilarity t w hw).symm x) (Fin.last d)| ≤
      η*resetWall Q ((G.wordSimilarity t w hw).symm x) := by
  let e := G.wordSimilarity t w hw
  let y := e.symm x
  have hy : y ∈ frontier (resetDoublePyramid Q b) := by
    have h : y ∈ e ⁻¹' frontier (G.wordAperture t (resetDoublePyramid Q b) w) := by
      change e (e.symm x) ∈ frontier (G.wordAperture t (resetDoublePyramid Q b) w)
      simpa using hx.2
    rwa [e.preimage_frontier, G.wordAperture_eq_image t _ w hw, e.injective.preimage_image] at h
  have hHeight := abs_height_le_of_mem_closure_resetDoublePyramid (frontier_subset_closure hy)
  by_cases hPos : 0 < resetWall Q y
  · have hIn : y ∈ resetDoublePyramid Q B :=
      hHeight.trans_lt (mul_lt_mul_of_pos_right hbB hPos)
    exact hLocal y (G.word_frontier_preimage_of_open_window_agreement t w hw
      (isOpen_resetDoublePyramid Q B) hAgree hx.1 hIn)
  · have hZero : resetWall Q y = 0 := le_antisymm (le_of_not_gt hPos) infDist_nonneg
    change |y (Fin.last d)| ≤ η*resetWall Q y
    rw [hZero, mul_zero]
    change |y (Fin.last d)| ≤ b*resetWall Q y at hHeight
    simpa only [hZero, mul_zero] using hHeight

/-- Shrinking below the marked aperture leaves every physical cylinder
cell unchanged, provided the smaller aperture remains strictly wider
than the local outward perturbation. -/
theorem wordBoundaryCell_eq_shrunk_of_open_window_agreement (t : X) (w : List I)
    (Q : Set (Ambient d)) {η b B : ℝ} (hηb : η < b) (hbB : b ≤ B)
    (hAgree : ∀ hw : 0 < G.siteWidth t w,
      (G.wordSimilarity t w hw) ⁻¹' G.fluid t ∩ resetDoublePyramid Q B =
        G.fluid t ∩ resetDoublePyramid Q B)
    (hLocal : ∀ y ∈ frontier (G.fluid t), |y (Fin.last d)| ≤ η*resetWall Q y) :
    G.wordBoundaryCell t (resetDoublePyramid Q b) w =
      G.wordBoundaryCell t (resetDoublePyramid Q B) w := by
  by_cases hw : 0 < G.siteWidth t w
  · rw [wordBoundaryCell, wordBoundaryCell, G.wordAperture_eq_image t _ w hw,
      G.wordAperture_eq_image t _ w hw]
    refine Subset.antisymm (inter_subset_inter_right _ (image_mono (resetDoublePyramid_mono_aperture Q hbB))) ?_
    rintro x ⟨hx, y, hy, rfl⟩
    let e := G.wordSimilarity t w hw
    have hLocalF := G.word_frontier_preimage_of_open_window_agreement t w hw
      (isOpen_resetDoublePyramid Q B) (hAgree hw) hx
      (by simpa only [Homeomorph.symm_apply_apply] using hy)
    have hyThin : |y (Fin.last d)| ≤ η*resetWall Q y := by
      apply hLocal y
      simpa only [Homeomorph.symm_apply_apply] using hLocalF
    have hPos : 0 < resetWall Q y := by
      by_contra! hNo
      have hZero : resetWall Q y = 0 := le_antisymm hNo infDist_nonneg
      change |y (Fin.last d)| < B * resetWall Q y at hy
      rw [hZero, mul_zero] at hy
      exact (abs_nonneg _).not_gt hy
    exact ⟨hx, y, hyThin.trans_lt (mul_lt_mul_of_pos_right hηb hPos), rfl⟩
  · simp [wordBoundaryCell, wordAperture, hw]


section UnitRoot

variable {n : ℕ} (F : ResetMotion ((n+1)+1) X I)
local notation "Q" => frameUnitOpenCube (n+1)

/-- The complete normalized frontier is thin, including the part in the
unperturbed plane. -/
theorem UnitRootGeometry.frontier_thin_all {η : ℝ} (h : F.UnitRootGeometry η)
    (hη : 0 ≤ η) (t : X) {z : Ambient ((n+1)+1)} (hz : z ∈ frontier (F.fluid t)) :
    |z (Fin.last (n+1))| ≤ η * resetWall Q z := by
  have hNonpos : z (Fin.last (n+1)) ≤ 0 := by
    apply le_of_not_gt
    intro hzPos
    have hz' := hz
    rw [frontier, (F.open_fluid t).interior_eq] at hz'
    apply hz'.2 (F.base_subset_fluid t ?_)
    rw [h.base]
    exact hzPos
  rcases eq_or_lt_of_le hNonpos with hZero | hNeg
  · rw [hZero, abs_zero]
    exact mul_nonneg hη infDist_nonneg
  · exact h.closed_lower_thin F t (F.lower_frontier_mem_closure_diff t hz hNeg)

/-- A wide marked aperture supplies wall nullity for the narrower word
aperture. The latter lies between the actual thin perturbation and the
outer window with exact domain agreement. -/
theorem UnitRootGeometry.wordWallNull_of_wide_agreement {η b B K M τ : ℝ}
    (h : F.UnitRootGeometry η) (hη : 0 ≤ η) (hηb : η < b) (hbB : b < B)
    (t : X) (w : List I) (hw : 0 < F.siteWidth t w)
    (hAgree : (F.wordSimilarity t w hw) ⁻¹' F.fluid t ∩ resetDoublePyramid Q B =
      F.fluid t ∩ resetDoublePyramid Q B)
    (shape : OutwardPhaseModels (n+1) K M τ (F.fluid t))
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2)) :
    planarEntranceMeasure (F.open_fluid t)
      (frontier (F.wordAperture t (resetDoublePyramid Q b) w)) = 0 :=
  F.planarEntranceMeasure_frontier_word_eq_zero_of_thin_wall t w hw hηb shape hK hM hτ hτK
    (fun _ hz => F.word_wall_thin_of_open_window_agreement t w hw Q hbB hAgree
      (fun _ hy => h.frontier_thin_all F hη t hy) hz)

variable [MeasurableSpace I]

/-- Feed the established cylinder law of the outer marked aperture into
the inner observation aperture. There is no wall assumption in the
resulting physical motion certificate. -/
def UnitRootGeometry.physicalRootMotion_of_wide_marked_windows
    {η b B K M τ : ℝ} (h : F.UnitRootGeometry η) (hη : 0 ≤ η)
    (hηb : η < b) (hbB : b < B)
    (hShape : ∀ t, OutwardPhaseModels (n+1) K M τ (F.fluid t))
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hNonempty : (resetDoublePyramid Q b).Nonempty)
    {D : ℝ} (hD : 0 ≤ D) (hRad : ∀ z ∈ resetDoublePyramid Q b, ‖z‖ ≤ D)
    (hFit : ∀ t i, 0 < F.ratio t i →
      F.wordMap t [i] '' resetDoublePyramid Q b ⊆ resetDoublePyramid Q b)
    (hAgree : ∀ t w (hw : 0 < F.siteWidth t w),
      (F.wordSimilarity t w hw) ⁻¹' F.fluid t ∩ resetDoublePyramid Q B =
        F.fluid t ∩ resetDoublePyramid Q B)
    {root : X → ProbabilityMeasure (ℕ → I)}
    (hLaw : ∀ t m (w : Fin m → I), (root t : Measure (ℕ → I)) (addressCylinder w) =
      (normalizeOn (planarEntranceMeasure (F.open_fluid t)) (frameCylinder (initialRootBox (n+1))))
        (F.wordBoundaryCell t (resetDoublePyramid Q B) (List.ofFn w))) :
    PhysicalRootMotion (n+1) root := by
  have hRB : resetDoublePyramid Q b ⊆ frameCylinder (initialRootBox (n+1)) := by
    have hSub := resetDoublePyramid_subset_resetWallCylinder Q (IsometryEquiv.refl _) b
    change id '' resetDoublePyramid Q b ⊆ resetWallCylinder Q (IsometryEquiv.refl _) at hSub
    rwa [image_id, ← attenuationRootCylinder_eq_resetWallCylinder] at hSub
  refine h.physicalRootMotion F hShape hK hM hτ hτK (isOpen_resetDoublePyramid Q b)
    hNonempty hD hRad hRB hFit ?_ ?_
  · intro t m w
    rw [F.wordBoundaryCell_eq_shrunk_of_open_window_agreement t (List.ofFn w) Q hηb hbB.le
      (hAgree t (List.ofFn w)) (fun _ hz => h.frontier_thin_all F hη t hz)]
    exact hLaw t m w
  · exact fun t w hw => h.wordWallNull_of_wide_agreement F hη hηb hbB t w hw
      (hAgree t w hw) (hShape t) hK hM hτ hτK

end UnitRoot

end ResetMotion

end

end ABG5
