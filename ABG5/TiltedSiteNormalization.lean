module

public import ABG5.TiltedTerminalCoverage
public import Mathlib.Basic.Real.Pointwise

/-!
# Exact unit-aperture placement at a tilted terminal cube
-/

@[expose] public section

namespace ABG5

open Harmonic Set Metric

noncomputable section

variable {d : ℕ}

/-- The open side-one cube centered at the origin in a marked plane. -/
def terminalUnitBase (d : ℕ) : Set (Ambient d) :=
  {x | ∀ j, -(1/2 : ℝ) < x j ∧ x j < 1/2}

/-- Center of the octadic cube used by the marked-site rule. -/
def terminalSiteCenter (k : ℕ) (i : Grid d) : Ambient d :=
  WithLp.toLp 2 fun j => ((i j : ℝ) + 1/2)*resetOctadicSide k

private def terminalAffineScale (a : Ambient d) {s : ℝ} (hs : 0 < s) :
    Ambient d ≃ Ambient d :=
  (LinearEquiv.smulOfNeZero ℝ _ s hs.ne').toEquiv.trans (Equiv.addLeft a)

@[simp] private theorem terminalAffineScale_apply (a x : Ambient d) {s : ℝ} (hs : 0 < s) :
    terminalAffineScale a hs x = a + s • x := rfl

private theorem infDist_terminalAffineScale (a x : Ambient d) {s : ℝ} (hs : 0 < s)
    (C : Set (Ambient d)) :
    infDist (terminalAffineScale a hs x) (terminalAffineScale a hs '' C) = s * infDist x C := by
  let e := terminalAffineScale a hs
  change infDist (e x) (e '' C) = s * infDist x C
  simp only [infDist_eq_iInf, Real.mul_iInf_of_nonneg hs.le]
  rw [← (e.image C).iInf_comp]
  congr 1 with y
  change dist (e x) (e y) = s * dist x y
  simp [e, dist_smul₀, Real.norm_of_nonneg hs.le]

private theorem terminalAffineScale_image_unitBase (k : ℕ) (i : Grid d) :
    terminalAffineScale (terminalSiteCenter k i) (resetOctadicSide_pos k) '' terminalUnitBase d =
      resetOctadicCube k i := by
  let s := resetOctadicSide k
  let e := terminalAffineScale (terminalSiteCenter k i) (resetOctadicSide_pos k)
  have hs : 0 < s := resetOctadicSide_pos k
  have e_apply (v : Ambient d) (j : Fin d) :
      e v j = ((i j : ℝ) + 1/2)*s + s*v j := by
    simp [e, terminalSiteCenter, s, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hIff (v : Ambient d) : e v ∈ resetOctadicCube k i ↔ v ∈ terminalUnitBase d := by
    constructor
    · intro h j
      have hlo := (h j).1
      have hhi := (h j).2
      change (i j : ℝ)*s < e v j at hlo
      change e v j < ((i j : ℝ)+1)*s at hhi
      rw [e_apply] at hlo hhi
      refine ⟨lt_of_mul_lt_mul_left ?_ hs.le, lt_of_mul_lt_mul_left ?_ hs.le⟩ <;> linarith
    · intro h j
      have hlo := mul_lt_mul_of_pos_left (h j).1 hs
      have hhi := mul_lt_mul_of_pos_left (h j).2 hs
      change (i j : ℝ)*s < e v j ∧ e v j < ((i j : ℝ)+1)*s
      rw [e_apply]
      exact ⟨by linarith, by linarith⟩
  ext x
  obtain ⟨v, rfl⟩ := e.surjective x
  exact e.injective.mem_set_image.trans (hIff v).symm

/-- The exact coordinate cube obtained by scaling and centering the
reference unit cube. -/
theorem image_terminalUnitBase (k : ℕ) (i : Grid d) :
    (fun v => terminalSiteCenter k i + resetOctadicSide k • v) '' terminalUnitBase d =
      resetOctadicCube k i :=
  terminalAffineScale_image_unitBase k i

/-- A translation along the base plane and a positive similarity
send a double pyramid onto the double pyramid of the transported base. -/
theorem image_resetDoublePyramid_affineScale (a : Ambient d) {s : ℝ}
    (hs : 0 < s) (Q : Set (Ambient d)) (b : ℝ) :
    (fun x => resetFrameBasePoint a + s • x) '' resetDoublePyramid Q b =
      resetDoublePyramid ((fun v => a + s • v) '' Q) b := by
  let E := terminalAffineScale (resetFrameBasePoint a) hs
  let e := terminalAffineScale a hs
  have hDrop (x : Ambient (d+1)) : dropLast (E x) = e (dropLast x) := by
    apply WithLp.ofLp_injective 2
    funext j
    simp [e, E, dropLast, resetFrameBasePoint, PiLp.add_apply, PiLp.smul_apply]
  have hHeight (x : Ambient (d+1)) : (E x) (Fin.last d) = s * x (Fin.last d) := by
    simp [E, resetFrameBasePoint, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hWall (x : Ambient (d+1)) :
      resetWall (e '' Q) (E x) = s * resetWall Q x := by
    unfold resetWall
    rw [hDrop, ← e.image_compl]
    exact infDist_terminalAffineScale a (dropLast x) hs Qᶜ
  have hIff (x : Ambient (d+1)) :
      E x ∈ resetDoublePyramid (e '' Q) b ↔ x ∈ resetDoublePyramid Q b := by
    change |(E x) (Fin.last d)| < b * resetWall (e '' Q) (E x) ↔
      |x (Fin.last d)| < b * resetWall Q x
    rw [hHeight, hWall, abs_mul, abs_of_pos hs, mul_left_comm b s]
    exact mul_lt_mul_iff_right₀ hs
  change E '' resetDoublePyramid Q b = resetDoublePyramid (e '' Q) b
  ext z
  obtain ⟨x, rfl⟩ := E.surjective z
  exact E.injective.mem_set_image.trans (hIff x).symm

/-- The exact physical similarity maps the centered unit pyramid onto the
tilted octadic site. This holds for every aperture and integer address. -/
theorem image_terminalUnitPyramid (pose : Ambient (d+1) ≃ᵢ Ambient (d+1))
    (k : ℕ) (i : Grid d) (b : ℝ) :
    (fun x => pose (resetFrameBasePoint (terminalSiteCenter k i) + resetOctadicSide k • x)) ''
      resetDoublePyramid (terminalUnitBase d) b =
      pose '' resetDoublePyramid (resetOctadicCube k i) b := by
  change (pose ∘ (fun x => resetFrameBasePoint (terminalSiteCenter k i) + resetOctadicSide k • x)) ''
    resetDoublePyramid (terminalUnitBase d) b = pose '' resetDoublePyramid (resetOctadicCube k i) b
  calc
    _ = pose '' ((fun x => resetFrameBasePoint (terminalSiteCenter k i) + resetOctadicSide k • x) ''
        resetDoublePyramid (terminalUnitBase d) b) := (image_image pose _ _).symm
    _ = _ := by
      rw [image_resetDoublePyramid_affineScale _ (resetOctadicSide_pos k)]
      rw [image_terminalUnitBase]

/-- Chart orientation and Euclidean scaling give the exact word-map
formula needed for the aperture and flatness tests. -/
theorem terminalSitePlacement_eq_affine (pose : Ambient (d+1) ≃ᵢ Ambient (d+1))
    (k : ℕ) (i : Grid d) (x : Ambient (d+1)) :
    pose (resetFrameBasePoint (terminalSiteCenter k i) + resetOctadicSide k • x) =
      pose (resetFrameBasePoint (terminalSiteCenter k i)) +
        resetOctadicSide k • pose.toRealAffineIsometryEquiv.linearIsometryEquiv x := by
  have h := pose.toRealAffineIsometryEquiv.map_vadd
    (resetFrameBasePoint (terminalSiteCenter k i)) (resetOctadicSide k • x)
  change pose (resetOctadicSide k • x + resetFrameBasePoint (terminalSiteCenter k i)) =
    pose.toRealAffineIsometryEquiv.linearIsometryEquiv (resetOctadicSide k • x) +
      pose (resetFrameBasePoint (terminalSiteCenter k i)) at h
  simpa only [map_smul, add_comm] using h

/-- The same placement has exactly the scaled signed height in the
literal rotated coordinates. -/
theorem resetFrameHeight_terminalSitePlacement (pose : Ambient (d+1) ≃ᵢ Ambient (d+1))
    (k : ℕ) (i : Grid d) (x : Ambient (d+1)) :
    resetFrameHeight pose
      (pose (resetFrameBasePoint (terminalSiteCenter k i) + resetOctadicSide k • x)) =
        resetOctadicSide k * x (Fin.last d) := by
  simp [resetFrameBasePoint, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

namespace ResetMotion

variable {Y I : Type*} [TopologicalSpace Y] (G : ResetMotion (d+1) Y I)

/-- A physical word using the cube center, side and chart orientation
maps the unit aperture exactly onto the desired terminal support. -/
theorem wordAperture_singleton_eq_tiltedTerminalSupport (t : Y) (j : I)
    (pose : Ambient (d+1) ≃ᵢ Ambient (d+1)) (k : ℕ) (i : Grid d) (b : ℝ)
    (hRatio : G.ratio t j = resetOctadicSide k)
    (hOffset : G.offset t j = pose (resetFrameBasePoint (terminalSiteCenter k i)))
    (hTurn : G.turn j = pose.toRealAffineIsometryEquiv.linearIsometryEquiv) :
    G.wordAperture t (resetDoublePyramid (terminalUnitBase d) b) [j] =
      pose '' resetDoublePyramid (resetOctadicCube k i) b := by
  have hs : 0 < G.siteWidth t [j] := by simpa [hRatio] using resetOctadicSide_pos k
  rw [wordAperture, ite_eq_left hs, ← image_terminalUnitPyramid pose k i b]
  have hMap (x : Ambient (d+1)) : G.wordMap t [j] x =
      pose (resetFrameBasePoint (terminalSiteCenter k i) + resetOctadicSide k • x) := by
    rw [terminalSitePlacement_eq_affine]
    simp [wordMap, hRatio, hOffset, hTurn]
  simp_rw [hMap]

/-- Exact support matching also gives the new first-generation fluid
test when the stored chart normal is the normal used by the word. -/
theorem wordAperture_singleton_flat_of_tiltedTerminalChart (t : Y) (j : I)
    (pose : Ambient (d+1) ≃ᵢ Ambient (d+1)) (k : ℕ) (i : Grid d) (b η : ℝ)
    (hRatio : G.ratio t j = resetOctadicSide k)
    (hOffset : G.offset t j = pose (resetFrameBasePoint (terminalSiteCenter k i)))
    (hTurn : G.turn j = pose.toRealAffineIsometryEquiv.linearIsometryEquiv)
    (chart : ThinOutwardResetChart (G.base ∪ G.piece t []) (G.fluid t)
      (pose '' resetDoublePyramid (resetOctadicCube k i) b) b η)
    (hPose : chart.pose = pose) (hBase : G.base = upperHalfSpace d) :
    ∀ x ∈ resetDoublePyramid (terminalUnitBase d) b,
      G.wordMap t [j] x ∈ G.base ∪ G.piece t [] ↔ x ∈ G.base := by
  intro x hx
  let y := resetFrameBasePoint (terminalSiteCenter k i) + resetOctadicSide k • x
  have hMap : G.wordMap t [j] x = pose y := by
    dsimp [y]
    rw [terminalSitePlacement_eq_affine]
    simp [wordMap, hRatio, hOffset, hTurn]
  have hy : pose y ∈ pose '' resetDoublePyramid (resetOctadicCube k i) b := by
    rw [← image_terminalUnitPyramid pose k i b]
    exact ⟨x, hx, rfl⟩
  have hyChart : y ∈ resetDoublePyramid chart.base b := by
    have hh := chart.support_eq
    rw [hPose] at hh
    rw [hh] at hy
    exact pose.injective.mem_set_image.mp hy
  have hh : 0 < y (Fin.last d) ↔ 0 < x (Fin.last d) := by
    rw [show y (Fin.last d) = resetOctadicSide k * x (Fin.last d) by
      simpa only [resetFrameHeight_pose, y] using resetFrameHeight_terminalSitePlacement pose k i x]
    exact mul_pos_iff_of_pos_left (resetOctadicSide_pos k)
  rw [hMap, ← hPose, chart.flat y hyChart, hBase]
  exact hh

end ResetMotion

end
end ABG5
