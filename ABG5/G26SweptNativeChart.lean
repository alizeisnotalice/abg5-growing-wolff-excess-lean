module

public import ABG5.G26FrozenTerminalGeometry
public import ABG5.G26SweptPatchFrontier
public import ABG5.PolyhedralTerminalAtlas

/-! Signed terminal charts on the swept native phase windows. -/

@[expose] public section

namespace ABG5

open Harmonic Metric Set

noncomputable section

/-- Each signed affine phase in an open physical window gives the exact
physical marked patch in the oriented frame, with any additional local
chart-coordinate window. -/
theorem TiltedTerminalChart.exists_of_signed_window {d : ℕ}
    {D W : Set (Ambient (d+1))} (hW : IsOpen W)
    (M : Ambient (d+1) →L[ℝ] ℝ) (level : ℝ)
    (hPhase : ∀ x ∈ W, x ∈ D ↔ 0 < M x-level)
    (pose : Ambient (d+1) ≃ᵢ Ambient (d+1)) {s : ℝ} (hs : 0 < s)
    (hPose : ∀ z, M (pose z)-level = s*z (Fin.last d))
    {V : Set (Ambient d)} (hV : IsOpen V) (hProper : Vᶜ.Nonempty) :
    ∃ c : TiltedTerminalChart d, c.pose = pose ∧ c.InsidePositive D ∧
      c.physicalPatch = {x | x ∈ W ∧ M x = level ∧ dropLast (pose.symm x) ∈ V} := by
  let embed : Ambient d → Ambient (d+1) := pose ∘ resetFrameBasePoint
  have hBase : Continuous (@resetFrameBasePoint d) :=
    continuous_horizontalLayer.comp (continuous_const.prodMk continuous_id)
  let c : TiltedTerminalChart d := {
    pose := pose
    patch := V ∩ embed ⁻¹' W
    isOpen_patch := hV.inter (hW.preimage (pose.continuous.comp hBase))
    patch_compl_nonempty := hProper.mono (compl_subset_compl.mpr inter_subset_left) }
  refine ⟨c,rfl,?_,?_⟩
  · intro v hv
    have hvW : resetFrameBasePoint v ∈ pose ⁻¹' W := hv.2
    obtain ⟨r,hr,hBall⟩ := Metric.isOpen_iff.mp (hW.preimage pose.continuous) _ hvW
    exact ⟨r,hr,fun z hz ↦ by
      rw [hPhase _ (hBall hz),hPose,mul_pos_iff_of_pos_left hs]⟩
  · ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      have hvHeight : resetFrameBasePoint v (Fin.last d) = 0 := by simp [resetFrameBasePoint]
      have h := hPose (resetFrameBasePoint v)
      rw [hvHeight,mul_zero,sub_eq_zero] at h
      exact ⟨hv.2,h,by
        change dropLast (pose.symm (pose (resetFrameBasePoint v))) ∈ V
        rw [pose.symm_apply_apply,resetFrameBasePoint_drop]
        exact hv.1⟩
    · intro hx
      change x ∈ W ∧ M x = level ∧ dropLast (pose.symm x) ∈ V at hx
      have h := hPose (pose.symm x)
      rw [pose.apply_symm_apply,hx.2.1,sub_self,eq_comm,mul_eq_zero] at h
      have hHeight := h.resolve_left hs.ne'
      have hPoint : pose (resetFrameBasePoint (dropLast (pose.symm x))) = x := by
        rw [resetFrameBasePoint_eq_of_height_zero _ hHeight,pose.apply_symm_apply]
      exact ⟨dropLast (pose.symm x),⟨hx.2.2,by
        change pose (resetFrameBasePoint (dropLast (pose.symm x))) ∈ W
        rw [hPoint]
        exact hx.1⟩,hPoint⟩

/-- Obtain a signed native chart directly from a genuine affine phase
test and a prescribed chart-coordinate clipping window. -/
theorem TiltedTerminalChart.exists_of_affine_window {d : ℕ}
    {D W : Set (Ambient (d+1))} (hW : IsOpen W)
    {M : Ambient (d+1) →L[ℝ] ℝ} (hM : M ≠ 0) {level : ℝ}
    (hPhase : ∀ x ∈ W, x ∈ D ↔ 0 < M x-level)
    {anchor : Ambient (d+1)} (hAnchor : M anchor = level)
    {V : Set (Ambient d)} (hV : IsOpen V) (hProper : Vᶜ.Nonempty) :
    ∃ c : TiltedTerminalChart d, c.InsidePositive D ∧
      c.physicalPatch = {x | x ∈ W ∧ M x = level ∧ dropLast (c.pose.symm x) ∈ V} := by
  let f : TerminalAffineTest (d+1) := ⟨M,level⟩
  have hF : anchor ∈ f.wall := sub_eq_zero.mpr hAnchor
  obtain ⟨pose,s,hs,hPose⟩ := exists_oriented_wall_pose (f := f) hM hF (ε := 1) one_ne_zero
  obtain ⟨c,hc,hInside,hPatch⟩ := TiltedTerminalChart.exists_of_signed_window hW M level
    hPhase pose hs (fun z ↦ by simpa only [one_mul,TerminalAffineTest.eval,f] using hPose z) hV hProper
  exact ⟨c,hInside,hc.symm ▸ hPatch⟩

end

end ABG5
