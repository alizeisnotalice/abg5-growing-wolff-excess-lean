module

public import ABG5.AttenuationFrameClearance

/-! Pairwise disjointness of the complete active attenuation layout. -/

@[expose] public section

namespace ABG5

open Harmonic Set Metric
open scoped Pointwise

noncomputable section

variable {d : ℕ} [NeZero d]

private def flatSiteSupport (x b : ℝ) (i : AttenuationFlatSite d) : Set (Ambient (d+1)) :=
  let B := initialFrameBox x i.1.val
  resetDoublePyramid (frameWhitneyBase (frameCubeAt B i.2.1).corner
    (frameCubeSide B i.2.1) i.2.2.1 i.2.2.2) b

private theorem flatSiteSupport_slot
    {x A b : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hA : 0 < A)
    {m : ℕ} (i : AttenuationFlatSite d)
    (hMax : FrameWhitneyMaximal m i.2.2.1 i.2.2.2 A)
    (hs : 0 < frameCubeSide (initialFrameBox x i.1.val) i.2.1) :
    flatSiteSupport x b i ⊆ frameCylinder (initialFrameBox x i.1.val) := by
  intro z hz
  have hRaw := hMax.support_subset_raw_cube hA hs
    (frameCubeAt (initialFrameBox x i.1.val) i.2.1) (fun _ ↦ rfl) hz
  exact frameInterior_cube_subset (initialFrameBox_width_nonneg hx i.1.val) i.2.1 hRaw

private theorem flatSiteSupport_disjoint
    {x A b : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hA : 0 < A) {m : ℕ}
    {i j : AttenuationFlatSite d} (hij : i ≠ j)
    (hMi : FrameWhitneyMaximal m i.2.2.1 i.2.2.2 A)
    (hMj : FrameWhitneyMaximal m j.2.2.1 j.2.2.2 A)
    (hSi : 0 < frameCubeSide (initialFrameBox x i.1.val) i.2.1)
    (hSj : 0 < frameCubeSide (initialFrameBox x j.1.val) j.2.1) :
    Disjoint (flatSiteSupport x b i) (flatSiteSupport x b j) := by
  apply Set.disjoint_left.mpr
  intro z hzi hzj
  by_cases hFrame : i.1 = j.1
  · have hFrame' : i.1.val = j.1.val := congrArg Subtype.val hFrame
    have hzI := hMi.support_subset_raw_cube hA hSi
      (frameCubeAt (initialFrameBox x i.1.val) i.2.1) (fun _ ↦ rfl) hzi
    have hzJ := hMj.support_subset_raw_cube hA hSj
      (frameCubeAt (initialFrameBox x j.1.val) j.2.1) (fun _ ↦ rfl) hzj
    by_cases hWord : i.2.1 = j.2.1
    · obtain ⟨p,hp,hxP⟩ := dropLast_mem_of_frameResetPyramid hzi
      obtain ⟨q,hq,hxQ⟩ := dropLast_mem_of_frameResetPyramid hzj
      have hEqual := hxP.trans hxQ.symm
      rw [hFrame',hWord] at hEqual
      have hpq : p = q :=
        smul_right_injective (Ambient d) hSj.ne' (add_left_cancel hEqual)
      have hNE : (i.2.2.1,i.2.2.2) ≠ (j.2.2.1,j.2.2.2) :=
        fun h ↦ hij (Prod.ext hFrame (Prod.ext hWord h))
      exact Set.disjoint_left.mp (resetOctadicMaximal_disjoint hMi hMj hNE) hp (hpq ▸ hq)
    · change (dropLast z).ofLp ∈ frameInterior (frameCubeAt (initialFrameBox x i.1.val) i.2.1) at hzI
      rw [hFrame'] at hzI
      exact Set.disjoint_left.mp (frameInterior_pairwise
        (initialFrameBox_width_nonneg hx j.1.val) hWord) hzI hzJ
  · have hi := flatSiteSupport_slot hx hA i hMi hSi hzi
    have hj := flatSiteSupport_slot hx hA j hMj hSj hzj
    exact Set.disjoint_left.mp (initialFrameBox_pairwise_disjoint hx
      (fun h ↦ hFrame (Subtype.ext h))) hi hj

private theorem flatSiteSupport_disjoint_central
    {x A b : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hA : 0 < A) (hx' : 0 < x)
    {m : ℕ} (i : AttenuationFlatSite d)
    (hMax : FrameWhitneyMaximal m i.2.2.1 i.2.2.2 A)
    (hs : 0 < frameCubeSide (initialFrameBox x i.1.val) i.2.1)
    {S : Set (Ambient (d+1))} (hS : S ⊆ frameCylinder (initialRootBox d)) :
    Disjoint (flatSiteSupport x b i) (centralAttenuationPlacement x '' S) := by
  apply Set.disjoint_left.mpr
  intro z hz h
  have hFrame := flatSiteSupport_slot hx hA i hMax hs hz
  have hCenter := centralAttenuationPlacement_subset_centerCylinder hx' hS h
  change (dropLast z).ofLp ∈ frameInterior (initialCenterBox x d) at hCenter
  rw [← initialFrameBox_center x] at hCenter
  exact Set.disjoint_left.mp (initialFrameBox_pairwise_disjoint hx i.1.2) hFrame hCenter

/-- The active frame and tilted central layout is pairwise disjoint.
The three cases are distinct raw calls, relative Whitney cubes within
a call, and the central supports; no persistent separation is imposed
on a label whose width is zero. -/
theorem attenuationRootSiteSupport_pairwise_active
    {Sites Edges : Type*} {L x A b : ℝ} {minLevel : ℕ}
    (P : FixedTerminalPrototype d Sites Edges L) (hx : x ∈ Icc (0 : ℝ) 1) (hA : 0 < A)
    (hCentral : Pairwise fun i j ↦ Disjoint (P.support i) (P.support j)) :
    Pairwise (fun i j : {i : AttenuationLabel d Sites // attenuationRootSiteActive A minLevel x i} ↦
      Disjoint (attenuationRootSiteSupport P x b i.val) (attenuationRootSiteSupport P x b j.val)) := by
  intro a c hac
  rcases a with ⟨i,hi⟩
  rcases c with ⟨j,hj⟩
  have hne : i ≠ j := fun h ↦ hac (Subtype.ext h)
  cases i with
  | inl i =>
      cases j with
      | inl j =>
          exact flatSiteSupport_disjoint hx hA (fun h ↦ hne (congrArg Sum.inl h))
            hi.1 hj.1 hi.2 hj.2
      | inr j =>
          exact flatSiteSupport_disjoint_central hx hA hj i hi.1 hi.2 (P.inside j)
  | inr i =>
      cases j with
      | inl j =>
          exact (flatSiteSupport_disjoint_central hx hA hi j hj.1 hj.2 (P.inside i)).symm
      | inr j =>
          have hInj : Function.Injective (@centralAttenuationPlacement d x) :=
            fun _ _ he ↦ smul_right_injective (Ambient (d+1)) hi.ne' (add_left_cancel he)
          exact (hCentral (fun h ↦ hne (congrArg Sum.inr h))).image hInj.injOn (subset_univ _) (subset_univ _)

end

end ABG5
