module

public import ABG5.CenteredAttenuationFrame

/-! Wall clearance and flat phases in the installed attenuation frame. -/

@[expose] public section

namespace ABG5

open Harmonic Set Metric
open scoped Pointwise

noncomputable section

variable {d : ℕ} [NeZero d]

private theorem frameUnitOpenCube_compl_nonempty : ((frameUnitOpenCube d)ᶜ).Nonempty := by
  refine ⟨0,fun h ↦ ?_⟩
  let j : Fin d := ⟨0,NeZero.pos d⟩
  exact (lt_irrefl (0:ℝ)) (by simpa only [PiLp.zero_apply] using (h j).1)

private theorem frameAffineCube_wall (a : Ambient d) {s : ℝ} (hs : 0 < s) (p : Ambient d) :
    infDist (a+s • p) ((fun y : Ambient d ↦ a+s • y) '' frameUnitOpenCube d)ᶜ =
      s*infDist p (frameUnitOpenCube d)ᶜ := by
  let e : Ambient d ≃ Ambient d :=
    (LinearEquiv.smulOfNeZero ℝ (Ambient d) s hs.ne').toEquiv.trans (Equiv.addLeft a)
  have hC : ((fun y : Ambient d ↦ a+s • y) '' frameUnitOpenCube d)ᶜ =
      (fun y : Ambient d ↦ a+s • y) '' (frameUnitOpenCube d)ᶜ := by
    exact (e.image_compl _).symm
  rw [hC]
  have hImg : (fun y : Ambient d ↦ a+s • y) '' (frameUnitOpenCube d)ᶜ =
      (IsometryEquiv.addLeft a) '' (s • (frameUnitOpenCube d)ᶜ) := by
    rw [show (s • (frameUnitOpenCube d)ᶜ) = (fun y : Ambient d ↦ s • y) '' (frameUnitOpenCube d)ᶜ from rfl,
      image_image]
    rfl
  rw [hImg]
  change infDist (IsometryEquiv.addLeft a (s • p))
    ((IsometryEquiv.addLeft a) '' (s • (frameUnitOpenCube d)ᶜ)) = _
  rw [Metric.infDist_image (IsometryEquiv.addLeft a).isometry, infDist_smul₀,
    Real.norm_of_nonneg hs.le]

/-- The relative Whitney test gives its entire installed facet's root
wall distance, in the original physical unit-root frame. -/
theorem FrameWhitneyMaximal.physical_root_wall_le
    {A s : ℝ} (hs : 0 < s) (c : Fin d → ℝ) {k minLevel : ℕ} {i : Grid d}
    (h : FrameWhitneyMaximal minLevel k i A)
    (hRoot : (fun y : Ambient d ↦ WithLp.toLp 2 c+s • y) '' frameUnitOpenCube d ⊆ frameUnitOpenCube d)
    {z : Ambient (d+1)} (hz : dropLast z ∈ frameWhitneyBase c s k i) :
    A*(s*resetOctadicSide k) ≤ resetWall (frameUnitOpenCube d) z := by
  obtain ⟨p,hp,hz⟩ := hz
  have hq := h.1.2 p hp
  change A*resetOctadicSide k ≤ infDist p (frameUnitOpenCube d)ᶜ at hq
  rw [resetWall,← hz]
  calc
    _ = s*(A*resetOctadicSide k) := by ring
    _ ≤ s*infDist p (frameUnitOpenCube d)ᶜ := mul_le_mul_of_nonneg_left hq hs.le
    _ = infDist (WithLp.toLp 2 c+s • p)
        ((fun y : Ambient d ↦ WithLp.toLp 2 c+s • y) '' frameUnitOpenCube d)ᶜ :=
      (frameAffineCube_wall _ hs p).symm
    _ ≤ infDist (WithLp.toLp 2 c+s • p) (frameUnitOpenCube d)ᶜ :=
      infDist_le_infDist_of_subset (compl_subset_compl.mpr hRoot) frameUnitOpenCube_compl_nonempty

/-- The complete installed flat support lies in the thinner global
root aperture, with no assumption on its distance to the frame seam. -/
theorem FrameWhitneyMaximal.physical_support_subset_thinRoot
    {A s b η : ℝ} (hs : 0 < s) (hb : 0 < b) (hη : 0 ≤ η)
    (hFit : b ≤ η*A) (c : Fin d → ℝ) {k minLevel : ℕ} {i : Grid d}
    (h : FrameWhitneyMaximal minLevel k i A)
    (hRoot : (fun y : Ambient d ↦ WithLp.toLp 2 c+s • y) '' frameUnitOpenCube d ⊆ frameUnitOpenCube d) :
    resetDoublePyramid (frameWhitneyBase c s k i) b ⊆
      resetDoublePyramid (frameUnitOpenCube d) η := by
  intro z hz
  have hBase : dropLast z ∈ frameWhitneyBase c s k i := by
    obtain ⟨p,hp,h⟩ := dropLast_mem_of_frameResetPyramid hz
    exact ⟨p,hp,h⟩
  have hSite := frameWhitneyBase_wall_le c hs k i hBase
  have hGlobal := h.physical_root_wall_le hs c hRoot hBase
  have hh : |z (Fin.last d)| < b*resetWall (frameWhitneyBase c s k i) z := hz
  change |z (Fin.last d)| < η*resetWall (frameUnitOpenCube d) z
  calc
    _ < b*resetWall (frameWhitneyBase c s k i) z := hh
    _ ≤ b*(s*resetOctadicSide k) := mul_le_mul_of_nonneg_left hSite hb.le
    _ ≤ (η*A)*(s*resetOctadicSide k) := mul_le_mul_of_nonneg_right hFit
      (mul_nonneg hs.le (resetOctadicSide_pos k).le)
    _ = η*(A*(s*resetOctadicSide k)) := by ring
    _ ≤ η*resetWall (frameUnitOpenCube d) z := mul_le_mul_of_nonneg_left hGlobal hη

/-- The literal affine image of a positive raw frame cube stays inside
the unit root. This covers every emitted label, including a label
whose clipped box has just become full. -/
theorem attenuationFrame_rawCube_subset_unit {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (i : AttenuationFlatSite d)
    (hs : 0 < frameCubeSide (initialFrameBox x i.1.val) i.2.1) :
    let b := initialFrameBox x i.1.val
    (fun y : Ambient d ↦ WithLp.toLp 2 (frameCubeAt b i.2.1).corner+
      frameCubeSide b i.2.1 • y) '' frameUnitOpenCube d ⊆ frameUnitOpenCube d := by
  let b := initialFrameBox x i.1.val
  let s := frameCubeSide b i.2.1
  change (fun y : Ambient d ↦ WithLp.toLp 2 (frameCubeAt b i.2.1).corner+s • y) ''
    frameUnitOpenCube d ⊆ frameUnitOpenCube d
  intro y hy
  obtain ⟨p,hp,rfl⟩ := hy
  let z := WithLp.toLp 2 (frameCubeAt b i.2.1).corner+s • p
  have hRaw : z.ofLp ∈ frameInterior (frameCubeAt b i.2.1) := by
    intro j
    have hlo := mul_pos hs (hp j).1
    have hhi := mul_lt_mul_of_pos_left (hp j).2 hs
    change (frameCubeAt b i.2.1).corner j < (frameCubeAt b i.2.1).corner j+s*p j ∧
      (frameCubeAt b i.2.1).corner j+s*p j < (frameCubeAt b i.2.1).corner j+s
    constructor <;> linarith
  have hInit := frameInterior_cube_subset (initialFrameBox_width_nonneg hx i.1.val) i.2.1 hRaw
  have hRoot : resetFrameBasePoint z ∈ frameCylinder (initialRootBox d) := by
    apply initialFrameCylinder_subset_root hx i.1.val
    change (dropLast (resetFrameBasePoint z)).ofLp ∈ frameInterior b
    rwa [resetFrameBasePoint_drop]
  change z ∈ frameUnitOpenCube d
  change (dropLast (resetFrameBasePoint z)).ofLp ∈ frameInterior (initialRootBox d) at hRoot
  rw [resetFrameBasePoint_drop] at hRoot
  intro j
  simpa [initialRootBox] using hRoot j


/-- The homothetic cap stays in the open center box for each positive
attenuation. The image carries the same physical horizontal center. -/
theorem centralAttenuationPlacement_subset_centerCylinder
    {x : ℝ} (hx : 0 < x) {cap : Set (Ambient (d+1))}
    (hCap : cap ⊆ frameCylinder (initialRootBox d)) :
    centralAttenuationPlacement x '' cap ⊆ frameCylinder (initialCenterBox x d) := by
  intro y hy
  obtain ⟨z,hz,rfl⟩ := hy
  have hRoot := hCap hz
  intro j
  have hj : 0 < z j.castSucc ∧ z j.castSucc < 1 := by
    simpa [initialRootBox,dropLast] using hRoot j
  change initialFrameOffset x < (centralAttenuationPlacement x z) j.castSucc ∧
    (centralAttenuationPlacement x z) j.castSucc < initialFrameOffset x + x
  have hCoord : (centralAttenuationPlacement x z) j.castSucc =
      initialFrameOffset x + x*z j.castSucc := by
    simp [centralAttenuationPlacement, horizontalLayer, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hCoord]
  exact ⟨lt_add_of_pos_right _ (mul_pos hx hj.1),
    add_lt_add_right (by simpa using mul_lt_mul_of_pos_left hj.2 hx) _⟩

/-- In a positive physical flat-frame support the frozen phase is
literally the upper half-space, since the scaled cap is inside the
disjoint central box. This includes the zero-attenuation frame. -/
theorem attenuationFrame_support_flat
    {x A b : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hA : 0 < A) (i : AttenuationFlatSite d)
    {k : ℕ} (hMax : FrameWhitneyMaximal k i.2.2.1 i.2.2.2 A)
    (hs : 0 < frameCubeSide (initialFrameBox x i.1.val) i.2.1)
    {cap : Set (Ambient (d+1))} (hCap : cap ⊆ frameCylinder (initialRootBox d))
    {z : Ambient (d+1)}
    (hz : z ∈ resetDoublePyramid
      (frameWhitneyBase (frameCubeAt (initialFrameBox x i.1.val) i.2.1).corner
        (frameCubeSide (initialFrameBox x i.1.val) i.2.1) i.2.2.1 i.2.2.2) b) :
    z ∈ upperHalfSpace d ∪ (if 0 < x then centralAttenuationPlacement x '' cap else ∅) ↔
      z ∈ upperHalfSpace d := by
  by_cases hPos : 0 < x
  · rw [ite_eq_left hPos]
    have hRaw := hMax.support_subset_raw_cube hA hs
      (frameCubeAt (initialFrameBox x i.1.val) i.2.1) (fun _ ↦ rfl) hz
    have hFrame := frameInterior_cube_subset (initialFrameBox_width_nonneg hx i.1.val) i.2.1 hRaw
    constructor
    · rintro (h | h)
      · exact h
      · have hCenter := centralAttenuationPlacement_subset_centerCylinder hPos hCap h
        change (dropLast z).ofLp ∈ frameInterior (initialCenterBox x d) at hCenter
        rw [← initialFrameBox_center x] at hCenter
        exact (Set.disjoint_left.mp (initialFrameBox_pairwise_disjoint hx i.1.2) hFrame hCenter).elim
    · exact Or.inl
  · simp [hPos]



/-- The whole concentrically attenuated central aperture remains in
the same global thin root. The wall only increases when it is measured
in the full root instead of the smaller central cube. -/
theorem centralAttenuationPlacement_thinRoot
    {x η : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hPos : 0 < x) (hη : 0 ≤ η) :
    centralAttenuationPlacement x '' resetDoublePyramid (frameUnitOpenCube d) η ⊆
      resetDoublePyramid (frameUnitOpenCube d) η := by
  let a : Ambient d := WithLp.toLp 2 fun _ : Fin d ↦ initialFrameOffset x
  have hBase : (fun p : Ambient d ↦ a+x • p) '' frameUnitOpenCube d ⊆ frameUnitOpenCube d := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := hy
    intro j
    have hLo := mul_pos hPos (hp j).1
    have hHi := mul_lt_mul_of_pos_left (hp j).2 hPos
    change 0 < initialFrameOffset x+x*p j ∧ initialFrameOffset x+x*p j < 1
    unfold initialFrameOffset
    constructor <;> linarith [hx.2]
  intro y hy
  obtain ⟨z,hz,rfl⟩ := hy
  have hDrop : dropLast (centralAttenuationPlacement x z) = a+x • dropLast z := by
    apply WithLp.ofLp_injective 2
    funext j
    simp [dropLast,centralAttenuationPlacement,a,horizontalLayer,PiLp.add_apply,PiLp.smul_apply]
  have hHeight : (centralAttenuationPlacement x z) (Fin.last d) = x*z (Fin.last d) := by
    simp [centralAttenuationPlacement,horizontalLayer,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  have hWall : x*resetWall (frameUnitOpenCube d) z ≤
      resetWall (frameUnitOpenCube d) (centralAttenuationPlacement x z) := by
    rw [resetWall,resetWall,hDrop,← frameAffineCube_wall a hPos]
    exact infDist_le_infDist_of_subset (compl_subset_compl.mpr hBase) frameUnitOpenCube_compl_nonempty
  change |(centralAttenuationPlacement x z) (Fin.last d)| <
    η*resetWall (frameUnitOpenCube d) (centralAttenuationPlacement x z)
  rw [hHeight,abs_mul,abs_of_pos hPos]
  calc
    _ < x*(η*resetWall (frameUnitOpenCube d) z) := mul_lt_mul_of_pos_left hz hPos
    _ = η*(x*resetWall (frameUnitOpenCube d) z) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hWall hη

/-- Central and flat sites of the literal clock have uniform root thin
placement. The sole central geometry input is the original positive
prototype's site supports before attenuation. -/
theorem attenuationRootSiteSupport_subset_thinRoot
    {Sites Edges : Type*} {L η x A b : ℝ} {minLevel : ℕ}
    (P : FixedTerminalPrototype d Sites Edges L)
    (hx : x ∈ Icc (0 : ℝ) 1) (hb : 0 < b) (hη : 0 ≤ η) (hFit : b ≤ η*A)
    (hCentral : ∀ i, P.support i ⊆ resetDoublePyramid (frameUnitOpenCube d) η)
    (i : AttenuationLabel d Sites) (hActive : attenuationRootSiteActive A minLevel x i) :
    attenuationRootSiteSupport P x b i ⊆ resetDoublePyramid (frameUnitOpenCube d) η := by
  cases i with
  | inl j =>
      exact hActive.1.physical_support_subset_thinRoot hActive.2 hb hη hFit _
        (attenuationFrame_rawCube_subset_unit hx j hActive.2)
  | inr j =>
      exact (image_mono (hCentral j)).trans (centralAttenuationPlacement_thinRoot hx hActive hη)


end

end ABG5
