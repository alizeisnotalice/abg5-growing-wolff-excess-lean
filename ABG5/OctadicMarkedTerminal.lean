module

public import ABG5.OctadicMarkedCutoff
public import ABG5.TiltedTerminalCoverage

/-! The exact centered physical placement of each marked octadic terminal. -/

@[expose] public section

namespace ABG5

open Harmonic Set Metric Filter
open scoped Pointwise Topology ENNReal

noncomputable section

variable {n : ℕ}

/-- Center of the actual relative open cube in its old affine face. -/
def resetOctadicCenter (k : ℕ) (i : Grid n) : Ambient n :=
  WithLp.toLp 2 fun j ↦ ((i j : ℝ)+1/2)*resetOctadicSide k

@[simp] theorem resetOctadicCenter_apply (k : ℕ) (i : Grid n) (j : Fin n) :
    resetOctadicCenter k i j = ((i j : ℝ)+1/2)*resetOctadicSide k := rfl

theorem resetOctadicCenter_mem (k : ℕ) (i : Grid n) :
    resetOctadicCenter k i ∈ resetOctadicCube k i := by
  intro j
  change (i j : ℝ)*resetOctadicSide k < _ ∧ _ < ((i j : ℝ)+1)*resetOctadicSide k
  rw [resetOctadicCenter_apply]
  constructor <;> apply mul_lt_mul_of_pos_right _ (resetOctadicSide_pos k) <;> linarith

theorem resetOctadicCube_centered (k : ℕ) (i : Grid n) :
    (IsometryEquiv.addLeft (resetOctadicCenter k i)) ''
      (resetOctadicSide k • sweepUnitBase n) = resetOctadicCube k i := by
  ext y
  obtain ⟨x,rfl⟩ := (IsometryEquiv.addLeft (resetOctadicCenter k i)).surjective y
  rw [(IsometryEquiv.addLeft (resetOctadicCenter k i)).injective.mem_set_image]
  obtain ⟨u,rfl⟩ := (Homeomorph.smulOfNeZero (resetOctadicSide k)
    (resetOctadicSide_pos k).ne' : Ambient n ≃ₜ Ambient n).surjective x
  change resetOctadicSide k • u ∈ resetOctadicSide k • sweepUnitBase n ↔
    resetOctadicCenter k i + resetOctadicSide k • u ∈ resetOctadicCube k i
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ (resetOctadicSide_pos k).ne',
    smul_smul, inv_mul_cancel₀ (resetOctadicSide_pos k).ne', one_smul]
  change (∀ j : Fin n, |u j| < 1/2) ↔ ∀ j : Fin n,
    (i j : ℝ)*resetOctadicSide k <
      (resetOctadicCenter k i + resetOctadicSide k • u) j ∧
    (resetOctadicCenter k i + resetOctadicSide k • u) j <
      ((i j : ℝ)+1)*resetOctadicSide k
  apply forall_congr'
  intro j
  rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, resetOctadicCenter_apply, abs_lt]
  have hs := resetOctadicSide_pos k
  constructor
  · rintro ⟨hlo,hhi⟩
    constructor <;> nlinarith [mul_lt_mul_of_pos_right hlo hs, mul_lt_mul_of_pos_right hhi hs]
  · rintro ⟨hlo,hhi⟩
    constructor
    · by_contra! hbad
      nlinarith [mul_le_mul_of_nonneg_right hbad hs.le]
    · by_contra! hbad
      nlinarith [mul_le_mul_of_nonneg_right hbad hs.le]

private theorem resetFrameBasePoint_add_height (c : Ambient n) (u : Ambient (n+1)) :
    (resetFrameBasePoint c+u) (Fin.last n) = u (Fin.last n) := by
  simp [resetFrameBasePoint, PiLp.add_apply]

private theorem resetFrameBasePoint_add_drop (c : Ambient n) (u : Ambient (n+1)) :
    dropLast (resetFrameBasePoint c+u) = c+dropLast u := by
  apply WithLp.ofLp_injective 2
  funext j
  simp [dropLast, resetFrameBasePoint, PiLp.add_apply]

private theorem resetFrameFoot_shift (c : Ambient n) (u : Ambient (n+1)) :
    resetFrameFoot (resetFrameBasePoint c+u) = resetFrameBasePoint c+resetFrameFoot u := by
  have hz := resetFrameBasePoint_eq_of_height_zero (resetFrameBasePoint c+resetFrameFoot u)
    (by rw [resetFrameBasePoint_add_height, resetFrameFoot_height])
  rw [← resetFrameBasePoint_drop_eq_foot (resetFrameBasePoint c+u), resetFrameBasePoint_add_drop]
  simpa only [resetFrameBasePoint_add_drop, resetFrameFoot_drop] using hz

/-- Recenter the face isometry while preserving the original inward
normal. -/
def resetOctadicCenteredPose (pose : Ambient (n+1) ≃ᵢ Ambient (n+1))
    (k : ℕ) (i : Grid n) : Ambient (n+1) ≃ᵢ Ambient (n+1) :=
  (IsometryEquiv.addLeft (resetFrameBasePoint (resetOctadicCenter k i))).trans pose


theorem resetOctadicCenteredPose_apply (pose : Ambient (n+1) ≃ᵢ Ambient (n+1))
    (k : ℕ) (i : Grid n) (u : Ambient (n+1)) :
    resetOctadicCenteredPose pose k i u = pose (resetFrameBasePoint (resetOctadicCenter k i)+u) :=
  rfl

theorem resetOctadicCenteredPose_height (pose : Ambient (n+1) ≃ᵢ Ambient (n+1))
    (k : ℕ) (i : Grid n) (x : Ambient (n+1)) :
    resetFrameHeight (resetOctadicCenteredPose pose k i) x = resetFrameHeight pose x := by
  obtain ⟨u,rfl⟩ := (resetOctadicCenteredPose pose k i).surjective x
  rw [resetFrameHeight_pose, resetOctadicCenteredPose_apply, resetFrameHeight_pose,
    resetFrameBasePoint_add_height]

theorem resetOctadicCenteredPose_foot (pose : Ambient (n+1) ≃ᵢ Ambient (n+1))
    (k : ℕ) (i : Grid n) (u : Ambient (n+1)) :
    resetOctadicCenteredPose pose k i (resetFrameFoot u) =
      pose (resetFrameFoot (resetFrameBasePoint (resetOctadicCenter k i)+u)) := by
  rw [resetOctadicCenteredPose_apply, resetFrameFoot_shift]

/-- Centering the physical coordinates gives the literal disk
certificate on the centered and scaled copy of the unit face. -/
theorem MarkedResetFace.resetOctadicCentered {F : Set (Ambient (n+1))}
    {pose : Ambient (n+1) ≃ᵢ Ambient (n+1)} {k : ℕ} {i : Grid n} {clearance : ℝ}
    (h : MarkedResetFace F (resetOctadicCube k i) pose (resetOctadicSide k) clearance) :
    MarkedResetFace F (resetOctadicSide k • sweepUnitBase n)
      (resetOctadicCenteredPose pose k i) (resetOctadicSide k) clearance := by
  let Q := resetOctadicSide k • sweepUnitBase n
  let e := IsometryEquiv.addLeft (resetOctadicCenter k i)
  have hQ : e '' Q = resetOctadicCube k i := resetOctadicCube_centered k i
  have hC : e '' Qᶜ = (resetOctadicCube k i)ᶜ := by
    rw [← hQ]
    exact e.toEquiv.image_compl Q
  have hMem (u : Ambient (n+1)) (hu : dropLast u ∈ Q) :
      dropLast (resetFrameBasePoint (resetOctadicCenter k i)+u) ∈ resetOctadicCube k i := by
    rw [resetFrameBasePoint_add_drop, ← hQ]
    exact mem_image_of_mem e hu
  refine ⟨h.scale_pos, ?_, ?_⟩
  · intro u hu
    have hw := h.wall_le (resetFrameBasePoint (resetOctadicCenter k i)+u) (hMem u hu)
    change infDist (dropLast u) Qᶜ ≤ _
    rw [resetWall, resetFrameBasePoint_add_drop, ← hC] at hw
    change infDist (e (dropLast u)) (e '' Qᶜ) ≤ _ at hw
    rwa [Metric.infDist_image e.isometry] at hw
  · intro u hu x hx hx0
    rw [resetOctadicCenteredPose_foot] at hx
    exact h.disk _ (hMem u hu) x hx ((resetOctadicCenteredPose_height pose k i x).symm.trans hx0)



/-- Centering the basal coordinates preserves the complete physical
pyramid, including the depth measured to the actual face-cube wall. -/
theorem resetOctadicCentered_pyramid_image (pose : Ambient (n+1) ≃ᵢ Ambient (n+1))
    (k : ℕ) (i : Grid n) (b : ℝ) :
    resetOctadicCenteredPose pose k i ''
      resetDoublePyramid (resetOctadicSide k • sweepUnitBase n) b =
      pose '' resetDoublePyramid (resetOctadicCube k i) b := by
  let Q := resetOctadicSide k • sweepUnitBase n
  let c := resetOctadicCenter k i
  let e := IsometryEquiv.addLeft c
  let a := IsometryEquiv.addLeft (resetFrameBasePoint c)
  have hComp : e '' Qᶜ = (resetOctadicCube k i)ᶜ := by
    rw [← resetOctadicCube_centered k i]
    exact e.toEquiv.image_compl Q
  have hWall (u : Ambient (n+1)) : resetWall (resetOctadicCube k i) (a u) = resetWall Q u := by
    rw [resetWall, resetWall, ← hComp]
    change infDist (dropLast (resetFrameBasePoint c+u)) (e '' Qᶜ) = _
    rw [resetFrameBasePoint_add_drop]
    exact Metric.infDist_image e.isometry
  have hP (u : Ambient (n+1)) :
      a u ∈ resetDoublePyramid (resetOctadicCube k i) b ↔ u ∈ resetDoublePyramid Q b := by
    change |(resetFrameBasePoint c+u) (Fin.last n)| <
      b*resetWall (resetOctadicCube k i) (a u) ↔ |u (Fin.last n)| < b*resetWall Q u
    rw [resetFrameBasePoint_add_height,hWall]
  have hImages : pose '' (a '' resetDoublePyramid Q b) =
      (pose ∘ a) '' resetDoublePyramid Q b := by
    rw [image_image]
    rfl
  change (pose ∘ a) '' resetDoublePyramid Q b = pose '' resetDoublePyramid (resetOctadicCube k i) b
  rw [← hImages]
  apply congrArg (fun S : Set (Ambient (n+1)) ↦ pose '' S)
  ext y
  obtain ⟨u,rfl⟩ := a.surjective y
  rw [a.injective.mem_set_image,hP]


namespace TiltedTerminalSite

variable {C : Type*} {chart : C → TiltedTerminalChart n} {P : Set (Ambient n)}
    {parent : Ambient (n+1) ≃ᵢ Ambient (n+1)} {A : ℝ} {minLevel : ℕ}

/-- The selected terminal cube's exact width. -/
def width (s : TiltedTerminalSite chart P parent A minLevel) : ℝ :=
  resetOctadicSide s.1.2.1

/-- The selected terminal cube's physical centered affine coordinates. -/
def centeredPose (s : TiltedTerminalSite chart P parent A minLevel) :
    Ambient (n+1) ≃ᵢ Ambient (n+1) :=
  resetOctadicCenteredPose (chart s.1.1).pose s.1.2.1 s.1.2.2

theorem center_mem_chart (s : TiltedTerminalSite chart P parent A minLevel) (hA : 0 < A) :
    resetOctadicCenter s.1.2.1 s.1.2.2 ∈ (chart s.1.1).patch := by
  have hclr := (s.2.1.2 _ (resetOctadicCenter_mem s.1.2.1 s.1.2.2)).trans (min_le_left _ _)
  by_contra h
  rw [infDist_zero_of_mem h] at hclr
  exact (not_lt_of_ge hclr) (mul_pos hA (resetOctadicSide_pos _))

/-- Bounded face footprints and the actual octadic mesh give finiteness
of all physical terminal sites at or above a fixed positive width. -/
theorem finite_width_ge [Finite C] (hA : 0 < A)
    (R : ℝ) (_hR : 0 ≤ R)
    (hPatch : ∀ c x, x ∈ (chart c).patch → ∀ j : Fin n, |x j| ≤ R)
    {u : ℝ} (hu : 0 < u) :
    {s : TiltedTerminalSite chart P parent A minLevel | u ≤ s.width}.Finite := by
  let S := {s : TiltedTerminalSite chart P parent A minLevel | u ≤ s.width}
  have ht : Tendsto resetOctadicSide atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp ht).2 u hu)
  let L : ℤ := ⌈R/u+1⌉
  have hLf : ((L : ℤ) : ℝ) ≥ R/u+1 := Int.le_ceil _
  have hFin : ((Set.univ : Set C) ×ˢ ({k | k ≤ N} ×ˢ (Set.pi univ
      (fun _ : Fin n ↦ Set.Icc (-L) L)))).Finite :=
    finite_univ.prod ((finite_le_nat N).prod (Set.Finite.pi fun _ ↦ Set.finite_Icc _ _))
  apply Set.Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
  apply hFin.subset
  rintro _ ⟨s,hs,rfl⟩
  have hs' : u ≤ resetOctadicSide s.1.2.1 := hs
  refine ⟨mem_univ _, ?_, ?_⟩
  · change s.1.2.1 ≤ N
    by_contra! hk
    exact (not_lt_of_ge hs') (hN _ hk.le)
  · intro j _
    have hc := hPatch s.1.1 _ (center_mem_chart s hA) j
    rw [resetOctadicCenter_apply, abs_mul, abs_of_pos (resetOctadicSide_pos _)] at hc
    have hIdx : |(s.1.2.2 j : ℝ)+1/2| ≤ R/u := (le_div_iff₀ hu).mpr
      ((mul_le_mul_of_nonneg_left hs' (abs_nonneg _)).trans hc)
    obtain ⟨hLo,hHi⟩ := abs_le.mp hIdx
    constructor
    · exact_mod_cast (by linarith : -(L : ℝ) ≤ (s.1.2.2 j : ℝ))
    · exact_mod_cast (by linarith : (s.1.2.2 j : ℝ) ≤ (L : ℝ))



/-- A finite family of bounded relative patches bounds both its chart
coordinates and the physical centers of all admissible octadic sites. -/
theorem exists_patch_center_bounds [Finite C] (hA : 0 < A)
    (hPatch : ∀ c, Bornology.IsBounded (chart c).patch) :
    ∃ F > 0, ∃ B > 0,
      (∀ c x, x ∈ (chart c).patch → ∀ j : Fin n, |x j| ≤ F) ∧
      (∀ s : TiltedTerminalSite chart P parent A minLevel, ‖s.centeredPose 0‖ ≤ B) := by
  have hUnion : Bornology.IsBounded (⋃ c, (chart c).patch) :=
    Bornology.isBounded_iUnion.mpr hPatch
  obtain ⟨F,hF,hFN⟩ := hUnion.exists_pos_norm_le
  have hBase : Isometry (@resetFrameBasePoint n) := Isometry.of_dist_eq fun x y ↦ by
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_castSucc]
    simp [resetFrameBasePoint]
  have hBdd : Bornology.IsBounded (⋃ c, (chart c).physicalPatch) :=
    Bornology.isBounded_iUnion.mpr fun c ↦
      ((chart c).pose.isometry.comp hBase).lipschitz.isBounded_image (hPatch c)
  obtain ⟨B,hB,hBN⟩ := hBdd.exists_pos_norm_le
  refine ⟨F,hF,B,hB,?_,?_⟩
  · intro c x hx j
    exact ((Real.norm_eq_abs _).symm ▸ PiLp.norm_apply_le x j).trans
      (hFN x (mem_iUnion_of_mem c hx))
  · intro s
    apply hBN
    apply mem_iUnion_of_mem s.1.1
    refine ⟨resetOctadicCenter s.1.2.1 s.1.2.2, center_mem_chart s hA,?_⟩
    simp [centeredPose, resetOctadicCenteredPose_apply]

/-- For a fixed physical prototype the terminal chart centers, scales and
normal orientations define an actual reset motion on the one-point
parameter space. -/
def fixedResetMotion [Finite C] (hA : 0 < A) (hLevel : 0 < minLevel)
    (cap : Set (Ambient (n+1))) (hOpen : IsOpen cap)
    {R F B : ℝ} (hR : 0 ≤ R) (hF : 0 ≤ F) (hB : 0 ≤ B)
    (hCap : ∀ x ∈ cap, ‖x‖ ≤ R)
    (hPatch : ∀ c x, x ∈ (chart c).patch → ∀ j : Fin n, |x j| ≤ F)
    (hCenters : ∀ s : TiltedTerminalSite chart P parent A minLevel, ‖s.centeredPose 0‖ ≤ B) :
    ResetMotion (n+1) Unit (TiltedTerminalSite chart P parent A minLevel) where
  base := upperHalfSpace n
  open_base := isOpen_upperHalfSpace n
  base_nonempty := ⟨horizontalLayer 1 0, by
    change 0 < (horizontalLayer 1 (0 : Ambient n)) (Fin.last n)
    rw [horizontalLayer_height]
    norm_num⟩
  prototype := cap
  open_prototype := hOpen
  amplitude := fun _ ↦ 1
  continuous_amplitude := continuous_const
  amplitude_bounds := fun _ ↦ ⟨zero_le_one, le_rfl⟩
  offset := fun _ s ↦ s.centeredPose 0
  continuous_offset := fun _ ↦ continuous_const
  turn := fun s ↦ s.centeredPose.toRealAffineIsometryEquiv.linearIsometryEquiv
  ratio := fun _ s ↦ s.width
  continuous_ratio := fun _ ↦ continuous_const
  contraction := resetOctadicSide minLevel
  contraction_nonneg := (resetOctadicSide_pos _).le
  contraction_lt_one := by
    unfold resetOctadicSide
    exact pow_lt_one₀ (by norm_num) (by norm_num) hLevel.ne'
  ratio_bounds := fun _ s ↦ ⟨(resetOctadicSide_pos _).le, s.side_le_cutoff⟩
  finite_large_labels := by
    intro u hu
    refine (finite_width_ge hA F hF hPatch hu).subset ?_
    rintro s ⟨_,hs⟩
    exact hs
  offsetBound := B
  offsetBound_nonneg := hB
  offset_bound := fun _ ↦ hCenters
  prototypeRadius := R
  prototypeRadius_nonneg := hR
  prototype_bound := hCap
  foot := resetFrameFoot
  heightBound := R
  heightBound_nonneg := hR
  foot_bound := by
    intro z hz
    rw [resetFrameFoot, dist_comm, resetFrame_normal_dist]
    exact ((Real.norm_eq_abs _).symm ▸ PiLp.norm_apply_le z (Fin.last n)).trans (hCap z hz)



section FixedResetMotion

variable [Finite C] (hA : 0 < A) (hLevel : 0 < minLevel)
    (cap : Set (Ambient (n+1))) (hOpen : IsOpen cap)
    {R F B : ℝ} (hR : 0 ≤ R) (hF : 0 ≤ F) (hB : 0 ≤ B)
    (hCap : ∀ x ∈ cap, ‖x‖ ≤ R)
    (hPatchBox : ∀ c x, x ∈ (chart c).patch → ∀ j : Fin n, |x j| ≤ F)
    (hCenters : ∀ s : TiltedTerminalSite chart P parent A minLevel, ‖s.centeredPose 0‖ ≤ B)

local notation "G" => fixedResetMotion hA hLevel cap hOpen hR hF hB hCap hPatchBox hCenters

theorem fixedResetMotion_piece_nil : (G).piece () [] = cap := by
  change motionPiece ((LinearIsometryEquiv.refl ℝ _) '' cap) 0 (1*1) = cap
  simp [motionPiece]

theorem fixedResetMotion_siteWidth
    (s : TiltedTerminalSite chart P parent A minLevel) :
    (G).siteWidth () [s] = s.width := by
  rw [ResetMotion.siteWidth_cons, ResetMotion.siteWidth_nil, mul_one]
  rfl

theorem fixedResetMotion_placedWordPose
    (s : TiltedTerminalSite chart P parent A minLevel) :
    (G).placedWordPose () [s] = s.centeredPose := by
  apply IsometryEquiv.ext
  intro x
  have hOffset : (G).wordMap () [s] 0 = s.centeredPose 0 := by
    change s.centeredPose 0 + s.width • s.centeredPose.toRealAffineIsometryEquiv.linearIsometryEquiv 0 = _
    simp
  have hTurn : (G).wordTurn [s] = s.centeredPose.toRealAffineIsometryEquiv.linearIsometryEquiv := by
    ext z
    rfl
  have hMap := s.centeredPose.toRealAffineIsometryEquiv.map_vadd (0 : Ambient (n+1)) x
  change s.centeredPose (x+0) =
    s.centeredPose.toRealAffineIsometryEquiv.linearIsometryEquiv x + s.centeredPose 0 at hMap
  change (G).wordMap () [s] 0 + (G).wordTurn [s] x = _
  rw [hOffset,hTurn]
  exact (add_comm (s.centeredPose 0) _).trans (by simpa only [add_zero] using hMap.symm)


theorem fixedResetMotion_placedWord_support
    (s : TiltedTerminalSite chart P parent A minLevel) (b : ℝ) :
    (G).placedWord () (fun i ↦ resetOctadicSide_pos i.1.2.1) [s] ''
      resetDoublePyramid (sweepUnitBase n) b = s.support b := by
  refine ((G).placedWord_unitSupport_eq () (fun i ↦ resetOctadicSide_pos i.1.2.1) [s] b).trans ?_
  rw [fixedResetMotion_placedWordPose, fixedResetMotion_siteWidth]
  exact resetOctadicCentered_pyramid_image _ _ _ _

end FixedResetMotion

private theorem octadic_shifted_drop_mem (k : ℕ) (i : Grid n) (x : Ambient (n+1))
    (hx : dropLast x ∈ resetOctadicSide k • sweepUnitBase n) :
    dropLast (resetFrameBasePoint (resetOctadicCenter k i)+x) ∈ resetOctadicCube k i := by
  rw [resetFrameBasePoint_add_drop, ← resetOctadicCube_centered k i]
  exact ⟨dropLast x,hx,rfl⟩

private theorem cube_point_mem_patch
    (s : TiltedTerminalSite chart P parent A minLevel) (hA : 0 < A) {v : Ambient n}
    (hv : v ∈ resetOctadicCube s.1.2.1 s.1.2.2) : v ∈ (chart s.1.1).patch := by
  have hclr := (s.2.1.2 _ hv).trans (min_le_left _ _)
  by_contra h
  rw [infDist_zero_of_mem h] at hclr
  exact (not_lt_of_ge hclr) (mul_pos hA (resetOctadicSide_pos _))

/-- Centering does not move the marked feet in the actual domain.
Distinct chart patches and maximal relative cubes therefore give
distinct physical feet for distinct terminal sites. -/
theorem centeredFeet_ne (hA : 0 < A)
    (hDistinct : Pairwise fun c c' => Disjoint (chart c).physicalPatch (chart c').physicalPatch)
    {s t : TiltedTerminalSite chart P parent A minLevel} (hst : s ≠ t)
    (u v : Ambient (n+1)) (hu : dropLast u ∈ s.width • sweepUnitBase n)
    (hv : dropLast v ∈ t.width • sweepUnitBase n) :
    s.centeredPose (resetFrameFoot u) ≠ t.centeredPose (resetFrameFoot v) := by
  let u' := resetFrameBasePoint (resetOctadicCenter s.1.2.1 s.1.2.2)+u
  let v' := resetFrameBasePoint (resetOctadicCenter t.1.2.1 t.1.2.2)+v
  have hu' : dropLast u' ∈ resetOctadicCube s.1.2.1 s.1.2.2 :=
    octadic_shifted_drop_mem _ _ _ hu
  have hv' : dropLast v' ∈ resetOctadicCube t.1.2.1 t.1.2.2 :=
    octadic_shifted_drop_mem _ _ _ hv
  intro he
  rw [centeredPose, centeredPose, resetOctadicCenteredPose_foot, resetOctadicCenteredPose_foot] at he
  change (chart s.1.1).pose (resetFrameFoot u') = (chart t.1.1).pose (resetFrameFoot v') at he
  by_cases hChart : s.1.1 = t.1.1
  · rw [hChart] at he
    have hProj := congrArg dropLast ((chart t.1.1).pose.injective he)
    rw [resetFrameFoot_drop, resetFrameFoot_drop] at hProj
    have hs : ResetOctadicMaximal (resetOctadicClearance (chart t.1.1).patchᶜ P (chart t.1.1).pose parent)
        A minLevel s.1.2.1 s.1.2.2 := by simpa only [← hChart] using s.2
    have hLabel : (s.1.2.1,s.1.2.2) ≠ (t.1.2.1,t.1.2.2) :=
      fun h ↦ hst (Subtype.ext (Prod.ext hChart h))
    exact Set.disjoint_left.mp (resetOctadicMaximal_disjoint hs t.2 hLabel) hu' (hProj ▸ hv')
  · have hs : (chart s.1.1).pose (resetFrameFoot u') ∈ (chart s.1.1).physicalPatch :=
      ⟨dropLast u', cube_point_mem_patch s hA hu', by simp⟩
    have ht : (chart t.1.1).pose (resetFrameFoot v') ∈ (chart t.1.1).physicalPatch :=
      ⟨dropLast v', cube_point_mem_patch t hA hv', by simp⟩
    exact Set.disjoint_left.mp (hDistinct hChart) hs (he.symm ▸ ht)



/-- The literal relative octadic site, with its positive normal chosen
on the old phase, supplies all three local placement data in the
normalized recursive unit chart. -/
theorem centered_unitResetSiteMarking
    {P : Set (Ambient n)} {parent : Ambient (n+1) ≃ᵢ Ambient (n+1)}
    {A : ℝ} {minLevel : ℕ}
    {X : Type*} [TopologicalSpace X]
    {G : ResetMotion (n+1) X (TiltedTerminalSite chart P parent A minLevel)} {t : X}
    (hRoot : P = sweepUnitBase n) (hParent : parent = IsometryEquiv.refl _)
    (hn : 0 < n) (hA : 0 < A) {b η₀ : ℝ} (hb : 0 < b)
    (s : TiltedTerminalSite chart P parent A minLevel)
    (hWidth : G.siteWidth t [s] = s.width) (hPose : G.placedWordPose t [s] = s.centeredPose)
    (hPatch : ∀ c, (chart c).physicalPatch ⊆ frontier (G.base ∪ G.piece t []))
    (hThin : ∀ x ∈ (chart s.1.1).physicalPatch,
      |x (Fin.last n)| ≤ η₀*resetWall (sweepUnitBase n) x)
    (hSide : ∀ u, dropLast u ∈ resetOctadicCube s.1.2.1 s.1.2.2 →
      (chart s.1.1).pose (down (resetFrameFoot u) (-(b*s.width))) ∈ G.base ∪ G.piece t []) :
    UnitResetSiteMarking G t s A A b η₀ := by
  subst P
  subst parent
  have hShift (u : Ambient (n+1)) (hu : dropLast u ∈ s.width • sweepUnitBase n) :
      dropLast (resetFrameBasePoint (resetOctadicCenter s.1.2.1 s.1.2.2)+u) ∈
        resetOctadicCube s.1.2.1 s.1.2.2 :=
    octadic_shifted_drop_mem _ _ _ hu
  have hFoot (u : Ambient (n+1)) :
      s.centeredPose (resetFrameFoot u) =
        (chart s.1.1).pose (resetFrameFoot (resetFrameBasePoint (resetOctadicCenter s.1.2.1 s.1.2.2)+u)) :=
    resetOctadicCenteredPose_foot _ _ _ _
  constructor
  · rw [hWidth,hPose]
    exact (s.markedFace hn hPatch).resetOctadicCentered
  · intro u hu
    rw [hWidth] at hu
    rw [hWidth,hPose]
    let v := resetFrameBasePoint (resetOctadicCenter s.1.2.1 s.1.2.2)+u
    let p := resetFrameFoot v
    let x := (chart s.1.1).pose (down p (-(b*s.width)))
    have hs : 0 < s.width := resetOctadicSide_pos _
    have hbs := mul_pos hb hs
    refine ⟨x, ?_, hSide v (hShift u hu), ?_⟩
    · rw [hFoot, mem_ball]
      change dist ((chart s.1.1).pose (down p (-(b*s.width)))) ((chart s.1.1).pose p) < _
      rw [(chart s.1.1).pose.dist_eq, resetFrame_normal_dist, abs_neg, abs_of_pos hbs]
      linarith
    · rw [centeredPose, resetOctadicCenteredPose_height]
      simpa only [x, resetFrameHeight_pose, down_last, p, resetFrameFoot_height, zero_sub,
        neg_neg] using hbs
  · intro u hu
    rw [hWidth] at hu
    rw [hWidth,hPose]
    dsimp only
    rw [hFoot]
    let v := resetFrameBasePoint (resetOctadicCenter s.1.2.1 s.1.2.2)+u
    have hv : dropLast v ∈ resetOctadicCube s.1.2.1 s.1.2.2 := hShift u hu
    change |((chart s.1.1).pose (resetFrameFoot v)) (Fin.last n)| ≤
        η₀*resetWall (sweepUnitBase n) ((chart s.1.1).pose (resetFrameFoot v)) ∧
      A*s.width ≤ resetWall (sweepUnitBase n) ((chart s.1.1).pose (resetFrameFoot v))
    have hvPatch : (chart s.1.1).pose (resetFrameFoot v) ∈ (chart s.1.1).physicalPatch :=
      ⟨dropLast v,cube_point_mem_patch s hA hv,by simp⟩
    refine ⟨hThin _ hvPatch,?_⟩
    have h := (s.2.1.2 (dropLast v) hv).trans (min_le_right _ _)
    rw [resetFrameBasePoint_drop_eq_foot] at h
    exact h



section TerminalPredecessor

variable [Finite C] {chart : C → TiltedTerminalChart n} {A : ℝ} {minLevel : ℕ}
variable (hA : 0 < A) (hLevel : 0 < minLevel)
    (cap : Set (Ambient (n+1))) (hOpen : IsOpen cap)
    {R F B : ℝ} (hR : 0 ≤ R) (hF : 0 ≤ F) (hB : 0 ≤ B)
    (hCap : ∀ x ∈ cap, ‖x‖ ≤ R)
    (hPatchBox : ∀ c x, x ∈ (chart c).patch → ∀ j : Fin n, |x j| ≤ F)
    (hCenters : ∀ s : TiltedTerminalSite chart (sweepUnitBase n) (IsometryEquiv.refl _) A minLevel,
      ‖s.centeredPose 0‖ ≤ B)

local notation "G" => fixedResetMotion hA hLevel cap hOpen hR hF hB hCap hPatchBox hCenters

/-- A bounded marked terminal prototype in its literal octadic lattice
defines a fixed positive-amplitude predecessor with actual uniform
width cutoffs, compact perturbation and positive finite-pole aperture
mass. The geometry uses the assigned inward side of each marked disk. -/
theorem fixedResetMotion_sweepPredecessor
    (hn : 0 < n) {η₀ η b K M ε : ℝ} (hη : 0 < η) (hηb : 2*η < b)
    (hη₀ : η₀ < η) (hFit : b ≤ ((η-η₀)/(1+η))*A)
    (hDisk : (1+2*K)*(2*b) ≤ A)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hε : 0 ≤ ε)
    (hεK : ε ≤ 1/(16*K^2))
    (hResetSmall : 2*(4*η*(1+b)/(b-η)) ≤ 1)
    (hsmall : (4*η*(1+b)/(b-η))*(2*M) ≤ ε)
    (hModel : UniformPhaseModel (upperHalfSpace n ∪ cap) K)
    (hPiece : cap ⊆ resetDoublePyramid (sweepUnitBase n) b)
    (hGen : cap \ upperHalfSpace n ⊆ closedThinPyramid 0 1 η)
    (hPatch : ∀ c, (chart c).physicalPatch ⊆ frontier (upperHalfSpace n ∪ cap))
    (hThin : ∀ c x, x ∈ (chart c).physicalPatch →
      |x (Fin.last n)| ≤ η₀*resetWall (sweepUnitBase n) x)
    (hDistinct : Pairwise fun c c' => Disjoint (chart c).physicalPatch (chart c').physicalPatch)
    (hSide : ∀ (s : TiltedTerminalSite chart (sweepUnitBase n) (IsometryEquiv.refl _) A minLevel)
      u, dropLast u ∈ resetOctadicCube s.1.2.1 s.1.2.2 →
      (chart s.1.1).pose (down (resetFrameFoot u) (-(b*s.width))) ∈ upperHalfSpace n ∪ cap) :
    ∃ L : ℝ, 3 ≤ L ∧ SweepPredecessorGeometry (G) () L η ∧
      (∀ z ∈ frontier ((G).fluid ()), ∀ r > 0, ∃ V : Set (Ambient (n+1)),
        UniformPhaseModel V K ∧ BilateralPhaseComparison ((G).fluid ()) V (ball z (M*r)) (ε*r)) ∧
      IsCompact (closure ((G).fluid () \ upperHalfSpace n)) ∧
      (∀ bA : ℝ, 0 < bA → η/2 ≤ bA/8 → ∀ p ∈ upperHalfSpace n,
        harmonicMeasure ((G).fluid ()) p (rootDoublePyramid 0 1 bA) ≠ 0) := by
  have hBase : (G).base = upperHalfSpace n := rfl
  have hCapPiece : (G).piece () [] = cap :=
    fixedResetMotion_piece_nil hA hLevel cap hOpen hR hF hB hCap hPatchBox hCenters
  have hP : (G).base ∪ (G).piece () [] = upperHalfSpace n ∪ cap :=
    congrArg₂ (· ∪ ·) hBase hCapPiece
  have hMarks (s : TiltedTerminalSite chart (sweepUnitBase n) (IsometryEquiv.refl _) A minLevel) :
      UnitResetSiteMarking (G) () s A A b η₀ :=
    centered_unitResetSiteMarking rfl rfl hn hA (by linarith) s
      (fixedResetMotion_siteWidth hA hLevel cap hOpen hR hF hB hCap hPatchBox hCenters s)
      (fixedResetMotion_placedWordPose hA hLevel cap hOpen hR hF hB hCap hPatchBox hCenters s)
      (by rw [hP]; exact hPatch) (hThin s.1.1) (by rw [hP]; exact hSide s)
  refine (G).exists_sweepPredecessorGeometry_of_unit_marks () hn hBase
    (fun _ ↦ resetOctadicSide_pos _) hη hηb hη₀ hFit hDisk hK hM hε hεK hResetSmall hsmall
    (hP.symm ▸ hModel) (hCapPiece.symm ▸ hPiece) (hCapPiece.symm ▸ hGen) hMarks ?_
  intro i j hij u v hu hv
  rw [fixedResetMotion_siteWidth] at hu hv
  rw [fixedResetMotion_placedWordPose, fixedResetMotion_placedWordPose]
  exact centeredFeet_ne hA hDistinct hij u v hu hv

end TerminalPredecessor


end TiltedTerminalSite


end

end ABG5
