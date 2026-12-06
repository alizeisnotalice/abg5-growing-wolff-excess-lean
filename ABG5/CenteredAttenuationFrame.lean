module

public import ABG5.CenteredAttenuationGeometry
public import ABG5.TiltedAttenuationRootLaw

/-! The physical varying reset placement for the clipping-stable frame. -/

@[expose] public section

namespace ABG5

open Harmonic Set Metric Filter
open scoped Pointwise Topology

noncomputable section

local notation "Amplitude" => Icc (0 : ℝ) 1

variable {d : ℕ}

/-- Subtracting the fixed root midpoint turns the physical centripetal
attenuation into a genuine origin-centered homothety. -/
theorem centralAttenuationPlacement_sub_rootCenter (x : ℝ) (z : Ambient (d+1)) :
    centralAttenuationPlacement x z - attenuationUnitCenter d =
      x • (z-attenuationUnitCenter d) := by
  apply WithLp.ofLp_injective 2
  funext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp [centralAttenuationPlacement, attenuationUnitCenter, resetFrameBasePoint,
      horizontalLayer, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  · simp [centralAttenuationPlacement, attenuationUnitCenter, resetFrameBasePoint,
      horizontalLayer, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      initialFrameOffset]
    ring

section Flat

variable [NeZero d]

/-- The unclipped center in the literal unit frame coordinates. -/
def attenuationFrameRelativeCenter (x : ℝ) (i : AttenuationFlatSite d) : Ambient d :=
  let b := initialFrameBox x i.1.val
  WithLp.toLp 2 (frameCubeAt b i.2.1).corner +
    frameCubeSide b i.2.1 • terminalSiteCenter i.2.2.1 i.2.2.2

theorem continuous_attenuationFrameRelativeCenter (i : AttenuationFlatSite d) :
    Continuous (fun x : ℝ ↦ attenuationFrameRelativeCenter x i) := by
  apply Continuous.add
  · exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
      (continuous_frameCubeAt (continuous_initialFrameBox i.1.val) i.2.1).corner j)
  · exact (continuous_frameCubeSide (continuous_initialFrameBox i.1.val) i.2.1).smul continuous_const

/-- Every positive raw frame center is already in its genuine open
frame box, and hence in the global unit cube. -/
theorem attenuationFrameRelativeCenter_mem_raw {x A : ℝ} (hA : 0 < A)
    {L : ℕ} (i : AttenuationFlatSite d)
    (hMax : FrameWhitneyMaximal L i.2.2.1 i.2.2.2 A)
    (hs : 0 < frameCubeSide (initialFrameBox x i.1.val) i.2.1) :
    (attenuationFrameRelativeCenter x i).ofLp ∈
      frameInterior (frameCubeAt (initialFrameBox x i.1.val) i.2.1) := by
  have hCenter : terminalSiteCenter i.2.2.1 i.2.2.2 =
      resetOctadicCenter i.2.2.1 i.2.2.2 := rfl
  have hMem := resetOctadicCenter_mem i.2.2.1 i.2.2.2
  rw [← hCenter] at hMem
  have hW : terminalSiteCenter i.2.2.1 i.2.2.2 ∈ frameUnitOpenCube d := by
    by_contra he
    have hh := hMax.1.2 _ hMem
    change A*resetOctadicSide i.2.2.1 ≤
      infDist (terminalSiteCenter i.2.2.1 i.2.2.2) (frameUnitOpenCube d)ᶜ at hh
    rw [infDist_zero_of_mem he] at hh
    exact (mul_pos hA (resetOctadicSide_pos _)).not_ge hh
  intro j
  have hLo := mul_pos hs (hW j).1
  have hHi := mul_lt_mul_of_pos_left (hW j).2 hs
  change (frameCubeAt (initialFrameBox x i.1.val) i.2.1).corner j <
      (frameCubeAt (initialFrameBox x i.1.val) i.2.1).corner j +
        frameCubeSide (initialFrameBox x i.1.val) i.2.1 * terminalSiteCenter i.2.2.1 i.2.2.2 j ∧
    (frameCubeAt (initialFrameBox x i.1.val) i.2.1).corner j +
        frameCubeSide (initialFrameBox x i.1.val) i.2.1 * terminalSiteCenter i.2.2.1 i.2.2.2 j <
      (frameCubeAt (initialFrameBox x i.1.val) i.2.1).corner j +
        frameCubeSide (initialFrameBox x i.1.val) i.2.1
  constructor <;> linarith

def attenuationClampToUnit (u : Ambient d) : Ambient d :=
  WithLp.toLp 2 fun j ↦ max 0 (min 1 (u j))

private theorem continuous_attenuationClampToUnit : Continuous (@attenuationClampToUnit d) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
    continuous_const.max (continuous_const.min (PiLp.continuous_apply 2 _ j)))

private theorem clampToUnit_eq_of_mem {u : Ambient d} (hu : u ∈ frameUnitOpenCube d) :
    attenuationClampToUnit u = u := by
  apply WithLp.ofLp_injective 2
  funext j
  change max 0 (min 1 (u j)) = u j
  rw [min_eq_right (hu j).2.le,max_eq_right (hu j).1.le]

private theorem continuous_frameBasePoint : Continuous (@resetFrameBasePoint d) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro j
  refine Fin.lastCases ?_ (fun k ↦ ?_) j
  · simpa only [Fin.snoc_last] using (continuous_const (X := Ambient d) (y := (0 : ℝ)))
  · simpa only [Fin.snoc_castSucc] using PiLp.continuous_apply 2 _ k

/-- Clipping off the root's closed coordinate box keeps all dead call
offsets bounded while retaining the same formula continuously through
the clipping ties. -/
def attenuationFrameCenteredOffset (x : ℝ) (i : AttenuationFlatSite d) : Ambient (d+1) :=
  resetFrameBasePoint (attenuationClampToUnit (attenuationFrameRelativeCenter x i)) - attenuationUnitCenter d

theorem continuous_attenuationFrameCenteredOffset (i : AttenuationFlatSite d) :
    Continuous (fun x : ℝ ↦ attenuationFrameCenteredOffset x i) :=
  (continuous_frameBasePoint.comp
    (continuous_attenuationClampToUnit.comp (continuous_attenuationFrameRelativeCenter i))).sub continuous_const

theorem attenuationFrameCenteredOffset_eq_of_active {x A : ℝ} (hx : x ∈ Amplitude) (hA : 0 < A)
    {L : ℕ} (i : AttenuationFlatSite d)
    (hMax : FrameWhitneyMaximal L i.2.2.1 i.2.2.2 A)
    (hs : 0 < frameCubeSide (initialFrameBox x i.1.val) i.2.1) :
    attenuationFrameCenteredOffset x i =
      resetFrameBasePoint (attenuationFrameRelativeCenter x i) - attenuationUnitCenter d := by
  have hRaw := attenuationFrameRelativeCenter_mem_raw hA i hMax hs
  have hInitial := frameInterior_cube_subset (initialFrameBox_width_nonneg hx i.1.val) i.2.1 hRaw
  have hRoot : resetFrameBasePoint (attenuationFrameRelativeCenter x i) ∈
      frameCylinder (initialRootBox d) := by
    apply initialFrameCylinder_subset_root hx i.1.val
    change (dropLast (resetFrameBasePoint (attenuationFrameRelativeCenter x i))).ofLp ∈
      frameInterior (initialFrameBox x i.1.val)
    rwa [resetFrameBasePoint_drop]
  have hU : attenuationFrameRelativeCenter x i ∈ frameUnitOpenCube d := by
    change (dropLast (resetFrameBasePoint (attenuationFrameRelativeCenter x i))).ofLp ∈
      frameInterior (initialRootBox d) at hRoot
    rw [resetFrameBasePoint_drop] at hRoot
    intro j
    simpa [initialRootBox] using hRoot j
  rw [attenuationFrameCenteredOffset,clampToUnit_eq_of_mem hU]

theorem exists_bound_attenuationFrameCenteredOffset :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, ∀ i : AttenuationFlatSite d,
      ‖attenuationFrameCenteredOffset x i‖ ≤ B := by
  let Q : Set (Ambient d) := WithLp.toLp 2 '' Set.pi univ (fun _ : Fin d ↦ Icc (0 : ℝ) 1)
  have hQ : IsCompact Q := (isCompact_univ_pi (fun _ : Fin d ↦ isCompact_Icc)).image
    (PiLp.continuous_toLp 2 _)
  let f := fun p : Ambient d ↦ resetFrameBasePoint p - attenuationUnitCenter d
  have hF : IsCompact (f '' Q) := hQ.image (continuous_frameBasePoint.sub continuous_const)
  obtain ⟨B,hB,hNorm⟩ := hF.isBounded.exists_pos_norm_le
  refine ⟨B,hB,fun x i ↦ hNorm _ ?_⟩
  refine ⟨attenuationClampToUnit (attenuationFrameRelativeCenter x i), ?_, rfl⟩
  refine ⟨_, ?_, rfl⟩
  intro j _
  change max 0 (min 1 (attenuationFrameRelativeCenter x i j)) ∈ Icc (0 : ℝ) 1
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

end Flat


section Motion

variable {n : ℕ} {Sites Edges Faces : Type*} {A L : ℝ}
    {prototype : FixedTerminalPrototype (n+1) Sites Edges L}

/-- Literal centered offsets, with the frame's bounded clipping and the
homothety on tilted central sites kept at the same labels. -/
def attenuationCenteredOffset (center : Sites → Ambient (n+1+1))
    (x : ℝ) : AttenuationLabel (n+1) Sites → Ambient (n+1+1)
  | .inl i => attenuationFrameCenteredOffset x i
  | .inr i => x • (center i - attenuationUnitCenter (n+1))

def attenuationCenteredTurn (turn : Sites → Ambient (n+1+1) ≃ₗᵢ[ℝ] Ambient (n+1+1)) :
    AttenuationLabel (n+1) Sites → Ambient (n+1+1) ≃ₗᵢ[ℝ] Ambient (n+1+1)
  | .inl _ => LinearIsometryEquiv.refl ℝ _
  | .inr i => turn i

theorem continuous_attenuationCenteredOffset (center : Sites → Ambient (n+1+1))
    (i : AttenuationLabel (n+1) Sites) :
    Continuous (fun x : ℝ ↦ attenuationCenteredOffset center x i) := by
  cases i with
  | inl j => exact continuous_attenuationFrameCenteredOffset j
  | inr j => exact continuous_id.smul continuous_const

/-- The varying G26 clock and exact site coordinates define a motion on
the entire closed attenuation interval, including all dormant calls. -/
def centeredAttenuationMotion [Fintype Faces]
    (packing : FixedTerminalFacePacking prototype Faces)
    (hA : 0 < A) (minLevel : ℕ)
    (cap : Set (Ambient (n+1+1))) (hOpen : IsOpen cap)
    (center : Sites → Ambient (n+1+1))
    (turn : Sites → Ambient (n+1+1) ≃ₗᵢ[ℝ] Ambient (n+1+1))
    {R B C q : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hCap : ∀ x ∈ cap, ‖x‖ ≤ R)
    (hFlatBound : ∀ x : ℝ, ∀ i : AttenuationFlatSite (n+1), ‖attenuationFrameCenteredOffset x i‖ ≤ B)
    (hCenterBound : ∀ i, ‖center i - attenuationUnitCenter (n+1)‖ ≤ C)
    (hq : q < 1) (hSides : ∀ i, prototype.side i ∈ Icc (0 : ℝ) q)
    (hLevel : resetOctadicSide minLevel ≤ q) :
    ResetMotion (n+1+1) Amplitude (AttenuationLabel (n+1) Sites) where
  base := upperHalfSpace (n+1)
  open_base := isOpen_upperHalfSpace (n+1)
  base_nonempty := ⟨horizontalLayer 1 0,by
    change 0 < (horizontalLayer 1 (0 : Ambient (n+1))) (Fin.last (n+1))
    rw [horizontalLayer_height]
    norm_num⟩
  prototype := cap
  open_prototype := hOpen
  amplitude := Subtype.val
  continuous_amplitude := continuous_subtype_val
  amplitude_bounds := Subtype.property
  offset := fun x ↦ attenuationCenteredOffset center x.val
  continuous_offset := fun i ↦ (continuous_attenuationCenteredOffset center i).comp continuous_subtype_val
  turn := attenuationCenteredTurn turn
  ratio := fun x ↦ attenuationClockSide prototype A minLevel x.val
  continuous_ratio := fun i ↦
    (continuous_attenuationClockSide prototype A minLevel i).comp continuous_subtype_val
  contraction := q
  contraction_nonneg := (resetOctadicSide_pos _).le.trans hLevel
  contraction_lt_one := hq
  ratio_bounds := fun x i ↦ attenuationClockSide_mem_Icc prototype x.property hSides A minLevel hLevel i
  finite_large_labels := (attenuationClockSide_uniform_count packing hA minLevel).1
  offsetBound := B+C
  offsetBound_nonneg := add_nonneg hB hC
  offset_bound := by
    intro x i
    cases i with
    | inl j =>
        exact (hFlatBound x.val j).trans (le_add_of_nonneg_right hC)
    | inr j =>
        change ‖x.val • (center j - attenuationUnitCenter (n+1))‖ ≤ B+C
        rw [norm_smul,Real.norm_of_nonneg x.property.1]
        exact ((mul_le_of_le_one_left (norm_nonneg _) x.property.2).trans
          (hCenterBound j)).trans (le_add_of_nonneg_left hB)
  prototypeRadius := R
  prototypeRadius_nonneg := hR
  prototype_bound := hCap
  foot := resetFrameFoot
  heightBound := R
  heightBound_nonneg := hR
  foot_bound := by
    intro z hz
    rw [resetFrameFoot, dist_comm, resetFrame_normal_dist]
    exact ((Real.norm_eq_abs _).symm ▸ PiLp.norm_apply_le z (Fin.last (n+1))).trans (hCap z hz)


theorem terminalUnitBase_eq_sweepUnitBase (d : ℕ) :
    terminalUnitBase d = sweepUnitBase d := by
  ext x
  change (∀ j : Fin d, -(1/2 : ℝ) < x j ∧ x j < 1/2) ↔ ∀ j : Fin d, |x j| < (1/2 : ℝ)
  simp only [abs_lt]

section Supports

variable [Fintype Faces] (packing : FixedTerminalFacePacking prototype Faces)
    (hA : 0 < A) (minLevel : ℕ)
    (cap : Set (Ambient (n+1+1))) (hOpen : IsOpen cap)
    (center : Sites → Ambient (n+1+1))
    (turn : Sites → Ambient (n+1+1) ≃ₗᵢ[ℝ] Ambient (n+1+1))
    {R B C q : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hCap : ∀ x ∈ cap, ‖x‖ ≤ R)
    (hFlatBound : ∀ x : ℝ, ∀ i : AttenuationFlatSite (n+1), ‖attenuationFrameCenteredOffset x i‖ ≤ B)
    (hCenterBound : ∀ i, ‖center i - attenuationUnitCenter (n+1)‖ ≤ C)
    (hq : q < 1) (hSides : ∀ i, prototype.side i ∈ Icc (0 : ℝ) q)
    (hLevel : resetOctadicSide minLevel ≤ q)

local notation "G" => centeredAttenuationMotion packing hA minLevel cap hOpen center turn
  hR hB hC hCap hFlatBound hCenterBound hq hSides hLevel

/-- Shifting the centered word by the root midpoint gives the exact
pre-existing physical support bundle. This holds at every active clock
label, including frame calls passing continuously through a clipping tie. -/
theorem centeredAttenuationMotion_worldSupport
    (x : Amplitude) (i : AttenuationLabel (n+1) Sites) (b : ℝ) (hi : 0 < (G).ratio x i)
    (hCentral : ∀ j, (fun z ↦ center j + prototype.side j • turn j z) ''
      resetDoublePyramid (terminalUnitBase (n+1)) b = prototype.support j) :
    (fun z ↦ attenuationUnitCenter (n+1)+z) ''
      (G).wordAperture x (resetDoublePyramid (sweepUnitBase (n+1)) b) [i] =
        attenuationRootSiteSupport prototype x.val b i := by
  have hi' : 0 < (G).siteWidth x [i] := by simpa using hi
  rw [ResetMotion.wordAperture, ite_eq_left hi', image_image,
    ← terminalUnitBase_eq_sweepUnitBase]
  cases i with
  | inl j =>
      have hp := attenuationClockSide_large prototype (A := A) x.property.1 hi minLevel
      have hMem : Sum.inl j ∈ {i | (G).ratio x (Sum.inl j) ≤
          attenuationClockSide prototype A minLevel x.val i} := by
        change (G).ratio x (Sum.inl j) ≤ attenuationClockSide prototype A minLevel x.val (Sum.inl j)
        exact le_rfl
      rw [hp, attenuationRootLargeSites_eq_labels prototype x.property.1 hi] at hMem
      have hAct : attenuationRootSiteActive A minLevel x.val (Sum.inl j : AttenuationLabel (n+1) Sites) :=
        hMem.1
      have hRatio := attenuationClockSide_eq_of_active prototype hAct
      have hOffset := attenuationFrameCenteredOffset_eq_of_active x.property hA j hAct.1 hAct.2
      let Bx := initialFrameBox x.val j.1.val
      let s := frameCubeSide Bx j.2.1
      have hs : 0 < s := hAct.2
      have he : (fun z ↦ attenuationUnitCenter (n+1) +
          (G).wordMap x [Sum.inl j] z) =
        (fun z ↦ resetFrameBasePoint (WithLp.toLp 2 (frameCubeAt Bx j.2.1).corner+
          s • terminalSiteCenter j.2.2.1 j.2.2.2) + (s*resetOctadicSide j.2.2.1) • z) := by
        funext z
        change attenuationUnitCenter (n+1) +
          (attenuationFrameCenteredOffset x.val j +
            attenuationClockSide prototype A minLevel x.val (Sum.inl j) • z) = _
        rw [hOffset,hRatio]
        change attenuationUnitCenter (n+1) +
          (resetFrameBasePoint (attenuationFrameRelativeCenter x.val j) -
            attenuationUnitCenter (n+1) + (s*resetOctadicSide j.2.2.1) • z) = _
        dsimp only [attenuationFrameRelativeCenter,Bx,s]
        abel
      rw [he]
      exact image_terminalUnitPyramid_frameWhitneyBase _ hs _ _ _
  | inr j =>
      have he : (fun z ↦ attenuationUnitCenter (n+1) +
          (G).wordMap x [Sum.inr j] z) =
        (fun z ↦ centralAttenuationPlacement x.val (center j + prototype.side j • turn j z)) := by
        funext z
        change attenuationUnitCenter (n+1) +
          (x.val • (center j - attenuationUnitCenter (n+1)) +
            (x.val*prototype.side j) • turn j z) = _
        have hEq := centralAttenuationPlacement_sub_rootCenter x.val (center j+prototype.side j • turn j z)
        rw [show center j+prototype.side j • turn j z - attenuationUnitCenter (n+1) =
          (center j-attenuationUnitCenter (n+1))+prototype.side j • turn j z by abel,
          smul_add,smul_smul] at hEq
        rw [← hEq]
        abel
      rw [he]
      change (centralAttenuationPlacement x.val ∘ (fun z ↦ center j+prototype.side j • turn j z)) '' _ =
        centralAttenuationPlacement x.val '' prototype.support j
      rw [← hCentral j, image_image]
      rfl

end Supports


end Motion


end

end ABG5
