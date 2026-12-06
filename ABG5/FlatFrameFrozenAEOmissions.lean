module

public import ABG5.ActualFrameTail
public import ABG5.FrameCutPlanarFlux
public import ABG5.TiltedTerminalCoverage
public import ABG5.AttenuationSiteCount

/-!
# One-generation almost-everywhere omissions on an actual flat frame

The residual-tree estimate controls a projected set.  This file records the
small but essential conversion back to the actual planar entrance measure.
It deliberately stops at one generation: all-depth address transport belongs
to the reference construction, not to this local frame lemma.
-/

@[expose] public section

namespace ABG5

open Harmonic Metric MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {n : ℕ}

/-- The projected exceptional set left by the raw-frame decomposition. -/
def frameRawExceptional (b : Box (Fin (n+1))) : Set (Fin (n+1) → ℝ) :=
  frameInterior b \ ((⋃ w : FrameWord (Fin (n+1)), frameInterior (frameCubeAt b w)) ∪
    frameAllCoordinatePlanes b)

theorem measurableSet_frameRawExceptional (b : Box (Fin (n+1))) :
    MeasurableSet (frameRawExceptional b) := by
  exact (isOpen_frameInterior _).measurableSet.diff
    ((MeasurableSet.iUnion fun w => (isOpen_frameInterior _).measurableSet).union
      (measurableSet_frameAllCoordinatePlanes _))

theorem frameRawExceptional_subset_interior (b : Box (Fin (n+1))) :
    frameRawExceptional b ⊆ frameInterior b := fun _ h => h.1

section RelativeWhitney

variable {d : ℕ}

/-- A literal raw-frame point away from all relative octadic grid walls lies
in a maximal relative Whitney box.  This is the coordinate-level covering
fact needed before lifting to the height-zero frozen frontier. -/
theorem exists_mem_frameWhitneyPhysicalBox_of_mem_raw [NeZero d]
    {b : Box (Fin d)} {s A : ℝ} (hs : 0 < s) (hWidth : ∀ j, b.width j = s)
    (hA : 0 < A) (minLevel : ℕ) {p : Fin d → ℝ}
    (hp : p ∈ frameInterior b)
    (hSeam : ∀ (k : ℕ) (j : Fin d) (m : ℤ),
      p j ≠ b.corner j + s * ((m : ℝ) * resetOctadicSide k)) :
    ∃ k i, FrameWhitneyMaximal minLevel k i A ∧
      p ∈ frameInterior (frameWhitneyPhysicalBox b.corner s k i) := by
  let q : Ambient d := WithLp.toLp 2 fun j => (p j - b.corner j) / s
  have hqUnit : q ∈ frameUnitOpenCube d := by
    intro j
    change 0 < (p j - b.corner j) / s ∧ (p j - b.corner j) / s < 1
    constructor
    · exact (div_pos_iff.mpr (Or.inl ⟨sub_pos.mpr (hp j).1, hs⟩))
    · apply (div_lt_one hs).mpr
      rw [← hWidth j]
      linarith [(hp j).2]
  have hOpen : IsOpen (frameUnitOpenCube d) := by
    have he : frameUnitOpenCube d = ⋂ j : Fin d,
        {v : Ambient d | 0 < v j ∧ v j < 1} := by
      ext v
      simp [frameUnitOpenCube]
    rw [he]
    exact isOpen_iInter_of_finite fun j =>
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ j)).inter
        (isOpen_lt (PiLp.continuous_apply 2 _ j) continuous_const)
  have hNE : (frameUnitOpenCube d)ᶜ.Nonempty := by
    let j : Fin d := ⟨0, NeZero.pos d⟩
    refine ⟨0, ?_⟩
    intro h
    exact lt_irrefl 0 (h j).1
  have hClear : 0 < infDist q (frameUnitOpenCube d)ᶜ :=
    (hOpen.isClosed_compl.notMem_iff_infDist_pos hNE).mp (by simpa using hqUnit)
  have hSeam' (k : ℕ) (j : Fin d) :
      (cell (resetOctadicSide k) q.ofLp j : ℝ) * resetOctadicSide k < q j := by
    apply lt_of_le_of_ne
    · exact (le_div_iff₀ (resetOctadicSide_pos k)).mp (Int.floor_le _)
    · intro hEq
      apply hSeam k j (cell (resetOctadicSide k) q.ofLp j)
      change (cell (resetOctadicSide k) q.ofLp j : ℝ) * resetOctadicSide k =
        (p j - b.corner j) / s at hEq
      field_simp at hEq
      linarith
  obtain ⟨k, i, hi, hqi⟩ := exists_resetOctadicMaximal
    (continuous_infDist_pt (frameUnitOpenCube d)ᶜ) hA minLevel hClear hSeam'
  refine ⟨k, i, hi, ?_⟩
  rw [frameWhitneyPhysicalBox_eq_image b.corner hs]
  refine ⟨q, hqi, funext fun j => ?_⟩
  change b.corner j + s * ((p j - b.corner j) / s) = p j
  field_simp
  ring

end RelativeWhitney

/-- The direct actual frame-tail theorem, expressed on physical points rather
than its auxiliary projected measure.  The sole geometric input is the
already-available thin-source condition on every recursive frame box. -/
theorem planarEntranceMeasure_frameRawExceptional_eq_zero
    {K M τ η : ℝ} (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M)
    (hτ : 0 ≤ τ) (hτK : τ ≤ 1 / (16*K^2)) (hη : 0 ≤ η)
    {D : Set (Ambient ((n+1)+1))} (hD : IsOpen D)
    (hShape : OutwardPhaseModels (n+1) K M τ D)
    (b : Box (Fin (n+1))) (hs : 0 < pitch b)
    (hTwo : ∃ a, ∀ i, b.width i = pitch b ∨ b.width i = a)
    (hHeight : ∀ w : FrameWord (Fin (n+1)), 0 < pitch (frameBoxAt b w) →
      FrameHeightEnvelope D η (frameBoxAt b w)) :
    planarEntranceMeasure hD
      ((fun z : Ambient ((n+1)+1) => (dropLast z).ofLp) ⁻¹' frameRawExceptional b) = 0 := by
  obtain ⟨β, hβ, hTail⟩ := uniform_actual_frame_tail (n := n) hK hM hτ hτK hη
  have hResidual := (hTail hD hShape b hs hTwo hHeight).2
  rw [← projectedFrameMeasure_apply hD b (measurableSet_frameRawExceptional b)
      (frameRawExceptional_subset_interior b)]
  exact hResidual

/-- A one-generation adapter.  It isolates the only pointwise geometric step:
on the flat frozen frontier, a point outside the declared positive supports
must project to the raw-frame exceptional set.  The conclusion is actual
planar entrance flux, not merely projected flux. -/
theorem planarEntranceMeasure_flatFrozen_uncovered_eq_zero
    {K M τ η : ℝ} (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M)
    (hτ : 0 ≤ τ) (hτK : τ ≤ 1 / (16*K^2)) (hη : 0 ≤ η)
    {D : Set (Ambient ((n+1)+1))} (hD : IsOpen D)
    (hShape : OutwardPhaseModels (n+1) K M τ D)
    (b : Box (Fin (n+1))) (hs : 0 < pitch b)
    (hTwo : ∃ a, ∀ i, b.width i = pitch b ∨ b.width i = a)
    (hHeight : ∀ w : FrameWord (Fin (n+1)), 0 < pitch (frameBoxAt b w) →
      FrameHeightEnvelope D η (frameBoxAt b w))
    (frozen support : Set (Ambient ((n+1)+1)))
    (hCover : (frontier frozen ∩ frameCylinder b) \ support ⊆
      (fun z : Ambient ((n+1)+1) => (dropLast z).ofLp) ⁻¹' frameRawExceptional b) :
    planarEntranceMeasure hD ((frontier frozen ∩ frameCylinder b) \ support) = 0 := by
  exact measure_mono_null hCover
    (planarEntranceMeasure_frameRawExceptional_eq_zero hK hM hτ hτK hη hD hShape b hs hTwo
      hHeight)

/-- The usable one-generation form.  `cut` records the physical affine
extensions of the raw-frame walls and of all relative Whitney-grid walls.
The pointwise cover is exactly where flatness of the frozen frontier is used:
at height zero each grid wall is codimension two in ambient space. -/
theorem planarEntranceMeasure_flatFrozen_uncovered_eq_zero_of_affine_cuts
    {J : Type*} [Countable J]
    {K M τ η : ℝ} (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M)
    (hτ : 0 ≤ τ) (hτK : τ ≤ 1 / (16*K^2)) (hη : 0 ≤ η)
    {D : Set (Ambient ((n+1)+1))} (hD : IsOpen D)
    (hShape : OutwardPhaseModels (n+1) K M τ D)
    (b : Box (Fin (n+1))) (hs : 0 < pitch b)
    (hTwo : ∃ a, ∀ i, b.width i = pitch b ∨ b.width i = a)
    (hHeight : ∀ w : FrameWord (Fin (n+1)), 0 < pitch (frameBoxAt b w) →
      FrameHeightEnvelope D η (frameBoxAt b w))
    (frozen support : Set (Ambient ((n+1)+1)))
    (cut : J → TerminalAffineCut ((n+1)+1))
    (hCover : (frontier frozen ∩ frameCylinder b) \ support ⊆
      ((fun z : Ambient ((n+1)+1) => (dropLast z).ofLp) ⁻¹' frameRawExceptional b) ∪
        ⋃ j, (cut j).points) :
    planarEntranceMeasure hD ((frontier frozen ∩ frameCylinder b) \ support) = 0 := by
  apply measure_mono_null hCover
  apply measure_union_null
  · exact planarEntranceMeasure_frameRawExceptional_eq_zero hK hM hτ hτK hη hD hShape b hs hTwo
      hHeight
  · exact measure_iUnion_null fun j =>
      (cut j).planarEntranceMeasure_eq_zero hD hShape hK hM hτ hτK

end

end ABG5
