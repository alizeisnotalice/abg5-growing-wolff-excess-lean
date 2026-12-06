module

public import ABG5.FramePlanarFlux
public import ABG5.FrameResidualFlux

@[expose] public section

namespace ABG5

open Harmonic MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {n : ℕ}

/-- Project the actual entrance flux on the frame box to its base. -/
def projectedFrameMeasure {D : Set (Ambient (n+1))} (hD : IsOpen D) (b : Box (Fin n)) :
    Measure (Fin n → ℝ) :=
  ((planarEntranceMeasure hD).restrict (frameCylinder b)).map
    (fun z ↦ (dropLast z).ofLp)

private theorem frame_projection_measurable :
    Measurable (fun z : Ambient (n+1) ↦ (dropLast z).ofLp) := by
  have hc : Continuous (fun z : Ambient (n+1) ↦ (dropLast z).ofLp) :=
    continuous_pi fun i ↦ PiLp.continuous_apply 2 _ i.castSucc
  exact hc.measurable

theorem projectedFrameMeasure_apply {D : Set (Ambient (n+1))} (hD : IsOpen D) (b : Box (Fin n))
    {A : Set (Fin n → ℝ)} (hA : MeasurableSet A) (hIn : A ⊆ frameInterior b) :
    projectedFrameMeasure hD b A = planarEntranceMeasure hD
      ((fun z ↦ (dropLast z).ofLp) ⁻¹' A) := by
  rw [projectedFrameMeasure, Measure.map_apply frame_projection_measurable hA,
    Measure.restrict_apply (frame_projection_measurable hA)]
  exact congrArg (planarEntranceMeasure hD) (inter_eq_left.mpr fun _ hz ↦ hIn hz)

theorem projectedFrameMeasure_finite {D : Set (Ambient (n+1))} (hD : IsOpen D)
    (hUpper : upperHalfSpace n ⊆ D) {H : ℝ} (hLower : ∀ z ∈ D, -H ≤ planarHeight z)
    (b : Box (Fin n)) : IsFiniteMeasure (projectedFrameMeasure hD b) := by
  refine ⟨?_⟩
  rw [projectedFrameMeasure, Measure.map_apply frame_projection_measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ]
  exact frameCylinder_planarFlux_lt_top hD hUpper hLower b

variable {ι : Type*} [Fintype ι] [Nonempty ι]

private theorem frameWidths_nonneg {b : Box ι} (hs : 0 ≤ pitch b) (i : ι) :
    0 ≤ b.width i := hs.trans (Finset.inf'_le _ (Finset.mem_univ i))

/-- The two-width property persists in every positive-size call. -/
theorem frameBoxAt_two_widths {b : Box ι} (hb : ∀ i, 0 ≤ b.width i)
    (hTwo : ∃ a, ∀ i, b.width i = pitch b ∨ b.width i = a)
    (w : FrameWord ι) (hs : 0 < pitch (frameBoxAt b w)) :
    ∃ a, ∀ i, (frameBoxAt b w).width i = pitch (frameBoxAt b w) ∨ (frameBoxAt b w).width i = a := by
  induction w generalizing b with
  | nil => exact hTwo
  | cons j w ih =>
    let c := subdivide b j.val
    have hcp (i : ι) : 0 ≤ c.width i := le_max_left _ _
    have hc : 0 < pitch c := hs.trans_le (frameCubeSide_le_pitch hcp w)
    have hp : 0 < pitch b := hs.trans_le (frameCubeSide_le_pitch hb (j::w))
    apply ih hcp _ hs
    by_cases hj : framePartialChild b j.val
    · obtain ⟨a, ha⟩ := hTwo
      exact ⟨pitch b,(framePartialChild_pitch_eq_remainder hp ha hj).2.2.2⟩
    · have hall (i : ι) : c.width i = pitch b := by
        refine (max_le hp.le (min_le_left _ _)).antisymm ?_
        exact le_of_not_gt fun h ↦ hj ⟨hc,i,h⟩
      exact ⟨pitch b,fun i ↦ Or.inr (hall i)⟩

private theorem real_le_mul_of_measure_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {A B : Set X} {c : ℝ} (hc : 0 ≤ c)
    (h : μ A ≤ ENNReal.ofReal c * μ B) :
    μ.real A ≤ c * μ.real B := by
  have hFin : ENNReal.ofReal c * μ B ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] using
    ENNReal.toReal_mono hFin h

/-- The actual projected Brownian law has a uniform power bound for small
raw cubes and gives zero mass to projected points that avoid both the cubes
and the cuts. The geometric height envelope is checked on each recursive
call of the orthogonal frame. -/
theorem uniform_actual_frame_tail {K M τ η : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hη : 0 ≤ η) :
    ∃ β : ℝ, 0 < β ∧
      ∀ {D : Set (Ambient ((n+1)+1))} (hD : IsOpen D)
        (_shape : OutwardPhaseModels (n+1) K M τ D)
        (b : Box (Fin (n+1))) (_hs : 0 < pitch b)
        (_hTwo : ∃ a, ∀ i, b.width i = pitch b ∨ b.width i = a)
        (_hHeight : ∀ w : FrameWord (Fin (n+1)), 0 < pitch (frameBoxAt b w) →
          FrameHeightEnvelope D η (frameBoxAt b w)),
        let μ := projectedFrameMeasure hD b
        (∀ u > 0, μ (⋃ w : {w : FrameWord (Fin (n+1)) // frameCubeSide b w ≤ u},
          frameInterior (frameCubeAt b w.val)) ≤
          ENNReal.ofReal ((u/pitch b)^β)* μ (frameInterior b)) ∧
        μ (frameInterior b \ ((⋃ w : FrameWord (Fin (n+1)), frameInterior (frameCubeAt b w)) ∪
          frameAllCoordinatePlanes b)) = 0 := by
  obtain ⟨B,C,γ,hB,hC,hγ,hComp⟩ :=
    uniform_framePartialChild_planar_flux (n := n) hK hM hτ hτK hη
  obtain ⟨β,hβ,hRes⟩ := exists_frameResidualBound_of_uniform_partners
    (ι := Fin (n+1)) hB.le hC.le hγ
  refine ⟨β,hβ,?_⟩
  intro D hD shape b hs hTwo hHeight μ
  obtain ⟨floor, hFloor⟩ := shape.lower
  let _ : IsFiniteMeasure μ := projectedFrameMeasure_finite hD shape.upper (H := -floor)
    (by simpa only [neg_neg] using hFloor) b
  have hb := frameWidths_nonneg (b := b) hs.le
  let A : ℝ := B * (2:ℝ)^Fintype.card (Fin (n+1))
  let κ := A/(1+A)
  have hA : 0 < A := by dsimp [A]; positivity
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  have hκ₁ : κ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hLocal (w : FrameWord (Fin (n+1))) (hw : 0 < pitch (frameBoxAt b w)) :
      FrameResidualBound μ β (frameBoxAt b w) ∧
      μ (framePartialInterior (frameBoxAt b w)) ≤
        ENNReal.ofReal κ * μ (frameInterior (frameBoxAt b w)) := by
    let c := frameBoxAt b w
    obtain ⟨a,hWidth⟩ := frameBoxAt_two_widths hb hTwo w hw
    have hc := frameWidths_nonneg (b := c) hw.le
    have hChild (j : Fin (n+1) → ℕ) :
        μ (frameInterior (subdivide c j)) =
          planarEntranceMeasure hD (frameCylinder (subdivide c j)) :=
      projectedFrameMeasure_apply hD b (isOpen_frameInterior _).measurableSet
        ((frameInterior_subdivide_subset hc j).trans (frameInterior_boxAt_subset hb w))
    have hPair (j : Fin (n+1) → ℕ) (hj : framePartialChild c j) :
        μ.real (frameInterior (subdivide c j)) ≤
          B * μ.real (frameInterior (subdivide c (framePartnerIndex c j))) ∧
        μ.real (frameInterior (subdivide c j)) ≤
          C*(pitch (subdivide c j)/pitch c)^γ *
          μ.real (frameInterior (subdivide c (framePartnerIndex c j))) := by
      have hj₀ : j ≠ 0 := by
        intro h
        obtain ⟨i,hi⟩ := hj.2
        rw [h, ← frameCubeAt_nil_eq_zero_cell hc] at hi
        exact lt_irrefl _ hi
      let ji : FrameIndex (Fin (n+1)) := ⟨j,hj₀⟩
      let k := framePartnerIndex c j
      have hk := framePartner_pitch_eq hw hj.1
      have hPartner : FrameHeightEnvelope D η (subdivide c k) := by
        by_cases h : k = 0
        · rw [h, ← frameCubeAt_nil_eq_zero_cell hc]
          intro x hx
          have hIn : x ∈ frontier D ∩ frameCylinder c :=
            ⟨hx.1, frameInterior_cube_subset hc [] hx.2⟩
          have hPitch : pitch (frameCubeAt c []) = pitch c := by
            rw [frameCubeAt_nil_eq_zero_cell hc, ← h]
            exact hk
          rw [hPitch]
          exact hHeight w hw x hIn
        · let ki : FrameIndex (Fin (n+1)) := ⟨k,h⟩
          have hPos : 0 < pitch (frameBoxAt b (w++[ki])) := by
            rw [frameBoxAt_append_single]
            change 0 < pitch (subdivide c k)
            rw [hk]
            exact hw
          simpa only [frameBoxAt_append_single] using hHeight (w++[ki]) hPos
      have hChildHeight := hHeight (w++[ji]) (by
        simpa only [frameBoxAt_append_single] using hj.1)
      have h := hComp hD shape c hw a hWidth j hj
        (by simpa only [frameBoxAt_append_single] using hChildHeight) hPartner
      constructor
      · apply real_le_mul_of_measure_le μ hB.le
        simpa only [hChild] using h.2.1
      · apply real_le_mul_of_measure_le μ
          (mul_nonneg hC.le (Real.rpow_nonneg (div_nonneg hj.1.le hw.le) _))
        simpa only [hChild] using h.2.2
    refine ⟨hRes μ c hw a hWidth (fun j hj ↦ (hPair j hj).1) (fun j hj ↦ (hPair j hj).2),?_⟩
    have h := (framePartialInterior_mass_le_of_partner μ hw hB.le (fun j hj ↦ (hPair j hj).1)).1
    have hm := ENNReal.ofReal_le_ofReal h
    rw [ENNReal.ofReal_mul hκ, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hm
    exact hm
  constructor
  · intro u hu
    apply frameSmallCubes_mass_le μ hb hs hu hβ.le
    intro w
    by_cases hw : 0 < pitch (frameBoxAt b w)
    · exact (hLocal w hw).1
    · unfold FrameResidualBound
      have hFalse (j : FrameIndex (Fin (n+1))) : ¬
          (0 < pitch (subdivide (frameBoxAt b w) j.val) ∧
            pitch (subdivide (frameBoxAt b w) j.val) < pitch (frameBoxAt b w)) :=
        fun h ↦ hw (h.1.trans h.2)
      simp [hFalse]
  · exact frame_uncovered_null_of_residual_contraction μ hs hκ hκ₁ (fun w hw ↦ (hLocal w hw).2)

end

end ABG5
