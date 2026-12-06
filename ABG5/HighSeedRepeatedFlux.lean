module

public import ABG5.HighSeedRepeatedGeometry

@[expose] public section

namespace ABG5.HighSeedReference

open Harmonic MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

/-- A shallow outward fluid has the same thinness on the part of its
frontier in the open observation aperture. -/
theorem root_frontier_thin_of_lower_part {F : Set (Ambient 3)} (hF : IsOpen F)
    (hUpper : upperHalfSpace 2 ⊆ F) {η : ℝ} (hη : 0 ≤ η)
    (hLower : F \ upperHalfSpace 2 ⊆ closedThinPyramid 0 1 η) :
    doublePyramidRoot F 0 1 (1/4) ⊆ closedThinPyramid 0 1 η := by
  intro x hx
  have hp : planarHeight x ≤ 0 := le_of_not_gt fun h =>
    hx.1.2 (hF.interior_eq.symm ▸ hUpper h)
  rcases hp.eq_or_lt with he | hl
  · intro k
    have h := hx.2 k
    have ha : pyramidHeight (0 : Ambient 3) x = 0 := by
      change |planarHeight x - planarHeight 0| = 0
      rw [he,show planarHeight (0 : Ambient 3) = 0 by simp [planarHeight],sub_self,abs_zero]
    rw [ha] at h
    exact ⟨by linarith, ha ▸ mul_nonneg hη (by linarith)⟩
  · have hxcl := frontier_subset_closure hx.1
    have hcl : x ∈ closure (F \ upperHalfSpace 2) := by
      rw [_root_.mem_closure_iff] at hxcl ⊢
      intro U hU hxU
      let V := {y : Ambient 3 | planarHeight y < 0}
      obtain ⟨y,hy,hF'⟩ := hxcl (U ∩ V) (hU.inter (isOpen_lt continuous_planarHeight continuous_const))
        ⟨hxU,hl⟩
      exact ⟨y,hy.1,hF',not_lt_of_ge (show planarHeight y < 0 from hy.2).le⟩
    exact closure_minimal hLower (isClosed_closedThinPyramid 0 1 η) hcl

abbrev initialRootAperture : Set (Ambient 3) := rootDoublePyramid 0 1 (1/4)

theorem initialRootAperture_bounded : initialRootAperture ⊆ ball 0 5 := by
  have hThin : initialRootAperture ⊆ closedThinPyramid 0 1 (1/4) := by
    intro x hx k
    have h := hx k
    have ha : 0 ≤ pyramidHeight (0 : Ambient 3) x := abs_nonneg _
    exact ⟨by linarith,h.le⟩
  apply hThin.trans
  convert closedThinPyramid_subset_ball (o := (0 : Ambient 3)) (by decide : 0 < 2)
    (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) ≤ 1/4) using 1
  norm_num

/-- Transfer actual frozen flux estimates to the repeated root. The marked
first-level supports yield the continuation estimate, and the thin wall
estimate supplies the seam budget and clearance at every cutoff. -/
theorem exists_initialMarkedRepeat_root_list_budget {K M τ η b : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hη : 0 ≤ η) (hηb : η < 1/4) (hb : 0 ≤ b) {c : ℝ≥0} (hc : 0 < c)
    {ε : ENNReal} (hε : 0 < ε) :
    ∃ σ > (0 : ENNReal), ∀ {L : ℝ}, 0 < L →
      ∀ {I : ℕ → Type*} (F : ℕ → Set (Ambient 3)) (G : (m : ℕ) → ResetMotion 3 Unit (I m))
        (hF : ∀ m, IsOpen (F m))
        (_P : ∀ m, InitialMarkedRepeat (F m) (G m) b η (L⁻¹*resetOctadicSide m))
        (_hPhase : ∀ m, OutwardPhaseModels 2 K M τ (F m))
        (_hThin : ∀ m, F m \ upperHalfSpace 2 ⊆ closedThinPyramid 0 1 η)
        (_hMass : ∀ m, (c : ENNReal) ≤ planarEntranceMeasure (hF m) initialRootAperture)
        (k : ℕ → ℕ)
        (_hGrid : ∀ᶠ m in atTop, ∀ T : Finset (Grid 3), T.card ≤ k m*3^3 →
          planarEntranceMeasure (hF m) (initialRootAperture ∩ cellEvent (octadicCoarseSide L m) T) ≤ σ),
      (∀ᶠ m in atTop, ((c/2 : ℝ≥0) : ENNReal) ≤
          planarEntranceMeasure ((G m).open_fluid ()) initialRootAperture) ∧
      ∀ᶠ m in atTop, ∀ S : Finset (Grid 3), S.card ≤ k m →
        planarEntranceMeasure ((G m).open_fluid ())
          (initialRootAperture ∩ cellEvent (octadicCoarseSide L m) S) /
        planarEntranceMeasure ((G m).open_fluid ()) initialRootAperture < ε := by
  let c' : ℝ≥0 := c/2
  have hc' : 0 < (c' : ENNReal) := by exact_mod_cast (show 0 < c' by dsimp [c']; positivity)
  have hBudgetPos : 0 < ε * (c' : ENNReal) := ENNReal.mul_pos hε.ne' hc'.ne'
  obtain ⟨σ,hσ,hσ'⟩ := exists_between hBudgetPos
  have hδex : ∃ δ : ENNReal, 0 < δ ∧ δ < (c' : ENNReal) ∧ σ + δ < ε * (c' : ENNReal) := by
    have ht := ((tendsto_const_nhds (x := σ)).add
      (tendsto_id : Tendsto id (𝓝 (0 : ENNReal)) (𝓝 0))).eventually_lt_const
      (show σ + 0 < ε * (c' : ENNReal) by simpa only [add_zero] using hσ')
    have hs : ∀ᶠ d : ENNReal in 𝓝 0, d < (c' : ENNReal) := Iio_mem_nhds hc'
    exact ((eventually_mem_nhdsWithin (s := Ioi (0:ENNReal))).and
      ((hs.and ht).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨δ,hδ,hδc,hBudget⟩ := hδex
  obtain ⟨ξ,hξ,hSeam,hClear⟩ := uniform_phase_doublePyramid_root_seam_small (n := 1)
    hK hM hτ hτK (H := η/2) (by positivity) 0 (ell := 1) (by norm_num) hη hηb hδ
  obtain ⟨K',hK',hModel⟩ := uniformPhaseModel_of_outward_models 2 hK hM hτ hτK
  have ha : 0 < 1/K' := by positivity
  obtain ⟨Cmax,hUpper⟩ := uniform_planar_ball_mass_upper (n := 1) (H := η/2)
    (R := 0) (r := 5) (by positivity) le_rfl (by norm_num)
  refine ⟨σ,hσ,?_⟩
  intro L hL I F G hF P hPhase hThin hMass k hGrid
  let U (m : ℕ) := (G m).fluid ()
  let hU (m : ℕ) := (G m).open_fluid ()
  let E m := initialRootAperture \ retainedWallPatch (F m) 0 1 η ξ
  let s := octadicCoarseSide L
  let μ (m : ℕ) := planarEntranceMeasure (hF m)
  let ν (m : ℕ) := planarEntranceMeasure (hU m)
  have hB : MeasurableSet initialRootAperture := (isOpen_rootDoublePyramid _ _ _).measurableSet
  have hE m : MeasurableSet (E m) := hB.diff
    (isCompact_retainedWallPatch (by decide : 0 < 2) (F m) 0 (by norm_num) hη ξ).isClosed.measurableSet
  have hSub (m : ℕ) : F m ⊆ U m := (P m).frozen_subset_fluid
  have hCork m : TwoSidedPhaseBalls (F m) (1/K') := (hModel (hF m) (hPhase m)).corkscrews
  have hLow m z (hz : z ∈ U m) : -(η/2) ≤ planarHeight z := (P m).fluid_floor hη (hThin m) z hz
  have hLowF m z (hz : z ∈ F m) := hLow m z (hSub m hz)
  have hFoot m : U m \ F m ⊆ initialRootAperture :=
    (sdiff_subset_sdiff_right (hPhase m).upper).trans ((P m).perturbation_in_aperture hη hηb (hThin m))
  have hSeam' m : μ m (E m) ≤ δ :=
    (hSeam (hF m) (hPhase m) (hLowF m)
      (root_frontier_thin_of_lower_part (hF m) (hPhase m).upper hη (hThin m))).le
  let ρ := ((1/4-η)/(1+1/4))*ξ/2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity [sub_pos.mpr hηb]
  have hClear' : ∀ᶠ m in atTop, ∀ x ∈ initialRootAperture, x ∉ E m →
      closedBall x (s m) ⊆ initialRootAperture := by
    filter_upwards [(tendsto_octadicCoarseSide_zero hL).eventually_lt_const hρ]
      with m hm x hx hn
    exact (closedBall_subset_closedBall hm.le).trans
      (hClear x (by by_contra h; exact hn ⟨hx,h⟩))
  obtain ⟨e,he,hMove⟩ := exists_initial_marked_repeat_displacement ha hb hL
  have hMove' := hMove F G hF hη P hThin hCork
  have hErr : Tendsto (fun m => e m*μ m initialRootAperture) atTop (𝓝 0) := by
    have hMax m : μ m initialRootAperture ≤ Cmax :=
      (measure_mono initialRootAperture_bounded).trans (hUpper (hF m) (hPhase m).upper (hLowF m) 0 (by simp))
    have ht := ENNReal.Tendsto.mul_const he (Or.inr (show (Cmax : ENNReal) ≠ ∞ from ENNReal.coe_ne_top))
    simp only [zero_mul] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => bot_le) (fun m => mul_le_mul_right (hMax m) _)
  have hMove'' : ∀ᶠ m in atTop, ∀ᵐ x ∂μ m, x ∈ initialRootAperture → x ∉ E m →
      harmonicMeasure (U m) x {y | s m < dist y x} ≤ e m :=
    hMove'.mono fun _ hm => hm.mono fun _ hx _ _ => hx
  refine ⟨?_,eventually_initialMacrocell_normalized_lists F U hF hU hSub
    (fun m => (hPhase m).upper) hLow initialRootAperture E hB hE hFoot s (octadicCoarseSide_pos hL)
    k e hClear' hMove'' hErr hc hMass hδc hBudget (Eventually.of_forall hSeam') hGrid⟩
  have hsmall := (tendsto_const_nhds.add hErr).eventually_lt_const
    (show δ + 0 < (c' : ENNReal) by simpa only [add_zero] using hδc)
  have hdouble : (c' : ENNReal) + c' = c := by
    rw [← ENNReal.coe_add, show c' + c' = c from add_halves c]
  filter_upwards [hMove'',hsmall,hGrid,hClear'] with m hm hs hg hcl
  have ht := initialMacrocell_nested_root_grid_transfer (hF m) (hU m) (hSub m)
    (hPhase m).upper (hLow m) hB (hE m) (hFoot m) (octadicCoarseSide_pos hL m)
    hcl (hSeam' m) hg hm
  by_contra! hn
  have hBad : ν m initialRootAperture + (δ + e m * μ m initialRootAperture) <
      (c' : ENNReal) + c' := by gcongr
  rw [hdouble] at hBad
  exact hBad.not_ge (by simpa only [add_assoc] using (hMass m).trans ht.2)

end
end ABG5.HighSeedReference
