module

public import ABG5.HighSeedActualRootData
public import ABG5.SidePowerContinuity
public import ABG5.G26TerminalPacking

/-! Age decay for the physical root before constructing its stationary coding. -/

@[expose] public section

namespace ABG5.HighSeedReference

open Harmonic MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

universe u v

variable {I : ℕ → Type u} [∀ m, MeasurableSpace (I m)] [∀ m, Countable (I m)]
  [∀ m, MeasurableSingletonClass (I m)]

/-- Derive the root age tail from native cut records before assembling
any stationary address or entropy fields. -/
theorem InitialNativeCutFamily.rootAgeDecay {U : ℕ → Set (Ambient 3)}
    {hU : ∀ m, IsOpen (U m)} {L K M τ η : ℝ} {J : Type v} [Fintype J]
    (hL : 0 < L) (N : InitialNativeCutFamily L J)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hη : 0 ≤ η) (hηR : η < 1/4)
    (hShape : ∀ m, OutwardPhaseModels 2 K M τ (U m))
    (hFloor : ∀ m z, z ∈ U m → -(η/2) ≤ planarHeight z)
    (root : ∀ m, ProbabilityMeasure (ℕ → I m)) (code : ∀ m, Ambient 3 → ℕ → I m)
    (hCode : ∀ m, Measurable (code m))
    (hRoot : ∀ m, (root m : Measure (ℕ → I m)) =
      (normalizeOn (planarEntranceMeasure (hU m)) initialRootAperture).map (code m))
    (age : ∀ m, I m → ℕ)
    (nearCut : ∀ m, ∀ᵐ x ∂normalizeOn (planarEntranceMeasure (hU m)) initialRootAperture,
      0 < age m (code m x 0) → ∃ k ≤ m, ∃ u e,
        x ∈ entryTube (N.cut m k u e).points
          (N.cutFactor*terminalBlockSide L⁻¹ (m+age m (code m x 0))) ∧
        x ∈ ball (N.center m k u) (N.radiusFactor*terminalBlockSide L⁻¹ k)) :
    ∃ A γ : ℝ, 0 < A ∧ 0 < γ ∧
      ∀ m j, (root m : Measure (ℕ → I m)).real {w | j < age m (w 0)} ≤ A*(8:ℝ)^(-γ*(j:ℝ)) := by
  classical
  let μ m := planarEntranceMeasure (hU m)
  obtain ⟨q,c,hq,hc,hMass⟩ := uniform_initialRoot_aperture_and_ball_mass hK hM hτ hτK
    hη hηR N.rootCenter (by positivity [N.rootRadius_pos] : 0 < 2*N.rootRadius)
  have hFin (m : ℕ) : μ m initialRootAperture ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (hMass (hU m) (hShape m) (hFloor m)).2.1
  have hLow (m : ℕ) : (q:ℝ) ≤ (μ m).real initialRootAperture := by
    have h := hMass (hU m) (hShape m) (hFloor m)
    simpa only [measureReal_def, ENNReal.coe_toReal] using ENNReal.toReal_mono (hFin m) h.1
  have hRootPos m : 0 < (μ m).real initialRootAperture :=
    (show 0 < (q:ℝ) from hq).trans_le (hLow m)
  have hRatio m : (μ m).real (ball N.rootCenter (2*N.rootRadius)) ≤
      ((c:ℝ)/(q:ℝ))*(μ m).real initialRootAperture := by
    have h := hMass (hU m) (hShape m) (hFloor m)
    have hTop : (μ m).real (ball N.rootCenter (2*N.rootRadius)) ≤ (c:ℝ) := by
      simpa only [measureReal_def, ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top h.2.2
    refine hTop.trans ?_
    have ht := mul_le_mul_of_nonneg_left (hLow m) (show 0 ≤ (c:ℝ)/(q:ℝ) by positivity)
    rw [div_mul_cancel₀ _ (show 0 < (q:ℝ) from hq).ne'] at ht
    exact ht
  let _ := N.finiteCarrier
  let X (m k : ℕ) := N.Carrier m k × J
  obtain ⟨Q,hQ⟩ := exists_recording_ball_overlap_bound 3 N.centerDist_pos
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) N.radiusFactor_pos.le)
  have hOverlap (m k : ℕ) (x : Ambient 3) :
      ({v : X m k | x ∈ ball (N.center m k v.1) (2*(N.radiusFactor*terminalBlockSide L⁻¹ k))} :
        Set (X m k)).ncard ≤ Q * Fintype.card J := by
    apply recording_overlap_with_edge_types (N.center m k) _ Q _ x
    intro z
    simpa only [mul_assoc] using hQ (N.center m k)
      (terminalBlockSide_pos (inv_pos.mpr hL) k) (N.separated m k) z
  let event (m j : ℕ) := initialRootAperture ∩
    {x | terminalBlockSide L⁻¹ (m+age m (code m x 0)) < terminalBlockSide L⁻¹ (m+j)}
  let covered (m j : ℕ) := ⋃ k ∈ (Finset.range (m+1) : Finset ℕ), ⋃ p : X m k,
    entryTube (N.cut m k p.1 p.2).points (N.cutFactor*terminalBlockSide L⁻¹ (m+j)) ∩
      ball (N.center m k p.1) (N.radiusFactor*terminalBlockSide L⁻¹ k)
  let retained (m j : ℕ) := event m j ∩ covered m j
  have hAE (m j : ℕ) : retained m j =ᵐ[μ m] event m j := by
    have hNear := nearCut m
    change ∀ᵐ x ∂((μ m initialRootAperture)⁻¹ • (μ m).restrict initialRootAperture), _ at hNear
    have hNear' := (Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.mpr (hFin m))).mp hNear
    have hMeas : MeasurableSet initialRootAperture := (isOpen_rootDoublePyramid _ _ _).measurableSet
    filter_upwards [(ae_restrict_iff' hMeas).mp hNear'] with z hz
    refine ⟨fun hh => hh.1, fun hh => ⟨hh,?_⟩⟩
    have hShort := hh.2
    have hAge : 0 < age m (code m z 0) := by
      by_contra! he
      have hzAge : age m (code m z 0) = 0 := Nat.eq_zero_of_le_zero he
      change terminalBlockSide L⁻¹ (m+age m (code m z 0)) < terminalBlockSide L⁻¹ (m+j) at hShort
      rw [hzAge,Nat.add_zero] at hShort
      apply hShort.not_ge
      unfold terminalBlockSide
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hL.le)
      change (8:ℝ)⁻¹^(m+j) ≤ (8:ℝ)⁻¹^m
      rw [pow_add]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    obtain ⟨k,hk,u,e,hTube,hBall⟩ := hz hh.1 hAge
    refine mem_iUnion₂.mpr ⟨k,Finset.mem_range.mpr (Nat.lt_succ_of_le hk),
      mem_iUnion_of_mem (u,e) ⟨?_,hBall⟩⟩
    exact hTube.trans (mul_lt_mul_of_pos_left hShort N.cutFactor_pos)
  obtain ⟨A,γ,hA,hγ,hTail⟩ := phase_planar_initial_terminal_tail_of_recorded_cuts
    hK hM hτ hτK (inv_pos.mpr hL) N.radiusFactor_pos N.cutFactor_pos N.rootRadius_pos
    (show 0 ≤ (c:ℝ)/(q:ℝ) by positivity) (Q*Fintype.card J)
  have hRecord (m j : ℕ) :
      (μ m).real (event m j) / (μ m).real initialRootAperture ≤ A*(8:ℝ)^(-γ*(j:ℝ)) := by
    have ht : (μ m).real (retained m j) = (μ m).real (event m j) :=
      congrArg ENNReal.toReal (measure_congr (hAE m j))
    rw [← ht]
    exact hTail U hU hShape (fun _ => initialRootAperture) N.rootCenter hRootPos hRatio X
      (fun m k p => N.center m k p.1) (fun m k p => (N.cut m k p.1 p.2).direction)
      (fun m k p => (N.cut m k p.1 p.2).anchor) (fun m k p => (N.cut m k p.1 p.2).codim)
      (fun m k p => N.enclosed m k p.1) hOverlap retained (fun _ _ => inter_subset_right) m j
  refine ⟨A,γ,hA,hγ,fun m j => ?_⟩
  rw [hRoot]
  have hh := root_address_age_tail_of_physical_terminal_tail (μ m) initialRootAperture (code m)
    (hCode m) (age m) (inv_pos.mpr hL) m (hRecord m) j
  rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 8)] at hh

end

end ABG5.HighSeedReference
