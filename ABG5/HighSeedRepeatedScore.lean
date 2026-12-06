module

public import ABG5.HighSeedRootMass

@[expose] public section

namespace ABG5.HighSeedReference

open Harmonic MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

variable {I : Type*} [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]

/-- Affine recordings for the age tail of the actual initial address law.
No transverse tip or enclosing-to-root mass ratio is included. -/
structure InitialRepeatTerminalRecords {U : ℕ → Set (Ambient 3)} (hU : ∀ m, IsOpen (U m))
    {L C a b : ℝ}
    (S : OctadicSweptCoding (n := 1) I (fun m => planarEntranceMeasure (hU m)) initialRootAperture L C a b) where
  rootCenter : Ambient 3
  rootRadius : ℝ
  rootRadius_pos : 0 < rootRadius
  radiusFactor : ℝ
  radiusFactor_pos : 0 < radiusFactor
  cutFactor : ℝ
  cutFactor_pos : 0 < cutFactor
  overlap : ℕ
  Index : ℕ → ℕ → Type*
  finiteIndex : ∀ m k, Fintype (Index m k)
  center : ∀ m k, Index m k → Ambient 3
  direction : ∀ m k, Index m k → Submodule ℝ (Ambient 3)
  anchor : ∀ m k, Index m k → Ambient 3
  codim : ∀ m k i, 2 ≤ Module.finrank ℝ (direction m k i)ᗮ
  enclosed : ∀ m k i, ball (center m k i) (2*(radiusFactor*terminalBlockSide L⁻¹ k)) ⊆
    ball rootCenter (2*rootRadius)
  overlap_bound : ∀ m k x, ({i : Index m k |
    x ∈ ball (center m k i) (2*(radiusFactor*terminalBlockSide L⁻¹ k))} : Set (Index m k)).ncard ≤ overlap
  cover : ∀ m j, initialRootAperture ∩
      {x | terminalBlockSide L⁻¹ (m + S.age m (S.code m x 0)) < terminalBlockSide L⁻¹ (m+j)} ⊆
    ⋃ k ∈ (Finset.range (m+1) : Finset ℕ), ⋃ i : Index m k,
      entryTube {z | z-anchor m k i ∈ direction m k i}
        (cutFactor*terminalBlockSide L⁻¹ (m+j)) ∩ ball (center m k i) (radiusFactor*terminalBlockSide L⁻¹ k)

/-- The physical cut neighborhoods in the initial, product-free repeat. -/
def initialRecordedTerminalCutCover (pitch R G : ℝ)
    {Index : ℕ → Type*} (center : ∀ k, Index k → Ambient 3)
    (direction : ∀ k, Index k → Submodule ℝ (Ambient 3))
    (anchor : ∀ k, Index k → Ambient 3) (m j : ℕ) : Set (Ambient 3) :=
  ⋃ k ∈ (Finset.range (m+1) : Finset ℕ), ⋃ i : Index k,
    entryTube {z | z-anchor k i ∈ direction k i}
      (G*terminalBlockSide pitch (m+j)) ∩ ball (center k i) (R*terminalBlockSide pitch k)

/-- Actual cut records for the initial repeat with the alphabet at each
cutoff. Its recorded cover is measured by the physical entrance law. -/
structure InitialIndexedRepeatTerminalRecords {J : ℕ → Type*}
    [∀ m, MeasurableSpace (J m)] [∀ m, Countable (J m)] [∀ m, MeasurableSingletonClass (J m)]
    {U : ℕ → Set (Ambient 3)} (hU : ∀ m, IsOpen (U m))
    {L C a b : ℝ}
    (S : OctadicIndexedSweptCoding (n := 1) J (fun m => planarEntranceMeasure (hU m)) initialRootAperture L C a b) where
  rootCenter : Ambient 3
  rootRadius : ℝ
  rootRadius_pos : 0 < rootRadius
  radiusFactor : ℝ
  radiusFactor_pos : 0 < radiusFactor
  cutFactor : ℝ
  cutFactor_pos : 0 < cutFactor
  overlap : ℕ
  Index : ℕ → ℕ → Type*
  finiteIndex : ∀ m k, Fintype (Index m k)
  center : ∀ m k, Index m k → Ambient 3
  direction : ∀ m k, Index m k → Submodule ℝ (Ambient 3)
  anchor : ∀ m k, Index m k → Ambient 3
  codim : ∀ m k i, 2 ≤ Module.finrank ℝ (direction m k i)ᗮ
  enclosed : ∀ m k i, ball (center m k i) (2*(radiusFactor*terminalBlockSide L⁻¹ k)) ⊆
    ball rootCenter (2*rootRadius)
  overlap_bound : ∀ m k x, ({i : Index m k |
    x ∈ ball (center m k i) (2*(radiusFactor*terminalBlockSide L⁻¹ k))} : Set (Index m k)).ncard ≤ overlap
  cover : ∀ m j, ∀ᵐ x ∂planarEntranceMeasure (hU m),
    x ∈ initialRootAperture ∩
      {x | terminalBlockSide L⁻¹ (m + S.age m (S.code m x 0)) < terminalBlockSide L⁻¹ (m+j)} →
    x ∈ initialRecordedTerminalCutCover L⁻¹ radiusFactor cutFactor
      (center m) (direction m) (anchor m) m j

/-- Use fixed-alphabet initial records at every depth without altering the
address law or the recorded cut sets. -/
def InitialRepeatTerminalRecords.toIndexed {U : ℕ → Set (Ambient 3)} {hU : ∀ m, IsOpen (U m)}
    {L C a b : ℝ}
    {S : OctadicSweptCoding (n := 1) I (fun m ↦ planarEntranceMeasure (hU m)) initialRootAperture L C a b}
    (T : InitialRepeatTerminalRecords hU S) : InitialIndexedRepeatTerminalRecords hU S.toIndexed where
  rootCenter := T.rootCenter
  rootRadius := T.rootRadius
  rootRadius_pos := T.rootRadius_pos
  radiusFactor := T.radiusFactor
  radiusFactor_pos := T.radiusFactor_pos
  cutFactor := T.cutFactor
  cutFactor_pos := T.cutFactor_pos
  overlap := T.overlap
  Index := T.Index
  finiteIndex := T.finiteIndex
  center := T.center
  direction := T.direction
  anchor := T.anchor
  codim := T.codim
  enclosed := T.enclosed
  overlap_bound := T.overlap_bound
  cover := fun m j ↦ Eventually.of_forall (fun _ hx ↦ T.cover m j hx)

/-- Root mass bounds and the recorded cut theorem give the normalized
geometric age tail of the actual first letter. -/
theorem InitialIndexedRepeatTerminalRecords.age_decay
    {J : ℕ → Type*} [∀ m, MeasurableSpace (J m)] [∀ m, Countable (J m)]
    [∀ m, MeasurableSingletonClass (J m)]
    {U : ℕ → Set (Ambient 3)} {hU : ∀ m, IsOpen (U m)} {L C a b K M τ η : ℝ}
    {S : OctadicIndexedSweptCoding (n := 1) J (fun m => planarEntranceMeasure (hU m)) initialRootAperture L C a b}
    (T : InitialIndexedRepeatTerminalRecords hU S) (hL : 0 < L)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hη : 0 ≤ η) (hηb : η < 1/4)
    (hShape : ∀ m, OutwardPhaseModels 2 K M τ (U m))
    (hFloor : ∀ m z, z ∈ U m → -(η/2) ≤ planarHeight z) :
    ∃ A ρ : ℝ, 0 < A ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ m j, (S.root m : Measure (ℕ → J m)).real {w | j < S.age m (w 0)} ≤ A*ρ^j := by
  let μ (m : ℕ) := planarEntranceMeasure (hU m)
  obtain ⟨q,c,hq,_,hmass⟩ := uniform_initialRoot_aperture_and_ball_mass hK hM hτ hτK
    hη hηb T.rootCenter (by positivity [T.rootRadius_pos] : 0 < 2*T.rootRadius)
  have hRoot (m : ℕ) : (q:ℝ) ≤ (μ m).real initialRootAperture := by
    have h := hmass (hU m) (hShape m) (hFloor m)
    simpa only [measureReal_def, ENNReal.coe_toReal] using
      ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.coe_ne_top h.2.1) h.1
  have hRootPos m : 0 < (μ m).real initialRootAperture := (show 0 < (q:ℝ) from hq).trans_le (hRoot m)
  have hRatio m : (μ m).real (ball T.rootCenter (2*T.rootRadius)) ≤
      ((c:ℝ)/(q:ℝ))*(μ m).real initialRootAperture := by
    have h := hmass (hU m) (hShape m) (hFloor m)
    have hTop : (μ m).real (ball T.rootCenter (2*T.rootRadius)) ≤ (c:ℝ) := by
      simpa only [measureReal_def, ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top h.2.2
    refine hTop.trans ?_
    have ht := mul_le_mul_of_nonneg_left (hRoot m)
      (show 0 ≤ (c:ℝ)/(q:ℝ) by positivity)
    rw [div_mul_cancel₀ _ (show 0 < (q:ℝ) from hq).ne'] at ht
    exact ht
  obtain ⟨A,γ,hA,hγ,hTail⟩ := phase_planar_initial_terminal_tail_of_recorded_cuts
    hK hM hτ hτK (inv_pos.mpr hL) T.radiusFactor_pos T.cutFactor_pos T.rootRadius_pos
    (show 0 ≤ (c:ℝ)/(q:ℝ) by positivity) T.overlap
  let _ := T.finiteIndex
  let event (m j : ℕ) := initialRootAperture ∩
    {x | terminalBlockSide L⁻¹ (m+S.age m (S.code m x 0)) < terminalBlockSide L⁻¹ (m+j)}
  let covered (m j : ℕ) := initialRecordedTerminalCutCover L⁻¹ T.radiusFactor T.cutFactor
    (T.center m) (T.direction m) (T.anchor m) m j
  let retained (m j : ℕ) := event m j ∩ covered m j
  have hCover (m j : ℕ) : retained m j ⊆ covered m j := inter_subset_right
  have hQuota (m j : ℕ) : (μ m).real (retained m j) = (μ m).real (event m j) := by
    have hAe : retained m j =ᵐ[μ m] event m j := by
      filter_upwards [T.cover m j] with x hx
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h,hx h⟩⟩
    exact congrArg ENNReal.toReal (measure_congr hAe)
  have hRecord (m j : ℕ) :
      (μ m).real (event m j) / (μ m).real initialRootAperture ≤ A*(8:ℝ)^(-γ*(j:ℝ)) := by
    rw [← hQuota]
    exact hTail U hU hShape (fun _ => initialRootAperture) T.rootCenter hRootPos hRatio
      T.Index T.center T.direction T.anchor T.codim T.enclosed T.overlap_bound retained hCover m j
  refine ⟨A,(8:ℝ)^(-γ),hA,by positivity,Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hγ),?_⟩
  intro m j
  rw [S.root_eq]
  exact root_address_age_tail_of_physical_terminal_tail (μ m) initialRootAperture (S.code m)
    (S.measurable_code m) (S.age m) (inv_pos.mpr hL) m (hRecord m) j

/-- Fixed-alphabet initial age decay. -/
theorem InitialRepeatTerminalRecords.age_decay
    {U : ℕ → Set (Ambient 3)} {hU : ∀ m, IsOpen (U m)} {L C a b K M τ η : ℝ}
    {S : OctadicSweptCoding (n := 1) I (fun m => planarEntranceMeasure (hU m)) initialRootAperture L C a b}
    (T : InitialRepeatTerminalRecords hU S) (hL : 0 < L)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hη : 0 ≤ η) (hηb : η < 1/4)
    (hShape : ∀ m, OutwardPhaseModels 2 K M τ (U m))
    (hFloor : ∀ m z, z ∈ U m → -(η/2) ≤ planarHeight z) :
    ∃ A ρ : ℝ, 0 < A ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ m j, (S.root m : Measure (ℕ → I)).real {w | j < S.age m (w 0)} ≤ A*ρ^j :=
  T.toIndexed.age_decay hL hK hM hτ hτK hη hηb hShape hFloor

/-- The actual repeated full-amplitude score from recorded terminal cuts
and the measured lists. Site diameters give the physical first-letter
list bound directly. -/
theorem eventually_initialMarkedRepeat_wolff_gt_of_indexed_recorded_grid
    {I₀ : ℕ → Type*} [∀ m, MeasurableSpace (I₀ m)] [∀ m, Countable (I₀ m)]
    [∀ m, MeasurableSingletonClass (I₀ m)]
    {J : ℕ → Type*} (F : ℕ → Set (Ambient 3)) (G : (m : ℕ) → ResetMotion 3 Unit (J m))
    {L b η K M τ C a : ℝ} (hL : 1 < L) (hb : 0 ≤ b) (hη : 0 ≤ η) (hηb : η < 1/4)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hC : 0 < C) (ha : 0 < a)
    (P : ∀ m, InitialMarkedRepeat (F m) (G m) b η (L⁻¹*resetOctadicSide m))
    (hThin : ∀ m, F m \ upperHalfSpace 2 ⊆ closedThinPyramid 0 1 η)
    (hShape : ∀ m, OutwardPhaseModels 2 K M τ ((G m).fluid ()))
    (pole : ℕ → Ambient 3) (hPole : ∀ m, pole m ∈ upperHalfSpace 2)
    (S : OctadicIndexedSweptCoding (n := 1) I₀ (fun m => planarEntranceMeasure ((G m).open_fluid ()))
      initialRootAperture L C a b)
    (T : InitialIndexedRepeatTerminalRecords (fun m => (G m).open_fluid ()) S)
    {D ε target : ℝ} (hD : 0 < D) (hε : 0 ≤ ε)
    (hFactor : 0 ≤ 1-C*ε^a) (hTarget : target < (1-C*ε^a)*D)
    (hGrid : ∀ᶠ m in atTop, ∀ S' : Finset (Grid 3), S'.card ≤ octadicListLength L D m * 2^3 →
      planarEntranceMeasure ((G m).open_fluid ())
        (initialRootAperture ∩ cellEvent (octadicCoarseSide L m) S') /
      planarEntranceMeasure ((G m).open_fluid ()) initialRootAperture ≤ ENNReal.ofReal ε) :
    ∀ᶠ m in atTop, target-2 < wolff ((G m).fluid ()) (pole m) := by
  let U m := (G m).fluid ()
  let hU m := (G m).open_fluid ()
  let μ m := planarEntranceMeasure (hU m)
  have hL₀ := zero_lt_one.trans hL
  have hFloor m := (P m).fluid_floor hη (hThin m)
  obtain ⟨q,c,hq,_,hMass⟩ := uniform_initialRoot_aperture_and_ball_mass hK hM hτ hτK
    hη hηb 0 (by norm_num : (0:ℝ) < 1)
  have hPos m : 0 < μ m initialRootAperture :=
    (show 0 < (q:ENNReal) by exact_mod_cast hq).trans_le (hMass (hU m) (hShape m) (hFloor m)).1
  have hFin m : μ m initialRootAperture < ∞ :=
    (hMass (hU m) (hShape m) (hFloor m)).2.1.trans_lt ENNReal.coe_lt_top
  obtain ⟨A,ρ,hA,hρ₀,hρ,hAge⟩ := T.age_decay hL₀ hK hM hτ hτK hη hηb hShape hFloor
  obtain ⟨B,hB⟩ := S.size_bound
  have hList : ∀ᶠ m in atTop, ∀ J : Finset (I₀ m), J.card ≤ octadicListLength L D m →
      (S.root m : Measure (ℕ → I₀ m)).real {w | w 0 ∈ J} ≤ ε := by
    filter_upwards [hGrid,eventually_terminalWidth_le_octadicCoarseSide hL₀ B] with m hm hSize J hJ
    rw [S.root_eq]
    exact physical_grid_address_list_bound_of_closed_supports (μ m) initialRootAperture
      (S.code m) (S.measurable_code m) (S.cube m) (S.pose m) (S.side m) (S.diameter m)
      hb (octadicCoarseSide_pos hL₀ m) (S.aperture m) (S.diameter_bound m)
      (fun i => (hB m i).trans hSize) (S.coded_support m) hε hm J hJ
  have hRate := eventually_address_rate_ratio_gt_of_indexed_octadic_inputs S.root S.stationary S.age S.side
    S.shift_invariant S.finite_entropy hL hD hC.le ha hA.le hρ₀ hρ S.stationary_power S.side_eq
    hAge hList hFactor hTarget
  filter_upwards [hRate] with m hm
  have hLog := (stationary_addressLogContraction_le_of_octadic_root_tail
    (S.root m : Measure (ℕ → I₀ m)) (S.stationary m : Measure (ℕ → I₀ m))
    (S.age m) (S.side m) m hL hC.le ha hA.le hρ₀ hρ (S.stationary_power m) (S.side_eq m) (hAge m)).1
  rw [initialMacrocell_wolff_eq_indexed_stationary U hU initialRootAperture
    (isOpen_rootDoublePyramid _ _ _).measurableSet pole (fun j => (hShape j).connected.isPreconnected)
    (fun j => (P j).fluid_upper) hFloor (fun j => (P j).fluid_compact_perturbation hη (hThin j))
    (fun j => (P j).frontier_carrier hη hηb (hThin j)) hPole hL hC ha S hPos hFin m hLog]
  exact (sub_lt_sub_right hm 2).trans_le (le_max_right _ _)

/-- The same measured-list bound for one fixed initial alphabet. -/
theorem eventually_initialMarkedRepeat_wolff_gt_of_recorded_grid
    {J : ℕ → Type*} (F : ℕ → Set (Ambient 3)) (G : (m : ℕ) → ResetMotion 3 Unit (J m))
    {L b η K M τ C a : ℝ} (hL : 1 < L) (hb : 0 ≤ b) (hη : 0 ≤ η) (hηb : η < 1/4)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hC : 0 < C) (ha : 0 < a)
    (P : ∀ m, InitialMarkedRepeat (F m) (G m) b η (L⁻¹*resetOctadicSide m))
    (hThin : ∀ m, F m \ upperHalfSpace 2 ⊆ closedThinPyramid 0 1 η)
    (hShape : ∀ m, OutwardPhaseModels 2 K M τ ((G m).fluid ()))
    (pole : ℕ → Ambient 3) (hPole : ∀ m, pole m ∈ upperHalfSpace 2)
    (S : OctadicSweptCoding (n := 1) I (fun m => planarEntranceMeasure ((G m).open_fluid ()))
      initialRootAperture L C a b)
    (T : InitialRepeatTerminalRecords (fun m => (G m).open_fluid ()) S)
    {D ε target : ℝ} (hD : 0 < D) (hε : 0 ≤ ε)
    (hFactor : 0 ≤ 1-C*ε^a) (hTarget : target < (1-C*ε^a)*D)
    (hGrid : ∀ᶠ m in atTop, ∀ S' : Finset (Grid 3), S'.card ≤ octadicListLength L D m * 2^3 →
      planarEntranceMeasure ((G m).open_fluid ())
        (initialRootAperture ∩ cellEvent (octadicCoarseSide L m) S') /
      planarEntranceMeasure ((G m).open_fluid ()) initialRootAperture ≤ ENNReal.ofReal ε) :
    ∀ᶠ m in atTop, target-2 < wolff ((G m).fluid ()) (pole m) :=
  eventually_initialMarkedRepeat_wolff_gt_of_indexed_recorded_grid F G hL hb hη hηb
    hK hM hτ hτK hC ha P hThin hShape pole hPole S.toIndexed T.toIndexed
    hD hε hFactor hTarget hGrid

end
end ABG5.HighSeedReference
