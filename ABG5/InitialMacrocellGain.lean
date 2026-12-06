module

public import ABG5.InitialMacrocellWindows
public import ABG5.OctadicPhysicalRaise
public import ABG5.PhysicalTerminalTail

/-! Product-free repeated-root transfer and the first finite-pole score. -/

open Harmonic MeasureTheory Metric Set Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

@[expose] public section

namespace ABG5

noncomputable section

/-- Continue a frozen initial macroblock into its three-dimensional
repeated root. Both the numerator estimate and the retained denominator
refer to the same actual unnormalized planar entrance law. -/
theorem initialMacrocell_nested_root_grid_transfer {D U : Set (Ambient 3)}
    (hD : IsOpen D) (hU : IsOpen U) (hSub : D ⊆ U)
    (hOut : upperHalfSpace 2 ⊆ D) {H : ℝ} (hLow : ∀ z ∈ U, -H ≤ planarHeight z)
    {B E : Set (Ambient 3)} (hB : MeasurableSet B) (hE : MeasurableSet E)
    (hFoot : U \ D ⊆ B) {s : ℝ} (hs : 0 < s)
    (hClear : ∀ x ∈ B, x ∉ E → closedBall x s ⊆ B)
    {k : ℕ} {m δ ε : ENNReal} (hSeam : planarEntranceMeasure hD E ≤ δ)
    (hOld : ∀ T : Finset (Grid 3), T.card ≤ k * 3^3 →
      planarEntranceMeasure hD (B ∩ cellEvent s T) ≤ m)
    (hMove : ∀ᵐ x ∂planarEntranceMeasure hD, x ∈ B → x ∉ E →
      harmonicMeasure U x {y | s < dist y x} ≤ ε) :
    (∀ S : Finset (Grid 3), S.card ≤ k → planarEntranceMeasure hU (B ∩ cellEvent s S) ≤
      m + δ + ε * planarEntranceMeasure hD B) ∧
    planarEntranceMeasure hD B ≤ planarEntranceMeasure hU B + δ + ε * planarEntranceMeasure hD B := by
  classical
  let μ := planarEntranceMeasure hD
  have hFrontier := planarEntranceMeasure_ae_frontier hD hOut (fun z hz ↦ hLow z (hSub hz))
  have hFin : FiniteExits U := finiteExits_of_lower_coordinate (Fin.last 2) hLow
  have hProb (x : Ambient 3) : IsProbabilityMeasure (harmonicMeasure U x) :=
    firstExitLaw_isProbabilityMeasure hU _ (hFin x)
  have hCut : (∫⁻ x, B.indicator (fun _ ↦ ε) x ∂μ) = ε * μ B := by
    rw [lintegral_indicator hB, lintegral_const, Measure.restrict_apply_univ]
  constructor
  · intro S hS
    let T := S.biUnion adjacent
    have hT : T.card ≤ k * 3^3 :=
      (Finset.card_biUnion_le_card_mul S adjacent _ (fun z _ ↦ (adjacent_count z).le)).trans
        (Nat.mul_le_mul_right _ hS)
    let A := (B ∩ cellEvent s T) ∪ E
    have hA := (hB.inter (measurable_cellEvent s T)).union hE
    have hS' := hB.inter (measurable_cellEvent s S)
    have hPoint : ∀ᵐ x ∂μ, harmonicMeasure U x (B ∩ cellEvent s S) ≤
        A.indicator (1 : Ambient 3 → ENNReal) x + B.indicator (fun _ ↦ ε) x := by
      filter_upwards [hMove, hFrontier] with x hx hxD
      by_cases hxB : x ∈ B
      · by_cases hxA : x ∈ A
        · let _ := hProb x
          rw [indicator_of_mem hxA, Pi.one_apply]
          exact prob_le_one.trans le_self_add
        · rw [indicator_of_notMem hxA, zero_add, indicator_of_mem hxB]
          refine (measure_mono ?_).trans (hx hxB (fun hxE ↦ hxA (Or.inr hxE)))
          intro y hy
          change s < dist y x
          by_contra! hDist
          have hCoord (i : Fin 3) : |x i - y i| ≤ s := by
            rw [dist_comm] at hDist
            exact (show |x i - y i| ≤ dist x y by
              simpa only [Real.dist_eq] using PiLp.dist_apply_le x y i).trans hDist
          exact hxA (Or.inl ⟨hxB, Finset.mem_biUnion.mpr ⟨_, hy.2, cell_adjacent hs hCoord⟩⟩)
      · have hxD' : x ∉ D := by simpa only [frontier, hD.interior_eq] using hxD.2
        have hxU : x ∉ U := fun hu ↦ hxB (hFoot ⟨hu,hxD'⟩)
        rw [harmonicMeasure_of_notMem hU hxU, Measure.dirac_apply' _ hS']
        simp [hxB]
    rw [planarEntranceMeasure_nested_apply hD hU hSub hFin hS']
    apply (lintegral_mono_ae hPoint).trans
    rw [lintegral_add_right _ (measurable_const.indicator hB), lintegral_indicator_one hA, hCut]
    exact add_le_add ((measure_union_le _ _).trans (add_le_add (hOld T hT) hSeam)) le_rfl
  · have hPoint : ∀ᵐ x ∂μ, B.indicator (1 : Ambient 3 → ENNReal) x ≤
        harmonicMeasure U x B + E.indicator (1 : Ambient 3 → ENNReal) x +
          B.indicator (fun _ ↦ ε) x := by
      filter_upwards [hMove] with x hx
      by_cases hxB : x ∈ B
      · rw [indicator_of_mem hxB, Pi.one_apply, indicator_of_mem hxB]
        by_cases hxE : x ∈ E
        · rw [indicator_of_mem hxE, Pi.one_apply]
          exact (le_add_left le_rfl).trans le_self_add
        · rw [indicator_of_notMem hxE, add_zero]
          let _ := hProb x
          rw [← prob_add_prob_compl (μ := harmonicMeasure U x) hB]
          have hBad : Bᶜ ⊆ {y | s < dist y x} := by
            intro y hy
            exact lt_of_not_ge (fun hle ↦ hy (hClear x hxB hxE (mem_closedBall.mpr hle)))
          exact add_le_add le_rfl ((measure_mono hBad).trans (hx hxB hxE))
      · rw [indicator_of_notMem hxB]
        exact bot_le
    have h := lintegral_mono_ae hPoint
    rw [lintegral_indicator_one hB, lintegral_add_right _ (measurable_const.indicator hB),
      hCut, lintegral_add_right _ (measurable_one.indicator hE), lintegral_indicator_one hE,
      ← planarEntranceMeasure_nested_apply hD hU hSub hFin hB] at h
    exact h.trans (add_le_add (add_le_add le_rfl hSeam) le_rfl)

/-- The frozen lists and a positive retained mass give the physical
normalized lists of the repeated three-dimensional macroblock. Fixed
seam tolerances enter the budget before the truncation depth is chosen. -/
theorem eventually_initialMacrocell_normalized_lists
    (F U : ℕ → Set (Ambient 3)) (hF : ∀ m, IsOpen (F m)) (hU : ∀ m, IsOpen (U m))
    (hSub : ∀ m, F m ⊆ U m) (hOut : ∀ m, upperHalfSpace 2 ⊆ F m)
    {H : ℝ} (hLow : ∀ m z, z ∈ U m → -H ≤ planarHeight z)
    (B : Set (Ambient 3)) (E : ℕ → Set (Ambient 3))
    (hB : MeasurableSet B) (hE : ∀ m, MeasurableSet (E m))
    (hFoot : ∀ m, U m \ F m ⊆ B) (s : ℕ → ℝ) (hs : ∀ m, 0 < s m)
    (k : ℕ → ℕ) (e : ℕ → ENNReal)
    (hClear : ∀ᶠ m in atTop, ∀ x ∈ B, x ∉ E m → closedBall x (s m) ⊆ B)
    (hMove : ∀ᶠ m in atTop, ∀ᵐ x ∂planarEntranceMeasure (hF m), x ∈ B → x ∉ E m →
      harmonicMeasure (U m) x {y | s m < dist y x} ≤ e m)
    (hErr : Tendsto (fun m ↦ e m * planarEntranceMeasure (hF m) B) atTop (𝓝 0))
    {c : ℝ≥0} (hc : 0 < c) (hMass : ∀ m, (c : ENNReal) ≤ planarEntranceMeasure (hF m) B)
    {σ δ ε : ENNReal} (hδ : δ < ((c/2 : ℝ≥0) : ENNReal))
    (hBudget : σ + δ < ε * ((c/2 : ℝ≥0) : ENNReal))
    (hSeam : ∀ᶠ m in atTop, planarEntranceMeasure (hF m) (E m) ≤ δ)
    (hOld : ∀ᶠ m in atTop, ∀ T : Finset (Grid 3), T.card ≤ k m * 3^3 →
      planarEntranceMeasure (hF m) (B ∩ cellEvent (s m) T) ≤ σ) :
    ∀ᶠ m in atTop, ∀ S : Finset (Grid 3), S.card ≤ k m →
      planarEntranceMeasure (hU m) (B ∩ cellEvent (s m) S) /
        planarEntranceMeasure (hU m) B < ε := by
  let b : ℝ≥0 := c/2
  have hb : 0 < b := by dsimp [b]; positivity
  have hb0 : (b : ENNReal) ≠ 0 := by exact_mod_cast hb.ne'
  have hbb : (b : ENNReal) + b = c := by rw [← ENNReal.coe_add, show b + b = c from add_halves c]
  have hSmall := (tendsto_const_nhds.add hErr).eventually_lt_const
    (show δ + 0 < (b : ENNReal) by simpa only [add_zero] using hδ)
  have hNum := (tendsto_const_nhds.add hErr).eventually_lt_const
    (show σ + δ + 0 < ε * (b : ENNReal) by simpa only [add_zero] using hBudget)
  filter_upwards [hClear, hMove, hSeam, hOld, hSmall, hNum] with m hc' hm hse ho hsm hn S hS
  have ht := initialMacrocell_nested_root_grid_transfer (hF m) (hU m) (hSub m) (hOut m)
    (hLow m) hB (hE m) (hFoot m) (hs m) hc' hse ho hm
  have hlo : (b : ENNReal) ≤ planarEntranceMeasure (hU m) B := by
    by_contra! hbad
    have him := (hMass m).trans ht.2
    have hi : planarEntranceMeasure (hU m) B + (δ + e m * planarEntranceMeasure (hF m) B) <
        (b : ENNReal) + b := by gcongr
    rw [hbb] at hi
    exact hi.not_ge (by simpa only [add_assoc] using him)
  calc
    _ ≤ planarEntranceMeasure (hU m) (B ∩ cellEvent (s m) S) / (b : ENNReal) := by gcongr
    _ < ε := (ENNReal.div_lt_iff (Or.inl hb0) (Or.inl ENNReal.coe_ne_top)).2
      ((ht.1 S hS).trans_lt hn)

/-- The first block needs only the recordings of old three-dimensional
charts through their cutoff width. The same planar-flux terminal tail
estimate applies with no tip strip and no extra transverse coordinate. -/
theorem phase_planar_initial_terminal_tail_of_recorded_cuts {K M τ : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    {l R G R₀ N : ℝ} (hl : 0 < l) (hR : 0 < R) (hG : 0 < G)
    (hR₀ : 0 < R₀) (hN : 0 ≤ N) (Q : ℕ) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
      ∀ (D : ℕ → Set (Ambient 3)) (hD : ∀ m, IsOpen (D m))
        (_hShape : ∀ m, OutwardPhaseModels 2 K M τ (D m))
        (root : ℕ → Set (Ambient 3)) (o : Ambient 3)
        (_hroot : ∀ m, 0 < (planarEntranceMeasure (hD m)).real (root m))
        (_hRatio : ∀ m, (planarEntranceMeasure (hD m)).real (ball o (2*R₀)) ≤
          N * (planarEntranceMeasure (hD m)).real (root m))
        (J : ℕ → ℕ → Type*) [∀ m k, Fintype (J m k)]
        (center : ∀ m k, J m k → Ambient 3)
        (direction : ∀ m k, J m k → Submodule ℝ (Ambient 3))
        (anchor : ∀ m k, J m k → Ambient 3)
        (_hCodim : ∀ m k i, 2 ≤ Module.finrank ℝ (direction m k i)ᗮ)
        (_hEncl : ∀ m k i, ball (center m k i) (2*(R*terminalBlockSide l k)) ⊆ ball o (2*R₀))
        (_hOverlap : ∀ m k x, ({i : J m k | x ∈
          ball (center m k i) (2*(R*terminalBlockSide l k))} : Set (J m k)).ncard ≤ Q)
        (tail : ℕ → ℕ → Set (Ambient 3))
        (_hCover : ∀ m j, tail m j ⊆
          ⋃ k ∈ (Finset.range (m+1) : Finset ℕ), ⋃ i : J m k,
            entryTube {z | z-anchor m k i ∈ direction m k i}
              (G*terminalBlockSide l (m+j)) ∩ ball (center m k i) (R*terminalBlockSide l k)),
      ∀ m j, (planarEntranceMeasure (hD m)).real (tail m j) /
        (planarEntranceMeasure (hD m)).real (root m) ≤ C * (8:ℝ)^(-γ*(j:ℝ)) := by
  obtain ⟨C,γ,hC,hγ,h⟩ := phase_planar_terminal_tail_of_recorded_cuts (n := 1)
    hK hM hτ hτK hl hR hG one_pos hR₀ hN Q
  refine ⟨C,γ,hC,hγ,?_⟩
  intro D hD hShape root o hroot hRatio J _ center direction anchor hCodim hEncl hOverlap tail hCover
  apply h D hD hShape root o hroot hRatio J center direction anchor hCodim hEncl hOverlap
    (fun _ ↦ 0) tail
  intro m j x hx
  obtain ⟨k,hk⟩ := mem_iUnion.mp (hCover m j hx)
  obtain ⟨hk0,hxk⟩ := mem_iUnion.mp hk
  refine Or.inl (mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨?_, hxk⟩⟩)
  exact Finset.mem_range.mpr ((Finset.mem_range.mp hk0).trans_le (by omega))

/-- The marked coding of a physically repeated three-dimensional root
identifies the actual finite-pole score. The aperture uses the vertical
coordinate of the original predecessor and no transverse sweep. -/
theorem initialMacrocell_wolff_eq_indexed_stationary {I : ℕ → Type*}
    [∀ m, MeasurableSpace (I m)] [∀ m, Countable (I m)] [∀ m, MeasurableSingletonClass (I m)] (U : ℕ → Set (Ambient 3)) (hU : ∀ m, IsOpen (U m))
    (B : Set (Ambient 3)) (hB : MeasurableSet B)
    (pole : ℕ → Ambient 3) (hConn : ∀ m, IsPreconnected (U m))
    (hUp : ∀ m, upperHalfSpace 2 ⊆ U m) {H : ℝ}
    (hLow : ∀ m z, z ∈ U m → -H ≤ planarHeight z)
    (hComp : ∀ m, IsCompact (closure (U m \ upperHalfSpace 2)))
    (hCover : ∀ m, frontier (U m) ⊆ B ∪ {x | x.ofLp (Fin.last 2) = 0})
    (hPole : ∀ m, pole m ∈ upperHalfSpace 2)
    {L C a b : ℝ} (hL : 1 < L) (hC : 0 < C) (ha : 0 < a)
    (S : OctadicIndexedSweptCoding (n := 1) I (fun m ↦ planarEntranceMeasure (hU m)) B L C a b)
    (hMass : ∀ m, 0 < planarEntranceMeasure (hU m) B)
    (hFinite : ∀ m, planarEntranceMeasure (hU m) B < ∞) (m : ℕ)
    (hLog : Integrable (addressLogContraction (S.side m)) (S.stationary m : Measure (ℕ → I m))) :
    wolff (U m) (pole m) = max 0
      ((∫ x, addressInfiniteConditionalInformation (S.stationary m : Measure (ℕ → I m)) x
          ∂(S.stationary m : Measure (ℕ → I m))) /
        (∫ x, addressLogContraction (S.side m) x ∂(S.stationary m : Measure (ℕ → I m))) - 2) := by
  let μ := normalizeOn (planarEntranceMeasure (hU m)) B
  let _ : IsProbabilityMeasure μ := normalizeOn_isProbabilityMeasure _ _ (hMass m) (hFinite m)
  have hL₀ := zero_lt_one.trans hL
  obtain ⟨he, hχ, hDim⟩ := ae_localDimension_of_stationary_addressPowerComparison
    (S.root m : Measure (ℕ → I m)) (S.stationary m : Measure (ℕ → I m)) μ (S.metric m)
    (S.shift_invariant m) hC ha (S.stationary_power m) (inv_pos.mpr hL₀) (inv_lt_one_of_one_lt₀ hL)
    (.of_forall fun x ↦ octadic_terminal_side_bounds (S.age m) (S.side m) m hL₀ (S.side_eq m) (x 0))
    (S.finite_entropy m) hLog (S.trap m)
  have hClass := harmonicMeasure_planarEntranceMeasure_absolutelyContinuous
    (hU m) (hUp m) (hLow m) (hPole m)
  have hPmass : harmonicMeasure (U m) (pole m) B ≠ 0 :=
    fun h ↦ (hMass m).ne' (hClass.2 h)
  let _ := harmonicMeasure_finite (U m) (pole m)
  let _ : IsProbabilityMeasure (harmonicApertureMeasure (U m) (pole m) B) :=
    normalizeOn_isProbabilityMeasure _ _ hPmass.bot_lt (measure_lt_top _ _)
  have hAC : harmonicApertureMeasure (U m) (pole m) B ≪ μ := by
    unfold harmonicApertureMeasure μ normalizeOn
    exact (((hClass.1).restrict B).smul_left _).smul_right (ENNReal.inv_ne_zero.mpr (hFinite m).ne)
  exact outward_wolff_eq_capped_aperture_rate (k := 0) (Fin.last 2) (hU m) (hConn m)
    (hUp m) (hComp m) (hUp m (hPole m)) hB (hCover m) hPmass (div_nonneg he hχ.le)
    (ae_tendsto_localDimensionQuotient_of_absolutelyContinuous hAC hDim)

/-- The original stationary score formula for one fixed alphabet. -/
theorem initialMacrocell_wolff_eq_stationary {I : Type*} [MeasurableSpace I] [Countable I]
    [MeasurableSingletonClass I] (U : ℕ → Set (Ambient 3)) (hU : ∀ m, IsOpen (U m))
    (B : Set (Ambient 3)) (hB : MeasurableSet B)
    (pole : ℕ → Ambient 3) (hConn : ∀ m, IsPreconnected (U m))
    (hUp : ∀ m, upperHalfSpace 2 ⊆ U m) {H : ℝ}
    (hLow : ∀ m z, z ∈ U m → -H ≤ planarHeight z)
    (hComp : ∀ m, IsCompact (closure (U m \ upperHalfSpace 2)))
    (hCover : ∀ m, frontier (U m) ⊆ B ∪ {x | x.ofLp (Fin.last 2) = 0})
    (hPole : ∀ m, pole m ∈ upperHalfSpace 2)
    {L C a b : ℝ} (hL : 1 < L) (hC : 0 < C) (ha : 0 < a)
    (S : OctadicSweptCoding (n := 1) I (fun m ↦ planarEntranceMeasure (hU m)) B L C a b)
    (hMass : ∀ m, 0 < planarEntranceMeasure (hU m) B)
    (hFinite : ∀ m, planarEntranceMeasure (hU m) B < ∞) (m : ℕ) :
    wolff (U m) (pole m) = max 0
      ((∫ x, addressInfiniteConditionalInformation (S.stationary m : Measure (ℕ → I)) x
          ∂(S.stationary m : Measure (ℕ → I))) /
        (∫ x, addressLogContraction (S.side m) x ∂(S.stationary m : Measure (ℕ → I))) - 2) :=
  initialMacrocell_wolff_eq_indexed_stationary U hU B hB pole hConn hUp hLow hComp hCover hPole
    hL hC ha S.toIndexed hMass hFinite m
    (integrable_stationary_addressLogContraction_of_marginalMoments
      (S.root m : Measure (ℕ → I)) (S.stationary m : Measure (ℕ → I)) hC ha
      (inv_lt_one_of_one_lt₀ hL)
      (octadic_terminal_side_bounds (S.age m) (S.side m) m (zero_lt_one.trans hL) (S.side_eq m))
      (S.stationary_power m) (S.moments m))

/-- Product-free normalized grid concentration and the marked terminal
address data give an eventual lower bound for the actual finite-pole
three-dimensional excess. The chosen test exponent can approach the old
root dimension from below. -/
theorem eventually_initialMacrocell_wolff_gt_of_grid
    {I : Type*} [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
    (U : ℕ → Set (Ambient 3)) (hU : ∀ m, IsOpen (U m))
    (B : Set (Ambient 3)) (hB : MeasurableSet B)
    (pole : ℕ → Ambient 3) (hConn : ∀ m, IsPreconnected (U m))
    (hUp : ∀ m, upperHalfSpace 2 ⊆ U m) {H : ℝ}
    (hLow : ∀ m z, z ∈ U m → -H ≤ planarHeight z)
    (hComp : ∀ m, IsCompact (closure (U m \ upperHalfSpace 2)))
    (hCover : ∀ m, frontier (U m) ⊆ B ∪ {x | x.ofLp (Fin.last 2) = 0})
    (hPole : ∀ m, pole m ∈ upperHalfSpace 2)
    {L C a b : ℝ} (hL : 1 < L) (hC : 0 < C) (ha : 0 < a)
    (S : OctadicSweptCoding (n := 1) I (fun m ↦ planarEntranceMeasure (hU m)) B L C a b)
    (hMass : ∀ m, 0 < planarEntranceMeasure (hU m) B)
    (hFinite : ∀ m, planarEntranceMeasure (hU m) B < ∞)
    {d ε A ρ target : ℝ} (hd : 0 < d) (hε : 0 ≤ ε) (hA : 0 ≤ A)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hTail : ∀ m j : ℕ, (S.root m : Measure (ℕ → I)).real {w | j < S.age m (w 0)} ≤ A * ρ^j)
    (site : ℕ → I → Ambient 3)
    (hSite : ∀ᶠ m in atTop, ∀ᵐ x ∂normalizeOn (planarEntranceMeasure (hU m)) B,
      dist x (site m (S.code m x 0)) ≤ octadicCoarseSide L m)
    (hGrid : ∀ᶠ m in atTop, ∀ T : Finset (Grid 3), T.card ≤ octadicListLength L d m * 3^3 →
      planarEntranceMeasure (hU m) (B ∩ cellEvent (octadicCoarseSide L m) T) /
        planarEntranceMeasure (hU m) B ≤ ENNReal.ofReal ε)
    (hFactor : 0 ≤ 1-C * ε^a) (hTarget : target < (1-C * ε^a)*d) :
    ∀ᶠ m in atTop, target-2 < wolff (U m) (pole m) := by
  have h := eventually_physical_grid_rate_gt (fun m ↦ planarEntranceMeasure (hU m))
    (fun _ ↦ B) S.code S.measurable_code site S.root S.stationary S.root_eq S.age S.side
    S.shift_invariant S.finite_entropy hL hd hC.le ha hA hρ₀ hρ₁ hε S.stationary_power
    S.side_eq hTail hSite hGrid hFactor hTarget
  filter_upwards [h] with m hm
  rw [initialMacrocell_wolff_eq_stationary U hU B hB pole hConn hUp hLow hComp hCover hPole
    hL hC ha S hMass hFinite m]
  exact (sub_lt_sub_right hm 2).trans_le (le_max_right _ _)

end

end ABG5
