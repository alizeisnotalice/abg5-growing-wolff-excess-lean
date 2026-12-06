module

public import ABG5.OctadicProductCutoff
public import ABG5.OctadicResetGrid
public import ABG5.OctadicExceptionalDisplacement
public import ABG5.OutwardReferenceScore

/-! Arbitrary-loss raises for the actual Brownian scores of swept roots. -/

@[expose] public section

namespace ABG5

open Harmonic MeasureTheory Metric Set Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

noncomputable section

/-- The aperture of a cap has the same finite-pole and entrance-flux measure
classes. The physical vertical coordinate is the penultimate coordinate. -/
theorem cap_aperture_measureClass {n : ℕ} {U A : Set (Ambient ((n+1)+1))}
    (hU : IsOpen U) (_hA : MeasurableSet A)
    (hUpper : upperHalfSpace (n+1) ⊆ capVerticalSwap n ⁻¹' U)
    {H : ℝ} (hLow : ∀ z ∈ capVerticalSwap n ⁻¹' U, -H ≤ planarHeight z)
    {p : Ambient ((n+1)+1)} (hp : capVerticalSwap n p ∈ upperHalfSpace (n+1)) :
    (harmonicMeasure U p).restrict A ≪ (capPlanarEntranceMeasure hU).restrict A ∧
    (capPlanarEntranceMeasure hU).restrict A ≪ (harmonicMeasure U p).restrict A := by
  let v := capVerticalSwap n
  let ho := hU.preimage (continuous_capVerticalSwap n)
  have ha := harmonicMeasure_planarEntranceMeasure_absolutelyContinuous ho hUpper hLow hp
  have heq {S : Set (Ambient ((n+1)+1))} (hS : MeasurableSet S) :
      harmonicMeasure U p S = 0 ↔ capPlanarEntranceMeasure hU S = 0 := by
    have hEq := cap_harmonicMeasure_swap_apply hU hS (capVerticalSwap n p)
    rw [capVerticalSwap_involutive n p] at hEq
    rw [capPlanarEntranceMeasure, Measure.map_apply (continuous_capVerticalSwap n).measurable hS,
      ← hEq]
    exact ⟨fun h ↦ ha.2 h, fun h ↦ ha.1 h⟩
  exact ⟨(Measure.AbsolutelyContinuous.mk fun _ hS ↦ (heq hS).mpr).restrict A,
    (Measure.AbsolutelyContinuous.mk fun _ hS ↦ (heq hS).mp).restrict A⟩

/-- The physical swept-root coding used for computing both the first-letter
lists and the almost-everywhere dimension of the same normalized flux. -/
structure OctadicSweptCoding {n : ℕ} (I : Type*) [MeasurableSpace I] [Countable I]
    [MeasurableSingletonClass I]
    (μ : ℕ → Measure (Ambient ((n+1)+1))) (B : Set (Ambient ((n+1)+1)))
    (L C a b : ℝ) where
  root : ℕ → ProbabilityMeasure (ℕ → I)
  stationary : ℕ → ProbabilityMeasure (ℕ → I)
  code : ℕ → Ambient ((n+1)+1) → ℕ → I
  measurable_code : ∀ m, Measurable (code m)
  root_eq : ∀ m, (root m : Measure (ℕ → I)) = (normalizeOn (μ m) B).map (code m)
  age : ℕ → I → ℕ
  side : ℕ → I → ℝ
  side_eq : ∀ m i, side m i = L⁻¹ * (8 : ℝ) ^ (-(m : ℝ) - (age m i : ℝ))
  shift_invariant : ∀ m, MeasurePreserving (addressShift 1)
    (stationary m : Measure (ℕ → I)) (stationary m : Measure (ℕ → I))
  finite_entropy : ∀ m, Summable fun i : I ↦
    Real.negMulLog ((stationary m : Measure (ℕ → I)).real {x | x 0 = i})
  root_power : ∀ m, AddressPowerComparison (root m : Measure (ℕ → I))
    (root m : Measure (ℕ → I)) C a
  stationary_power : ∀ m, AddressPowerComparison (stationary m : Measure (ℕ → I))
    (root m : Measure (ℕ → I)) C a
  moments : ∀ m, AddressMarginalMoments (root m : Measure (ℕ → I)) C a (side m)
  metric : ∀ m, AddressMetricCoding (root m : Measure (ℕ → I)) (normalizeOn (μ m) B)
  trap : ∀ m, AddressBallTrap (metric m) (side m)
  cube : ℕ → I → Set (Ambient (n+1))
  pose : ℕ → I → Ambient ((n+1)+1) ≃ᵢ Ambient ((n+1)+1)
  diameter : ℕ → I → ℝ
  aperture : ∀ m i z, dropLast z ∈ cube m i → resetWall (cube m i) z ≤ side m i
  diameter_bound : ∀ m i, ∀ x ∈ cube m i, ∀ y ∈ cube m i, dist x y ≤ diameter m i
  size_bound : ∃ C₀ : ℝ, ∀ m i,
    diameter m i + 2*b*side m i ≤ C₀ * (L⁻¹ * resetOctadicSide m)
  coded_support : ∀ m, ∀ᵐ x ∂normalizeOn (μ m) B,
    x ∈ closure (pose m (code m x 0) '' resetDoublePyramid (cube m (code m x 0)) b)

/-- The depth-indexed physical swept-root coding used for computing both the first-letter
lists and the almost-everywhere dimension of the same normalized flux. -/
structure OctadicIndexedSweptCoding {n : ℕ} (I : ℕ → Type*) [∀ m, MeasurableSpace (I m)]
    [∀ m, Countable (I m)] [∀ m, MeasurableSingletonClass (I m)]
    (μ : ℕ → Measure (Ambient ((n+1)+1))) (B : Set (Ambient ((n+1)+1)))
    (L C a b : ℝ) where
  root : ∀ m, ProbabilityMeasure (ℕ → I m)
  stationary : ∀ m, ProbabilityMeasure (ℕ → I m)
  code : ∀ m, Ambient ((n+1)+1) → ℕ → I m
  measurable_code : ∀ m, Measurable (code m)
  root_eq : ∀ m, (root m : Measure (ℕ → I m)) = (normalizeOn (μ m) B).map (code m)
  age : ∀ m, I m → ℕ
  side : ∀ m, I m → ℝ
  side_eq : ∀ m i, side m i = L⁻¹ * (8 : ℝ) ^ (-(m : ℝ) - (age m i : ℝ))
  shift_invariant : ∀ m, MeasurePreserving (addressShift 1)
    (stationary m : Measure (ℕ → I m)) (stationary m : Measure (ℕ → I m))
  finite_entropy : ∀ m, Summable fun i : I m ↦
    Real.negMulLog ((stationary m : Measure (ℕ → I m)).real {x | x 0 = i})
  root_power : ∀ m, AddressPowerComparison (root m : Measure (ℕ → I m))
    (root m : Measure (ℕ → I m)) C a
  stationary_power : ∀ m, AddressPowerComparison (stationary m : Measure (ℕ → I m))
    (root m : Measure (ℕ → I m)) C a
  metric : ∀ m, AddressMetricCoding (root m : Measure (ℕ → I m)) (normalizeOn (μ m) B)
  trap : ∀ m, AddressBallTrap (metric m) (side m)
  cube : ∀ m, I m → Set (Ambient (n+1))
  pose : ∀ m, I m → Ambient ((n+1)+1) ≃ᵢ Ambient ((n+1)+1)
  diameter : ∀ m, I m → ℝ
  aperture : ∀ m i z, dropLast z ∈ cube m i → resetWall (cube m i) z ≤ side m i
  diameter_bound : ∀ m i, ∀ x ∈ cube m i, ∀ y ∈ cube m i, dist x y ≤ diameter m i
  size_bound : ∃ C₀ : ℝ, ∀ m i,
    diameter m i + 2*b*side m i ≤ C₀ * (L⁻¹ * resetOctadicSide m)
  coded_support : ∀ m, ∀ᵐ x ∂normalizeOn (μ m) B,
    x ∈ closure (pose m (code m x 0) '' resetDoublePyramid (cube m (code m x 0)) b)

/-- Regard one fixed alphabet as the constant family of depth alphabets.
All laws and geometric fields are unchanged under this specialization. -/
def OctadicSweptCoding.toIndexed {n : ℕ} {I : Type*} [MeasurableSpace I] [Countable I]
    [MeasurableSingletonClass I]
    {μ : ℕ → Measure (Ambient ((n+1)+1))} {B : Set (Ambient ((n+1)+1))}
    {L C a b : ℝ} (S : OctadicSweptCoding I μ B L C a b) :
    OctadicIndexedSweptCoding (fun _ ↦ I) μ B L C a b where
  root := S.root
  stationary := S.stationary
  code := S.code
  measurable_code := S.measurable_code
  root_eq := S.root_eq
  age := S.age
  side := S.side
  side_eq := S.side_eq
  shift_invariant := S.shift_invariant
  finite_entropy := S.finite_entropy
  root_power := S.root_power
  stationary_power := S.stationary_power
  metric := S.metric
  trap := S.trap
  cube := S.cube
  pose := S.pose
  diameter := S.diameter
  aperture := S.aperture
  diameter_bound := S.diameter_bound
  size_bound := S.size_bound
  coded_support := S.coded_support

private theorem swept_score_of_stationary_planar_coding
    {k : ℕ} {I : Type*} [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
    {U B : Set (Space (k+1))} (hU : IsOpen U) (hB : MeasurableSet B)
    (hConn : IsPreconnected U) (hUp : upperHalfSpace (k+3) ⊆ capVerticalSwap (k+2) ⁻¹' U)
    {H : ℝ} (hLow : ∀ z ∈ capVerticalSwap (k+2) ⁻¹' U, -H ≤ planarHeight z)
    (hComp : IsCompact (closure (U \ gluingHalfSpace (Fin.last (k+2)).castSucc)))
    (hCover : frontier U ⊆ B ∪ {x | x.ofLp (Fin.last (k+2)).castSucc = 0})
    {p : Space (k+1)} (hp : capVerticalSwap (k+2) p ∈ upperHalfSpace (k+3))
    (hMass : 0 < capPlanarEntranceMeasure hU B) (hFin : capPlanarEntranceMeasure hU B < ∞)
    (root π : ProbabilityMeasure (ℕ → I))
    (coding : AddressMetricCoding (root : Measure (ℕ → I)) (normalizeOn (capPlanarEntranceMeasure hU) B))
    {L C a : ℝ} (hL : 1 < L) (hC : 0 < C) (ha : 0 < a)
    (age : I → ℕ) (side : I → ℝ) (m : ℕ)
    (hside : ∀ i, side i = L⁻¹ * (8 : ℝ) ^ (-(m : ℝ) - (age i : ℝ)))
    (hStat : MeasurePreserving (addressShift 1) (π : Measure (ℕ → I)) (π : Measure (ℕ → I)))
    (hπ : AddressPowerComparison (π : Measure (ℕ → I)) (root : Measure (ℕ → I)) C a)
    (hEntropy : Summable fun i : I ↦ Real.negMulLog ((π : Measure (ℕ → I)).real {x | x 0 = i}))
    (hLog : Integrable (addressLogContraction side) (π : Measure (ℕ → I)))
    (trap : AddressBallTrap coding side) :
    wolff U p = max 0 (((∫ x, addressInfiniteConditionalInformation (π : Measure (ℕ → I)) x ∂π) /
      (∫ x, addressLogContraction side x ∂π)) - (k + 3 : ℕ)) := by
  let μ := normalizeOn (capPlanarEntranceMeasure hU) B
  let _ : IsProbabilityMeasure μ := normalizeOn_isProbabilityMeasure _ _ hMass hFin
  have hl : 0 < L := zero_lt_one.trans hL
  obtain ⟨he, hχ, hDim⟩ := ae_localDimension_of_stationary_addressPowerComparison
    (root : Measure (ℕ → I)) (π : Measure (ℕ → I)) μ coding hStat hC ha hπ
    (inv_pos.mpr hl) (inv_lt_one_of_one_lt₀ hL)
    (.of_forall fun x ↦ octadic_terminal_side_bounds age side m hl hside (x 0)) hEntropy hLog trap
  obtain ⟨hLeft, hRight⟩ := cap_aperture_measureClass hU hB hUp hLow hp
  have hPmass : harmonicMeasure U p B ≠ 0 := by
    intro h
    have hz : ((harmonicMeasure U p).restrict B) univ = 0 := by
      rwa [Measure.restrict_apply_univ]
    have hz' := hRight hz
    rw [Measure.restrict_apply_univ] at hz'
    exact hMass.ne' hz'
  let _ := harmonicMeasure_finite U p
  let _ : IsProbabilityMeasure (harmonicApertureMeasure U p B) :=
    normalizeOn_isProbabilityMeasure _ _ hPmass.bot_lt (measure_lt_top _ _)
  have hAC : harmonicApertureMeasure U p B ≪ μ := by
    unfold harmonicApertureMeasure μ normalizeOn
    exact (hLeft.smul_left _).smul_right (ENNReal.inv_ne_zero.mpr hFin.ne)
  have hCore : gluingHalfSpace (Fin.last (k+2)).castSucc ⊆ U := by
    intro z hz
    have hd : 0 < (capVerticalSwap (k+2) z).ofLp (Fin.last (k+3)) := by
      change 0 < z.ofLp ((Equiv.swap (Fin.last (k+3)) (Fin.last (k+2)).castSucc)
        (Fin.last (k+3)))
      rwa [Equiv.swap_apply_left]
    have h := hUp (show capVerticalSwap (k+2) z ∈ upperHalfSpace (k+3) from hd)
    change capVerticalSwap (k+2) (capVerticalSwap (k+2) z) ∈ U at h
    rwa [capVerticalSwap_involutive (k+2) z] at h
  have hpU : p ∈ U := by
    have h := hUp hp
    change capVerticalSwap (k+2) (capVerticalSwap (k+2) p) ∈ U at h
    rwa [capVerticalSwap_involutive (k+2) p] at h
  exact outward_wolff_eq_capped_aperture_rate (Fin.last (k+2)).castSucc
    hU hConn hCore hComp hpU hB hCover hPmass (div_nonneg he hχ.le)
    (ae_tendsto_localDimensionQuotient_of_absolutelyContinuous hAC hDim)


/-- A physical root age tail and the normalized grid list estimate give
the actual finite-pole Brownian Wolff bound at sufficiently large depths. -/
theorem eventually_indexed_swept_wolff_of_octadic_lists
    {k : ℕ} {I : ℕ → Type*} [∀ m, MeasurableSpace (I m)]
    [∀ m, Countable (I m)] [∀ m, MeasurableSingletonClass (I m)]
    (U : ℕ → Set (Space (k+1))) (hU : ∀ m, IsOpen (U m)) (B : Set (Space (k+1)))
    (hB : MeasurableSet B) (pole : ℕ → Space (k+1))
    (hConn : ∀ m, IsPreconnected (U m))
    (hUpper : ∀ m, upperHalfSpace (k+3) ⊆ capVerticalSwap (k+2) ⁻¹' U m)
    {H : ℝ} (hLower : ∀ m z, z ∈ capVerticalSwap (k+2) ⁻¹' U m → -H ≤ planarHeight z)
    (hComp : ∀ m, IsCompact (closure (U m \ gluingHalfSpace (Fin.last (k+2)).castSucc)))
    (hCover : ∀ m, frontier (U m) ⊆ B ∪ {x | x.ofLp (Fin.last (k+2)).castSucc = 0})
    (hPole : ∀ m, capVerticalSwap (k+2) (pole m) ∈ upperHalfSpace (k+3))
    (hPos : ∀ m, 0 < capPlanarEntranceMeasure (hU m) B)
    (hFin : ∀ m, capPlanarEntranceMeasure (hU m) B < ∞)
    {L C a b C₁ γ : ℝ} (hL : 1 < L) (hC : 0 < C) (ha : 0 < a) (hb : 0 ≤ b)
    (hC₁ : 0 ≤ C₁) (hγ : 0 < γ)
    (S : OctadicIndexedSweptCoding I (fun m ↦ capPlanarEntranceMeasure (hU m)) B L C a b)
    (hTail : ∀ m j, let μ := capPlanarEntranceMeasure (hU m)
      μ.real (B ∩ {x | terminalBlockSide L⁻¹ (m + S.age m (S.code m x 0)) <
        terminalBlockSide L⁻¹ (m+j)}) / μ.real B ≤ C₁ * (8:ℝ)^(-γ*(j:ℝ)))
    {d η D ε : ℝ} (hD : 0 < D) (hε : 0 < ε)
    (hFactor : 0 ≤ 1-C*ε^a) (hTarget : d+1-η < (1-C*ε^a)*D)
    (hGrid : ∀ᶠ m in atTop, ∀ T : Finset (Grid ((k+3)+1)),
        T.card ≤ octadicListLength L D m * 2^((k+3)+1) →
        capPlanarEntranceMeasure (hU m) (B ∩ cellEvent (octadicCoarseSide L m) T) /
          capPlanarEntranceMeasure (hU m) B ≤ ENNReal.ofReal ε) :
    ∀ᶠ m in atTop, d - (k+2:ℕ) - η < wolff (U m) (pole m) := by
  obtain ⟨C₀,hC₀⟩ := S.size_bound
  have hL₀ := zero_lt_one.trans hL
  have hList : ∀ᶠ m in atTop, ∀ A : Finset (I m), A.card ≤ octadicListLength L D m →
      (S.root m : Measure (ℕ → I m)).real {w | w 0 ∈ A} ≤ ε := by
    filter_upwards [hGrid, eventually_terminalWidth_le_octadicCoarseSide hL₀ C₀]
      with m hGridm hSize A hA
    rw [S.root_eq]
    exact physical_grid_address_list_bound_of_closed_supports (capPlanarEntranceMeasure (hU m)) B
      (S.code m) (S.measurable_code m) (S.cube m) (S.pose m) (S.side m) (S.diameter m)
      hb (octadicCoarseSide_pos hL₀ m) (S.aperture m) (S.diameter_bound m)
      (fun i ↦ (hC₀ m i).trans hSize) (S.coded_support m) hε.le hGridm A hA
  have hρ₀ : 0 ≤ (8:ℝ)^(-γ) := by positivity
  have hρ : (8:ℝ)^(-γ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hγ)
  have hAge (m j : ℕ) : (S.root m : Measure (ℕ → I m)).real {w | j < S.age m (w 0)} ≤
      C₁ * (((8:ℝ)^(-γ))^j) := by
    rw [S.root_eq]
    exact root_address_age_tail_of_physical_terminal_tail _ B _ (S.measurable_code m)
      (S.age m) (inv_pos.mpr hL₀) m (hTail m) j
  have hRate := eventually_address_rate_ratio_gt_of_indexed_octadic_inputs
    S.root S.stationary S.age S.side S.shift_invariant S.finite_entropy hL hD hC.le ha hC₁ hρ₀ hρ
    S.stationary_power S.side_eq hAge hList hFactor hTarget
  filter_upwards [hRate] with m hm
  have hLog := (stationary_addressLogContraction_le_of_octadic_root_tail
    (S.root m : Measure (ℕ → I m)) (S.stationary m : Measure (ℕ → I m))
    (S.age m) (S.side m) m hL hC.le ha hC₁ hρ₀ hρ (S.stationary_power m) (S.side_eq m) (hAge m)).1
  rw [swept_score_of_stationary_planar_coding (hU m) hB (hConn m) (hUpper m) (hLower m)
    (hComp m) (hCover m) (hPole m) (hPos m) (hFin m)
    (S.root m) (S.stationary m) (S.metric m) hL hC ha (S.age m) (S.side m) m (S.side_eq m)
    (S.shift_invariant m) (S.stationary_power m) (S.finite_entropy m) hLog (S.trap m)]
  apply lt_of_lt_of_le _ (le_max_right _ _)
  push_cast
  linarith


/-- The observation balls, predecessor placements, and discarded seam in a
retained cover of the frozen swept construction. -/
structure OctadicFrozenWindows {n : ℕ} {X I ι : Type*} [TopologicalSpace X]
    (G : ResetMotion (n+1) X I) (u : X) (p : Ambient (n+1)) (A : Set (Ambient (n+1)))
    {a C : ℝ} (F : ℕ → FrozenCapArray n ι a C) (B : Set (Ambient ((n+1)+1)))
    (K M τ H b Λ : ℝ) (δ : ENNReal) where
  Index : Type*
  finiteIndex : Fintype Index
  cell : Index → ι
  center : Index → Ambient (n+1)
  scale : Index → ℝ
  scale_pos : ∀ j, 0 < scale j
  turn : Index → Ambient (n+1) ≃ₗᵢ[ℝ] Ambient (n+1)
  pole : ∀ j, exitSimilarity (center j) (scale_pos j) (turn j) p ∈ upperHalfSpace n
  cutoff_eq : ∀ m j, (F m).middleProductBase (cell j) =
    exitSimilarity (center j) (scale_pos j) (turn j) '' G.widthCutoff u m
  upper : ∀ m j, upperHalfSpace n ⊆
    exitSimilarity (center j) (scale_pos j) (turn j) '' G.widthCutoff u m
  lower : ∀ j z, z ∈ exitSimilarity (center j) (scale_pos j) (turn j) '' G.fluid u →
    -H ≤ planarHeight z
  corkscrews : ∀ m j, TwoSidedPhaseBalls
    (exitSimilarity (center j) (scale_pos j) (turn j) '' G.widthCutoff u m) b
  isolated_models : ∀ m j, OutwardPhaseModels (n+1) K M τ
    (planarProductDomain (exitSimilarity (center j) (scale_pos j) (turn j) '' G.widthCutoff u m))
  projectionRegion : Index → Set (Ambient (n+1))
  measurable_projectionRegion : ∀ j, MeasurableSet (projectionRegion j)
  bounded_projectionRegion : ∀ j, Bornology.IsBounded (projectionRegion j)
  projection_root : ∀ j, projectionRegion j ∩
    frontier (exitSimilarity (center j) (scale_pos j) (turn j) '' G.fluid u) ⊆
      exitSimilarity (center j) (scale_pos j) (turn j) '' A
  observation : ℕ → Index → Ambient ((n+1)+1)
  radius : ℕ → Index → ℝ
  frontier_observation : ∀ m j, observation m j ∈ frontier (capVerticalSwap n ⁻¹' (F m).domain)
  centerBound : ℝ
  centerBound_nonneg : 0 ≤ centerBound
  norm_observation : ∀ m j, ‖observation m j‖ ≤ centerBound
  lo : ℝ
  hi : ℝ
  lo_pos : 0 < lo
  lo_le_hi : lo ≤ hi
  bounds_radius : ∀ m j, lo ≤ radius m j ∧ radius m j ≤ hi
  window : ∀ m j z, capVerticalSwap n z ∈ ball (observation m j) (Λ*radius m j) →
    let y := z.ofLp (Fin.last (n+1))
    (F m).width ≤ y - (F m).lo ∧ (F m).width ≤ (F m).hi - y ∧
      dropLast (dropLast z) ∈ (F m).footprint y (cell j)
  projection : ∀ m j z, capVerticalSwap n z ∈ ball (observation m j) (Λ*radius m j) →
    Harmonic.dropLast z ∈ projectionRegion j
  discard : ℕ → Set (Ambient ((n+1)+1))
  cover : ∀ m, (B ∩ frontier (F m).domain) \ discard m ⊆ ⋃ j, frozenMiddleWindow (F m) (observation m j) (radius m j)
  discard_mass : ∀ᶠ m in atTop, capPlanarEntranceMeasure (F m).isOpen_domain (discard m) ≤ δ

/-- A measured retained cover can be used with any larger error budget. -/
def OctadicFrozenWindows.weaken_discard
    {n : ℕ} {X I ι : Type*} [TopologicalSpace X]
    {G : ResetMotion (n+1) X I} {u : X} {p : Ambient (n+1)} {A : Set (Ambient (n+1))}
    {a C : ℝ} {F : ℕ → FrozenCapArray n ι a C} {B : Set (Ambient ((n+1)+1))}
    {K M τ H b Λ : ℝ} {δ e : ENNReal}
    (W : OctadicFrozenWindows G u p A F B K M τ H b Λ δ) (h : δ ≤ e) :
    OctadicFrozenWindows G u p A F B K M τ H b Λ e :=
  { W with discard_mass := W.discard_mass.mono (fun _ hW ↦ hW.trans h) }

/-- Physical recordings for the tails of the first-level cut sizes, in
last-vertical planar coordinates. The only tail cover is by the actual
recorded affine cuts and the two cap-tip planes. -/
structure OctadicSweptTerminalRecords {k : ℕ} {I : Type*} [MeasurableSpace I]
    [Countable I] [MeasurableSingletonClass I]
    {U : ℕ → Set (Space (k+1))} (hU : ∀ m, IsOpen (U m))
    (B : Set (Space (k+1))) {L C a b : ℝ}
    (S : OctadicSweptCoding I (fun m ↦ capPlanarEntranceMeasure (hU m)) B L C a b) where
  rootCenter : Space (k+1)
  rootRadius : ℝ
  rootRadius_pos : 0 < rootRadius
  radiusFactor : ℝ
  radiusFactor_pos : 0 < radiusFactor
  cutFactor : ℝ
  cutFactor_pos : 0 < cutFactor
  tipFactor : ℝ
  tipFactor_pos : 0 < tipFactor
  massRatio : ℝ
  massRatio_nonneg : 0 ≤ massRatio
  mass_bound : ∀ m,
    let μ := planarEntranceMeasure ((hU m).preimage (continuous_capVerticalSwap (k+2)))
    μ.real (ball rootCenter (2*rootRadius)) ≤ massRatio *
      μ.real (capVerticalSwap (k+2) ⁻¹' B)
  overlap : ℕ
  Index : ℕ → ℕ → Type*
  finiteIndex : ∀ m e, Fintype (Index m e)
  center : ∀ m e, Index m e → Space (k+1)
  direction : ∀ m e, Index m e → Submodule ℝ (Space (k+1))
  anchor : ∀ m e, Index m e → Space (k+1)
  codim : ∀ m e i, 2 ≤ Module.finrank ℝ (direction m e i)ᗮ
  enclosed : ∀ m e i, ball (center m e i) (2*(radiusFactor*terminalBlockSide L⁻¹ e)) ⊆
    ball rootCenter (2*rootRadius)
  overlap_bound : ∀ m e x, ({i : Index m e |
    x ∈ ball (center m e i) (2*(radiusFactor*terminalBlockSide L⁻¹ e))} : Set (Index m e)).ncard ≤ overlap
  tip : Bool → ℝ
  cover : ∀ m j, capVerticalSwap (k+2) ⁻¹' (B ∩
      {x | terminalBlockSide L⁻¹ (m + S.age m (S.code m x 0)) < terminalBlockSide L⁻¹ (m+j)}) ⊆
    (⋃ e ∈ (Finset.range (m+j/2+1) : Finset ℕ), ⋃ i : Index m e,
      entryTube {z | z-anchor m e i ∈ direction m e i}
        (cutFactor*terminalBlockSide L⁻¹ (m+j)) ∩
          ball (center m e i) (radiusFactor*terminalBlockSide L⁻¹ e)) ∪
    (⋃ i : Bool, entryTube (terminalCapTipPlane (tip i))
      (tipFactor*terminalBlockSide L⁻¹ (j/2)) ∩ ball rootCenter rootRadius)

/-- In last-vertical coordinates, the actual cut neighborhoods and the
two tip neighborhoods used for one cutoff and one tail threshold. -/
def octadicRecordedTerminalCutCover {k : ℕ} (pitch : ℝ)
    (rootCenter : Space (k+1)) (rootRadius radiusFactor cutFactor tipFactor : ℝ)
    {Index : ℕ → Type*} (center : ∀ e, Index e → Space (k+1))
    (direction : ∀ e, Index e → Submodule ℝ (Space (k+1)))
    (anchor : ∀ e, Index e → Space (k+1)) (tip : Bool → TerminalAffineCut (k+1+3)) (m j : ℕ) :
    Set (Space (k+1)) :=
  (⋃ e ∈ (Finset.range (m+j/2+1) : Finset ℕ), ⋃ i : Index e,
    entryTube {z | z-anchor e i ∈ direction e i} (cutFactor*terminalBlockSide pitch (m+j)) ∩
      ball (center e i) (radiusFactor*terminalBlockSide pitch e)) ∪
  (⋃ i : Bool, entryTube (tip i).points
    (tipFactor*terminalBlockSide pitch (j/2)) ∩ ball rootCenter rootRadius)

/-- Physical cut and tip records for the depth-specific address law.
Coverage is measured by the actual planar entrance measure of the swapped phase. -/
structure OctadicIndexedSweptTerminalRecords {k : ℕ} {I : ℕ → Type*}
    [∀ m, MeasurableSpace (I m)] [∀ m, Countable (I m)] [∀ m, MeasurableSingletonClass (I m)]
    {U : ℕ → Set (Space (k+1))} (hU : ∀ m, IsOpen (U m))
    (B : Set (Space (k+1))) {L C a b : ℝ}
    (S : OctadicIndexedSweptCoding I (fun m ↦ capPlanarEntranceMeasure (hU m)) B L C a b) where
  rootCenter : Space (k+1)
  rootRadius : ℝ
  rootRadius_pos : 0 < rootRadius
  radiusFactor : ℝ
  radiusFactor_pos : 0 < radiusFactor
  cutFactor : ℝ
  cutFactor_pos : 0 < cutFactor
  tipFactor : ℝ
  tipFactor_pos : 0 < tipFactor
  massRatio : ℝ
  massRatio_nonneg : 0 ≤ massRatio
  mass_bound : ∀ m,
    let μ := planarEntranceMeasure ((hU m).preimage (continuous_capVerticalSwap (k+2)))
    μ.real (ball rootCenter (2*rootRadius)) ≤ massRatio *
      μ.real (capVerticalSwap (k+2) ⁻¹' B)
  overlap : ℕ
  Index : ℕ → ℕ → Type*
  finiteIndex : ∀ m e, Fintype (Index m e)
  center : ∀ m e, Index m e → Space (k+1)
  direction : ∀ m e, Index m e → Submodule ℝ (Space (k+1))
  anchor : ∀ m e, Index m e → Space (k+1)
  codim : ∀ m e i, 2 ≤ Module.finrank ℝ (direction m e i)ᗮ
  enclosed : ∀ m e i, ball (center m e i) (2*(radiusFactor*terminalBlockSide L⁻¹ e)) ⊆
    ball rootCenter (2*rootRadius)
  overlap_bound : ∀ m e x, ({i : Index m e |
    x ∈ ball (center m e i) (2*(radiusFactor*terminalBlockSide L⁻¹ e))} : Set (Index m e)).ncard ≤ overlap
  tip : Bool → TerminalAffineCut (k+1+3)
  cover : ∀ m j,
    let ν := planarEntranceMeasure ((hU m).preimage (continuous_capVerticalSwap (k+2)))
    ∀ᵐ z ∂ν, z ∈ capVerticalSwap (k+2) ⁻¹' (B ∩
      {x | terminalBlockSide L⁻¹ (m + S.age m (S.code m x 0)) < terminalBlockSide L⁻¹ (m+j)}) →
      z ∈ octadicRecordedTerminalCutCover L⁻¹ rootCenter rootRadius radiusFactor cutFactor tipFactor
        (center m) (direction m) (anchor m) tip m j

/-- Keep the very same cut records when the depth alphabet is constant. -/
def OctadicSweptTerminalRecords.toIndexed {k : ℕ} {I : Type*} [MeasurableSpace I]
    [Countable I] [MeasurableSingletonClass I]
    {U : ℕ → Set (Space (k+1))} {hU : ∀ m, IsOpen (U m)}
    {B : Set (Space (k+1))} {L C a b : ℝ}
    {S : OctadicSweptCoding I (fun m ↦ capPlanarEntranceMeasure (hU m)) B L C a b}
    (T : OctadicSweptTerminalRecords hU B S) :
    OctadicIndexedSweptTerminalRecords hU B S.toIndexed where
  rootCenter := T.rootCenter
  rootRadius := T.rootRadius
  rootRadius_pos := T.rootRadius_pos
  radiusFactor := T.radiusFactor
  radiusFactor_pos := T.radiusFactor_pos
  cutFactor := T.cutFactor
  cutFactor_pos := T.cutFactor_pos
  tipFactor := T.tipFactor
  tipFactor_pos := T.tipFactor_pos
  massRatio := T.massRatio
  massRatio_nonneg := T.massRatio_nonneg
  mass_bound := T.mass_bound
  overlap := T.overlap
  Index := T.Index
  finiteIndex := T.finiteIndex
  center := T.center
  direction := T.direction
  anchor := T.anchor
  codim := T.codim
  enclosed := T.enclosed
  overlap_bound := T.overlap_bound
  tip := fun i ↦ terminalCapTipCut (T.tip i)
  cover := fun m j ↦ Eventually.of_forall (fun _ hz ↦ T.cover m j hz)

/-- Quantitative decay of the actual short-terminal events, uniformly in
the cutoff. Only the literal letter at each depth enters the event. -/
theorem OctadicIndexedSweptTerminalRecords.decay {k : ℕ} {I : ℕ → Type*}
    [∀ m, MeasurableSpace (I m)] [∀ m, Countable (I m)] [∀ m, MeasurableSingletonClass (I m)]
    {U : ℕ → Set (Space (k+1))} {hU : ∀ m, IsOpen (U m)}
    {B : Set (Space (k+1))} (hB : MeasurableSet B) {L C a b K M τ : ℝ}
    {S : OctadicIndexedSweptCoding I (fun m ↦ capPlanarEntranceMeasure (hU m)) B L C a b}
    (T : OctadicIndexedSweptTerminalRecords hU B S) (hL : 0 < L)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hShape : ∀ m, OutwardPhaseModels (k+3) K M τ (capVerticalSwap (k+2) ⁻¹' U m))
    (hPos : ∀ m, 0 < capPlanarEntranceMeasure (hU m) B)
    (hFin : ∀ m, capPlanarEntranceMeasure (hU m) B < ∞) :
    ∃ C₁ γ : ℝ, 0 < C₁ ∧ 0 < γ ∧
      ∀ m j, let μ := capPlanarEntranceMeasure (hU m)
        μ.real (B ∩ {x | terminalBlockSide L⁻¹ (m + S.age m (S.code m x 0)) <
          terminalBlockSide L⁻¹ (m+j)}) / μ.real B ≤ C₁ * (8:ℝ)^(-γ*(j:ℝ)) := by
  let v := capVerticalSwap (k+2)
  let D : ℕ → Set (Space (k+1)) := fun m ↦ v ⁻¹' U m
  let hD (m : ℕ) : IsOpen (D m) := (hU m).preimage (continuous_capVerticalSwap (k+2))
  let E (m j : ℕ) := B ∩ {x | terminalBlockSide L⁻¹ (m + S.age m (S.code m x 0)) <
    terminalBlockSide L⁻¹ (m+j)}
  have hMeas (m j : ℕ) : MeasurableSet (E m j) := by
    refine hB.inter (measurableSet_lt ?_ measurable_const)
    exact (measurable_of_countable (fun i ↦ terminalBlockSide L⁻¹ (m+S.age m i))).comp
      ((measurable_pi_apply 0).comp (S.measurable_code m))
  have hMap (m : ℕ) (Z : Set (Space (k+1))) (hZ : MeasurableSet Z) :
      (capPlanarEntranceMeasure (hU m)).real Z = (planarEntranceMeasure (hD m)).real (v ⁻¹' Z) := by
    rw [measureReal_def, measureReal_def, capPlanarEntranceMeasure,
      Measure.map_apply (continuous_capVerticalSwap (k+2)).measurable hZ]
  have hRoot m : 0 < (planarEntranceMeasure (hD m)).real (v ⁻¹' B) := by
    rw [← hMap m B hB]
    exact ENNReal.toReal_pos (hPos m).ne' (hFin m).ne
  obtain ⟨C₁, γ, hC₁, hγ, hTail⟩ := phase_planar_terminal_tail_of_affine_tip_records (n := k+2)
    hK hM hτ hτK (inv_pos.mpr hL) T.radiusFactor_pos T.cutFactor_pos T.tipFactor_pos
      T.rootRadius_pos T.massRatio_nonneg T.overlap
  let _ := T.finiteIndex
  refine ⟨C₁, γ, hC₁, hγ, fun m j ↦ ?_⟩
  let covered (m j : ℕ) := octadicRecordedTerminalCutCover L⁻¹ T.rootCenter T.rootRadius
    T.radiusFactor T.cutFactor T.tipFactor (T.center m) (T.direction m) (T.anchor m) T.tip m j
  let retained (m j : ℕ) := (v ⁻¹' E m j) ∩ covered m j
  have hCovered (m j : ℕ) : retained m j ⊆ covered m j := inter_subset_right
  have hMeasure (m j : ℕ) :
      (planarEntranceMeasure (hD m)).real (retained m j) =
        (planarEntranceMeasure (hD m)).real (v ⁻¹' E m j) := by
    have hAe : retained m j =ᵐ[planarEntranceMeasure (hD m)] v ⁻¹' E m j := by
      filter_upwards [T.cover m j] with z hz
      exact ⟨fun h ↦ h.1,fun h ↦ ⟨h,hz h⟩⟩
    exact congrArg ENNReal.toReal (measure_congr hAe)
  have h := hTail D hD hShape (fun _ ↦ v ⁻¹' B) T.rootCenter hRoot T.mass_bound
    T.Index T.center T.direction T.anchor T.codim T.enclosed T.overlap_bound
    T.tip retained hCovered m j
  rw [hMeasure, ← hMap m (E m j) (hMeas m j), ← hMap m B hB] at h
  exact h


/-- Choose the allowed frozen seam mass before choosing the pitch, then
raise the actual Wolff score up to the prescribed loss. The hypotheses specify the physical cap
and first-level supports, retained windows and their seam, and the
recorded terminal-cut cover. List concentration and the raised score
follow from these inputs and the predecessor's exact aperture law. -/
theorem exists_actual_octadic_indexed_swept_raise_with_exception
    {k : ℕ} {X J : Type*} [TopologicalSpace X]
    (G : ResetMotion (k+3) X J) (hMount : G.Mounted) (u : X)
    (p : Space k) (A : Set (Space k)) (hA : MeasurableSet A)
    (hOldConn : IsPreconnected (G.fluid u)) (hOldUpper : upperHalfSpace (k+2) ⊆ G.fluid u)
    (hOldComp : IsCompact (closure (G.fluid u \ upperHalfSpace (k+2))))
    (hp : p ∈ upperHalfSpace (k+2))
    (hOldCover : frontier (G.fluid u) ⊆ A ∪ {x | x.ofLp (Fin.last (k+2)) = 0})
    (hOldMass : harmonicMeasure (G.fluid u) p A ≠ 0) {d : ℝ≥0}
    (hd : (k+2:ℕ) < (d : ℝ))
    (hDim : ∀ᵐ x ∂harmonicApertureMeasure (G.fluid u) p A,
      Tendsto (localDimensionQuotient (harmonicApertureMeasure (G.fluid u) p A) x)
        (𝓝[>] 0) (𝓝 (d : ℝ)))
    {a C bReset K M τ Kout Mout τout H R r ell b b' Ce ae bp : ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1) (hC : 0 ≤ C) (hbReset : 0 ≤ bReset)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hKout : 1 ≤ Kout) (hMout : (Kout+3)*(32*Kout) ≤ Mout)
    (hτout : 0 ≤ τout) (hτKout : τout ≤ 1/(16*Kout^2))
    (hH : 0 < H) (hr : 0 < r) (hell : 0 < ell) (hb' : 0 ≤ b') (hbb : b' < b)
    (hCe : 0 < Ce) (hae : 0 < ae) (hbp : 0 < bp)
    (o : Space (k+1)) {η : ℝ} (hη : 0 < η) :
    ∃ Λ : ℝ, 1 < Λ ∧ ∃ e : ENNReal, 0 < e ∧
    ∀ {ι : Type*} {L : ℝ}, 1 < L →
    ∀ (F : ℕ → FrozenCapArray (k+2) ι a C) (U : ℕ → Set (Space (k+1)))
    (hU : ∀ m, IsOpen (U m)) (_hsub : ∀ m, (F m).domain ⊆ U m)
    (_hShape : ∀ m, OutwardPhaseModels (k+3) K M τ (capVerticalSwap (k+2) ⁻¹' (F m).domain))
    (_hShapeU : ∀ m, OutwardPhaseModels (k+3) Kout Mout τout (capVerticalSwap (k+2) ⁻¹' U m))
    (_hConn : ∀ m, IsPreconnected (U m))
    (_hLower : ∀ m z, z ∈ U m → -H ≤ z.ofLp (Fin.last (k+2)).castSucc)
    (_hThin : ∀ m, doublePyramidRoot (capVerticalSwap (k+2) ⁻¹' (F m).domain) o ell b ⊆
      closedThinPyramid o ell b')
    (_hAnchor : ∀ m, ∃ x ∈ frontier (capVerticalSwap (k+2) ⁻¹' (F m).domain),
      ‖x‖ ≤ R ∧ ball x r ⊆ rootDoublePyramid o ell b)
    (pole : ℕ → Space (k+1))
    (_hPole : ∀ m, capVerticalSwap (k+2) (pole m) ∈ upperHalfSpace (k+3))
    (_hComp : ∀ m, IsCompact (closure (U m \ gluingHalfSpace (Fin.last (k+2)).castSucc))),
    let B := capVerticalSwap (k+2) ⁻¹' rootDoublePyramid o ell b
    (∀ m, frontier (U m) ⊆ B ∪ {x | x.ofLp (Fin.last (k+2)).castSucc = 0}) →
    Nonempty (OctadicFrozenWindows G u p A F B K M τ H bp Λ e) →
    ∀ {I : ℕ → Type*} [∀ m, MeasurableSpace (I m)] [∀ m, Countable (I m)]
      [∀ m, MeasurableSingletonClass (I m)]
      (S : OctadicIndexedSweptCoding I (fun m ↦ capPlanarEntranceMeasure (hU m)) B L Ce ae bReset)
      (_T : OctadicIndexedSweptTerminalRecords hU B S)
      (V W E : ℕ → Set (Space (k+1)))
      (_hW : ∀ m, IsClosed (W m)) (_hE : ∀ m, MeasurableSet (E m))
      (_hException : ∀ m, V m \ (F m).domain ⊆ W m)
      (_hWitnessFoot : ∀ m, V m \ (F m).domain ⊆ B)
      (_hWitnessMass : ∀ᶠ m in atTop, capPlanarEntranceMeasure (F m).isOpen_domain (E m) ≤ e)
      {gap : ℝ} (_hGap : 0 < gap)
      (_hBuffer : ∀ m x, x ∉ E m → ∀ z ∈ W m, gap ≤ dist z x)
      (clearance : ∀ m, I m → ℝ) (_hclear : ∀ m i, 0 < clearance m i)
      (_hMark : ∀ m i, MarkedResetFace (V m) (S.cube m i) (S.pose m i)
        (S.side m i) (clearance m i))
      (_hSupport : ∀ m, U m \ V m ⊆ ⋃ i, S.pose m i '' resetDoublePyramid (S.cube m i) bReset)
      (_hParent : ∀ m i, S.pose m i '' resetDoublePyramid (S.cube m i) bReset ⊆ B),
      ∀ᶠ m in atTop, wolff (G.fluid u) p - η < wolff (U m) (pole m) := by
  obtain ⟨loss, ε, hLoss, _, hD, hε, _, hFactor, hTarget⟩ :=
    exists_octadic_list_loss_parameters (D := (d : ℝ)+1) (C := Ce) (by positivity)
      zero_lt_one hη hae
  let D := (d : ℝ)+1-loss
  have hExponent : D < (d : ℝ)+1 := by dsimp [D]; linarith
  obtain ⟨c,hc,hRepeated⟩ := uniform_capDoublePyramid_repeated_root_lists_off_exception_uniform_index
    (n := k+2) (a := a) (C := C) (R := R) hK hM hτ hτK hH hr
  obtain ⟨Λ,hΛ,hFrozen⟩ := uniform_frozen_cap_octadic_predecessor_small_lists_before_pitch_uniform_index
    (a := a) (C := C) G hMount u hA hOldMass hDim hK hM hτ hτK hbp
  let Eε := ENNReal.ofReal ε * ((c/2 : ℝ≥0) : ENNReal)
  have hEε : 0 < Eε := by
    dsimp [Eε]
    apply ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hε).ne'
    exact_mod_cast (half_pos hc).ne'
  have hc' : 0 < ((c/2 : ℝ≥0) : ENNReal) := by exact_mod_cast half_pos hc
  have hHalf : 0 < Eε/2 := ENNReal.div_pos hEε.ne' (by norm_num)
  obtain ⟨δ,hδ,hδbudget⟩ := exists_between (lt_min hc' hHalf)
  have hδc := hδbudget.trans_le (min_le_left ..)
  have hδHalf := hδbudget.trans_le (min_le_right ..)
  have hδε : δ+δ < Eε := (ENNReal.add_lt_add hδHalf hδHalf).trans_eq (ENNReal.add_halves _)
  obtain ⟨e,he,heδ⟩ := exists_between hδ
  refine ⟨Λ,hΛ,e,he,?_⟩
  intro ι L hL F U hU hsub hShape hShapeU hConn hLower hThin hAnchor pole hPole hComp
    B hCover hWindows I _ _ _ S T V Wbad E hW hE hException hWitnessFoot hWitnessMass gap hGap hBuffer clearance hclear hMark hSupport hParent
  have hL₀ := zero_lt_one.trans hL
  have hB : MeasurableSet B := (isOpen_rootDoublePyramid o ell b).measurableSet.preimage
    (continuous_capVerticalSwap (k+2)).measurable
  have hFloorU (m : ℕ) (z : Space (k+1)) (hz : z ∈ capVerticalSwap (k+2) ⁻¹' U m) :
      -H ≤ planarHeight z := by
    have h := hLower m (capVerticalSwap (k+2) z) hz
    change -H ≤ z.ofLp ((Equiv.swap (Fin.last (k+3)) (Fin.last (k+2)).castSucc)
      (Fin.last (k+2)).castSucc) at h
    rwa [Equiv.swap_apply_right] at h
  have hFloorF (m : ℕ) (z : Space (k+1))
      (hz : z ∈ capVerticalSwap (k+2) ⁻¹' (F m).domain) : -H ≤ planarHeight z :=
    hFloorU m z (preimage_mono (hsub m) hz)
  have hNorm (m : ℕ) :
      normalizeOn (capPlanarEntranceMeasure (hU m)) B univ = 1 := by
    have h : (S.root m : Measure (ℕ → I m)) univ = 1 := (S.root m).property.measure_univ
    rw [S.root_eq m, Measure.map_apply (S.measurable_code m) MeasurableSet.univ, preimage_univ] at h
    exact h
  have hMass (m : ℕ) : 0 < capPlanarEntranceMeasure (hU m) B ∧
      capPlanarEntranceMeasure (hU m) B < ∞ := by
    have h := hNorm m
    rw [normalizeOn, smul_apply, Measure.restrict_apply_univ, smul_eq_mul] at h
    constructor
    · by_contra! hz
      rw [le_zero_iff.mp hz, mul_zero] at h
      exact zero_ne_one h
    · by_contra! hz
      rw [top_le_iff.mp hz, ENNReal.inv_top, zero_mul] at h
      exact zero_ne_one h
  obtain ⟨C₁,γ,hC₁,hγ,hTail⟩ := T.decay hB hL₀ hKout hMout hτout hτKout hShapeU
    (fun m ↦ (hMass m).1) (fun m ↦ (hMass m).2)
  have hOldScore := outward_wolff_eq_capped_aperture_rate (Fin.last (k+2)) (G.open_fluid u)
    hOldConn hOldUpper hOldComp (hOldUpper hp) hA hOldCover hOldMass d.coe_nonneg hDim
  rw [max_eq_right (sub_nonneg.mpr hd.le)] at hOldScore
  rw [hOldScore]
  apply eventually_indexed_swept_wolff_of_octadic_lists U hU B hB pole hConn
    (fun m ↦ (hShapeU m).upper) hFloorU hComp hCover hPole
    (fun m ↦ (hMass m).1) (fun m ↦ (hMass m).2) hL hCe hae hbReset hC₁.le hγ S hTail
    (d := (d : ℝ)) (D := D) (ε := ε) hD hε hFactor hTarget
  obtain ⟨W⟩ := hWindows
  let _ := W.finiteIndex
  have hSmall := hFrozen (ι := ι) hL₀ hH W.centerBound_nonneg W.lo_pos W.lo_le_hi F W.cell
    W.center W.scale W.scale_pos W.turn W.cutoff_eq W.pole W.upper W.lower W.corkscrews hShape
    W.isolated_models hFloorF W.projectionRegion W.measurable_projectionRegion
    W.bounded_projectionRegion W.projection_root W.observation W.radius W.frontier_observation
    W.norm_observation W.bounds_radius W.window W.projection
    (fun m ↦ B ∩ frontier (F m).domain) W.discard W.cover hExponent
    (2^((k+3)+1)*3^((k+3)+1)) heδ W.discard_mass
  have hSide (m : ℕ) (i : I m) : S.side m i ≤ L⁻¹ * resetOctadicSide m := by
    rw [S.side_eq, resetOctadicSide, inv_pow, ← Real.rpow_natCast,
      ← Real.rpow_neg (by norm_num)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (S.age m i)]))
      (inv_nonneg.mpr hL₀.le)
  have hOld : ∀ᶠ m in atTop, ∀ T : Finset (Grid ((k+3)+1)),
      T.card ≤ (octadicListLength L D m * 2^((k+3)+1))*3^((k+3)+1) →
      capPlanarEntranceMeasure (F m).isOpen_domain (B ∩ cellEvent (octadicCoarseSide L m) T) ≤ δ := by
    filter_upwards [hSmall] with m hm V hV
    have hOut (z : Space (k+1)) (hz : 0 < z.ofLp (Fin.last (k+2)).castSucc) : z ∈ (F m).domain := by
      have hs : capVerticalSwap (k+2) z ∈ upperHalfSpace (k+3) := by
        change 0 < z.ofLp ((Equiv.swap (Fin.last (k+3)) (Fin.last (k+2)).castSucc)
          (Fin.last (k+3)))
        rwa [Equiv.swap_apply_left]
      have h := (hShape m).upper hs
      change capVerticalSwap (k+2) (capVerticalSwap (k+2) z) ∈ (F m).domain at h
      rwa [capVerticalSwap_involutive (k+2) z] at h
    have hFront := capPlanarEntranceMeasure_ae_frontier (F m).isOpen_domain hOut
      (fun x hx ↦ hLower m x (hsub m hx))
    have hEq : capPlanarEntranceMeasure (F m).isOpen_domain (B ∩ cellEvent (octadicCoarseSide L m) V) =
        capPlanarEntranceMeasure (F m).isOpen_domain
          ((B ∩ frontier (F m).domain) ∩ cellEvent (octadicCoarseSide L m) V) :=
      measure_congr (hFront.mono fun _ hf ↦
        ⟨fun h ↦ ⟨⟨h.1,hf⟩,h.2⟩, fun h ↦ ⟨h.1.1,h.2⟩⟩)
    rw [hEq]
    exact (hm V (by simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hV)).le
  have hFoot (m : ℕ) : U m \ (F m).domain ⊆ B := by
    intro z hz
    by_cases hzV : z ∈ V m
    · exact hWitnessFoot m ⟨hzV,hz.2⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hSupport m ⟨hz.1,hzV⟩)
      exact hParent m i hi
  have hFinite (m : ℕ) : FiniteExits (U m) :=
    finiteExits_of_lower_coordinate (Fin.last (k+2)).castSucc (hLower m)
  obtain ⟨err,hErr,hMove⟩ := exists_cap_planar_octadic_displacement_off_exception
    (n := k+2) (ι := ι) ha ha₁ hC hbReset hL₀
  have hGrid := hRepeated (ι := ι) o hell hb' hbb F U hU hsub hShape hLower hThin hAnchor hFoot
    (octadicCoarseSide L) (octadicCoarseSide_pos hL₀) (tendsto_octadicCoarseSide_zero hL₀)
    (fun m ↦ octadicListLength L D m*2^((k+3)+1)) err hErr E hE
    (hMove F V U Wbad E hU hFinite hW hException hGap hBuffer S.cube S.pose S.side clearance
      hclear hSide hMark hSupport) heδ hδc hδε hWitnessMass hOld
  exact hGrid.mono (fun _ h T hT ↦ (h T hT).le)


/-- Specialize the exceptional-region transfer to the unchanged frozen cap. -/
theorem exists_actual_octadic_indexed_swept_wolff_raise_budget
    {k : ℕ} {X ι J : Type*} {I : ℕ → Type*} [TopologicalSpace X]
    [∀ m, MeasurableSpace (I m)] [∀ m, Countable (I m)] [∀ m, MeasurableSingletonClass (I m)]
    (G : ResetMotion (k+3) X J) (hMount : G.Mounted) (u : X)
    (p : Space k) (A : Set (Space k)) (hA : MeasurableSet A)
    (hOldConn : IsPreconnected (G.fluid u)) (hOldUpper : upperHalfSpace (k+2) ⊆ G.fluid u)
    (hOldComp : IsCompact (closure (G.fluid u \ upperHalfSpace (k+2))))
    (hp : p ∈ upperHalfSpace (k+2))
    (hOldCover : frontier (G.fluid u) ⊆ A ∪ {x | x.ofLp (Fin.last (k+2)) = 0})
    (hOldMass : harmonicMeasure (G.fluid u) p A ≠ 0) {d : ℝ≥0}
    (hd : (k+2:ℕ) < (d : ℝ))
    (hDim : ∀ᵐ x ∂harmonicApertureMeasure (G.fluid u) p A,
      Tendsto (localDimensionQuotient (harmonicApertureMeasure (G.fluid u) p A) x)
        (𝓝[>] 0) (𝓝 (d : ℝ)))
    {a C bReset K M τ H R r ell b b' Ce ae bp : ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1) (hC : 0 ≤ C) (hbReset : 0 ≤ bReset)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hH : 0 < H) (hr : 0 < r) (hell : 0 < ell) (hb' : 0 ≤ b') (hbb : b' < b)
    (hCe : 0 < Ce) (hae : 0 < ae) (hbp : 0 < bp)
    (o : Space (k+1)) {η : ℝ} (hη : 0 < η) :
    ∃ Λ : ℝ, 1 < Λ ∧ ∃ e : ENNReal, 0 < e ∧
    ∀ {L : ℝ}, 1 < L →
    ∀ (F : ℕ → FrozenCapArray (k+2) ι a C) (U : ℕ → Set (Space (k+1)))
    (hU : ∀ m, IsOpen (U m)) (_hsub : ∀ m, (F m).domain ⊆ U m)
    (_hShape : ∀ m, OutwardPhaseModels (k+3) K M τ (capVerticalSwap (k+2) ⁻¹' (F m).domain))
    (_hShapeU : ∀ m, OutwardPhaseModels (k+3) K M τ (capVerticalSwap (k+2) ⁻¹' U m))
    (_hConn : ∀ m, IsPreconnected (U m))
    (_hLower : ∀ m z, z ∈ U m → -H ≤ z.ofLp (Fin.last (k+2)).castSucc)
    (_hThin : ∀ m, doublePyramidRoot (capVerticalSwap (k+2) ⁻¹' (F m).domain) o ell b ⊆
      closedThinPyramid o ell b')
    (_hAnchor : ∀ m, ∃ x ∈ frontier (capVerticalSwap (k+2) ⁻¹' (F m).domain),
      ‖x‖ ≤ R ∧ ball x r ⊆ rootDoublePyramid o ell b)
    (pole : ℕ → Space (k+1))
    (_hPole : ∀ m, capVerticalSwap (k+2) (pole m) ∈ upperHalfSpace (k+3))
    (_hComp : ∀ m, IsCompact (closure (U m \ gluingHalfSpace (Fin.last (k+2)).castSucc))),
    let B := capVerticalSwap (k+2) ⁻¹' rootDoublePyramid o ell b
    (∀ m, frontier (U m) ⊆ B ∪ {x | x.ofLp (Fin.last (k+2)).castSucc = 0}) →
    Nonempty (OctadicFrozenWindows G u p A F B K M τ H bp Λ e) →
    ∀ (S : OctadicIndexedSweptCoding I (fun m ↦ capPlanarEntranceMeasure (hU m)) B L Ce ae bReset)
      (_T : OctadicIndexedSweptTerminalRecords hU B S)
      (clearance : ∀ m, I m → ℝ) (_hclear : ∀ m i, 0 < clearance m i)
      (_hMark : ∀ m i, MarkedResetFace (F m).domain (S.cube m i) (S.pose m i)
        (S.side m i) (clearance m i))
      (_hSupport : ∀ m, U m \ (F m).domain ⊆ ⋃ i, S.pose m i '' resetDoublePyramid (S.cube m i) bReset)
      (_hParent : ∀ m i, S.pose m i '' resetDoublePyramid (S.cube m i) bReset ⊆ B),
      ∀ᶠ m in atTop, wolff (G.fluid u) p - η < wolff (U m) (pole m) := by
  obtain ⟨Λ,hΛ,e,he,hRaise⟩ := exists_actual_octadic_indexed_swept_raise_with_exception
    (R := R) G hMount u p A hA hOldConn hOldUpper hOldComp hp
    hOldCover hOldMass hd hDim ha ha₁ hC hbReset hK hM hτ hτK hK hM hτ hτK
    hH hr hell hb' hbb hCe hae hbp o hη
  refine ⟨Λ,hΛ,e,he,?_⟩
  intro L hL F U hU hsub hShape hShapeU hConn hLower hThin hAnchor pole hPole hComp
    B hCover hWindows S T clearance hclear hMark hSupport hParent
  exact hRaise hL F U hU hsub hShape hShapeU hConn hLower hThin hAnchor pole hPole hComp
    hCover hWindows S T (fun m ↦ (F m).domain) (fun _ ↦ ∅) (fun _ ↦ ∅)
    (fun _ ↦ isClosed_empty) (fun _ ↦ MeasurableSet.empty) (fun _ ↦ by simp)
    (fun _ ↦ by simp) (Eventually.of_forall fun _ ↦ by simp)
    (gap := 1) zero_lt_one (fun _ _ _ _ hz ↦ False.elim hz)
    clearance hclear hMark hSupport hParent


/-- Fixed-alphabet specialization of the arbitrary-loss physical raise. -/
theorem exists_actual_octadic_swept_wolff_raise_budget
    {k : ℕ} {X I ι J : Type*} [TopologicalSpace X] [MeasurableSpace I] [Countable I]
    [MeasurableSingletonClass I]
    (G : ResetMotion (k+3) X J) (hMount : G.Mounted) (u : X)
    (p : Space k) (A : Set (Space k)) (hA : MeasurableSet A)
    (hOldConn : IsPreconnected (G.fluid u)) (hOldUpper : upperHalfSpace (k+2) ⊆ G.fluid u)
    (hOldComp : IsCompact (closure (G.fluid u \ upperHalfSpace (k+2))))
    (hp : p ∈ upperHalfSpace (k+2))
    (hOldCover : frontier (G.fluid u) ⊆ A ∪ {x | x.ofLp (Fin.last (k+2)) = 0})
    (hOldMass : harmonicMeasure (G.fluid u) p A ≠ 0) {d : ℝ≥0}
    (hd : (k+2:ℕ) < (d : ℝ))
    (hDim : ∀ᵐ x ∂harmonicApertureMeasure (G.fluid u) p A,
      Tendsto (localDimensionQuotient (harmonicApertureMeasure (G.fluid u) p A) x)
        (𝓝[>] 0) (𝓝 (d : ℝ)))
    {a C bReset K M τ H R r ell b b' Ce ae bp : ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1) (hC : 0 ≤ C) (hbReset : 0 ≤ bReset)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hH : 0 < H) (hr : 0 < r) (hell : 0 < ell) (hb' : 0 ≤ b') (hbb : b' < b)
    (hCe : 0 < Ce) (hae : 0 < ae) (hbp : 0 < bp)
    (o : Space (k+1)) {η : ℝ} (hη : 0 < η) :
    ∃ Λ : ℝ, 1 < Λ ∧ ∃ e : ENNReal, 0 < e ∧
    ∀ {L : ℝ}, 1 < L →
    ∀ (F : ℕ → FrozenCapArray (k+2) ι a C) (U : ℕ → Set (Space (k+1)))
    (hU : ∀ m, IsOpen (U m)) (_hsub : ∀ m, (F m).domain ⊆ U m)
    (_hShape : ∀ m, OutwardPhaseModels (k+3) K M τ (capVerticalSwap (k+2) ⁻¹' (F m).domain))
    (_hShapeU : ∀ m, OutwardPhaseModels (k+3) K M τ (capVerticalSwap (k+2) ⁻¹' U m))
    (_hConn : ∀ m, IsPreconnected (U m))
    (_hLower : ∀ m z, z ∈ U m → -H ≤ z.ofLp (Fin.last (k+2)).castSucc)
    (_hThin : ∀ m, doublePyramidRoot (capVerticalSwap (k+2) ⁻¹' (F m).domain) o ell b ⊆
      closedThinPyramid o ell b')
    (_hAnchor : ∀ m, ∃ x ∈ frontier (capVerticalSwap (k+2) ⁻¹' (F m).domain),
      ‖x‖ ≤ R ∧ ball x r ⊆ rootDoublePyramid o ell b)
    (pole : ℕ → Space (k+1))
    (_hPole : ∀ m, capVerticalSwap (k+2) (pole m) ∈ upperHalfSpace (k+3))
    (_hComp : ∀ m, IsCompact (closure (U m \ gluingHalfSpace (Fin.last (k+2)).castSucc))),
    let B := capVerticalSwap (k+2) ⁻¹' rootDoublePyramid o ell b
    (∀ m, frontier (U m) ⊆ B ∪ {x | x.ofLp (Fin.last (k+2)).castSucc = 0}) →
    Nonempty (OctadicFrozenWindows G u p A F B K M τ H bp Λ e) →
    ∀ (S : OctadicSweptCoding I (fun m ↦ capPlanarEntranceMeasure (hU m)) B L Ce ae bReset)
      (_T : OctadicSweptTerminalRecords hU B S)
      (clearance : ℕ → I → ℝ) (_hclear : ∀ m i, 0 < clearance m i)
      (_hMark : ∀ m i, MarkedResetFace (F m).domain (S.cube m i) (S.pose m i)
        (S.side m i) (clearance m i))
      (_hSupport : ∀ m, U m \ (F m).domain ⊆ ⋃ i, S.pose m i '' resetDoublePyramid (S.cube m i) bReset)
      (_hParent : ∀ m i, S.pose m i '' resetDoublePyramid (S.cube m i) bReset ⊆ B),
      ∀ᶠ m in atTop, wolff (G.fluid u) p - η < wolff (U m) (pole m) := by
  obtain ⟨Λ,hΛ,e,he,hRaise⟩ := exists_actual_octadic_indexed_swept_wolff_raise_budget
    (I := fun _ ↦ I) (ι := ι) (R := R) G hMount u p A hA hOldConn hOldUpper hOldComp hp
    hOldCover hOldMass hd hDim ha ha₁ hC hbReset hK hM hτ hτK hH hr hell hb' hbb hCe hae hbp o hη
  refine ⟨Λ,hΛ,e,he,?_⟩
  intro L hL F U hU hsub hShape hShapeU hConn hLower hThin hAnchor pole hPole hComp
    B hCover hWindows S T clearance hclear hMark hSupport hParent
  exact hRaise hL F U hU hsub hShape hShapeU hConn hLower hThin hAnchor pole hPole hComp
    hCover hWindows S.toIndexed T.toIndexed clearance hclear hMark hSupport hParent

/-- The swept candidates eventually retain the actual predecessor's Wolff
excess up to any positive loss. The hypotheses specify the physical cap
and first-level supports, retained windows and their seam, and the
recorded terminal-cut cover. List concentration and the raised score
follow from these inputs and the predecessor's exact aperture law. -/
theorem eventually_actual_octadic_indexed_swept_wolff_raise
    {k : ℕ} {X ι J : Type*} {I : ℕ → Type*} [TopologicalSpace X]
    [∀ m, MeasurableSpace (I m)] [∀ m, Countable (I m)] [∀ m, MeasurableSingletonClass (I m)]
    (G : ResetMotion (k+3) X J) (hMount : G.Mounted) (u : X)
    (p : Space k) (A : Set (Space k)) (hA : MeasurableSet A)
    (hOldConn : IsPreconnected (G.fluid u)) (hOldUpper : upperHalfSpace (k+2) ⊆ G.fluid u)
    (hOldComp : IsCompact (closure (G.fluid u \ upperHalfSpace (k+2))))
    (hp : p ∈ upperHalfSpace (k+2))
    (hOldCover : frontier (G.fluid u) ⊆ A ∪ {x | x.ofLp (Fin.last (k+2)) = 0})
    (hOldMass : harmonicMeasure (G.fluid u) p A ≠ 0) {d : ℝ≥0}
    (hd : (k+2:ℕ) < (d : ℝ))
    (hDim : ∀ᵐ x ∂harmonicApertureMeasure (G.fluid u) p A,
      Tendsto (localDimensionQuotient (harmonicApertureMeasure (G.fluid u) p A) x)
        (𝓝[>] 0) (𝓝 (d : ℝ)))
    {a C bReset K M τ H R r ell b b' L Ce ae bp : ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1) (hC : 0 ≤ C) (hbReset : 0 ≤ bReset)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hH : 0 < H) (hr : 0 < r) (hell : 0 < ell) (hb' : 0 ≤ b') (hbb : b' < b)
    (hL : 1 < L) (hCe : 0 < Ce) (hae : 0 < ae) (hbp : 0 < bp)
    (o : Space (k+1)) (F : ℕ → FrozenCapArray (k+2) ι a C) (U : ℕ → Set (Space (k+1)))
    (hU : ∀ m, IsOpen (U m)) (hsub : ∀ m, (F m).domain ⊆ U m)
    (hShape : ∀ m, OutwardPhaseModels (k+3) K M τ (capVerticalSwap (k+2) ⁻¹' (F m).domain))
    (hShapeU : ∀ m, OutwardPhaseModels (k+3) K M τ (capVerticalSwap (k+2) ⁻¹' U m))
    (hConn : ∀ m, IsPreconnected (U m))
    (hLower : ∀ m z, z ∈ U m → -H ≤ z.ofLp (Fin.last (k+2)).castSucc)
    (hThin : ∀ m, doublePyramidRoot (capVerticalSwap (k+2) ⁻¹' (F m).domain) o ell b ⊆
      closedThinPyramid o ell b')
    (hAnchor : ∀ m, ∃ x ∈ frontier (capVerticalSwap (k+2) ⁻¹' (F m).domain),
      ‖x‖ ≤ R ∧ ball x r ⊆ rootDoublePyramid o ell b)
    (pole : ℕ → Space (k+1))
    (hPole : ∀ m, capVerticalSwap (k+2) (pole m) ∈ upperHalfSpace (k+3))
    (hComp : ∀ m, IsCompact (closure (U m \ gluingHalfSpace (Fin.last (k+2)).castSucc))) :
    let B := capVerticalSwap (k+2) ⁻¹' rootDoublePyramid o ell b
    (∀ m, frontier (U m) ⊆ B ∪ {x | x.ofLp (Fin.last (k+2)).castSucc = 0}) →
    (∀ (Λ : ℝ), 1 < Λ → ∀ δ : ENNReal, 0 < δ →
      Nonempty (OctadicFrozenWindows G u p A F B K M τ H bp Λ δ)) →
    ∀ (S : OctadicIndexedSweptCoding I (fun m ↦ capPlanarEntranceMeasure (hU m)) B L Ce ae bReset)
      (_T : OctadicIndexedSweptTerminalRecords hU B S)
      (clearance : ∀ m, I m → ℝ) (_hclear : ∀ m i, 0 < clearance m i)
      (_hMark : ∀ m i, MarkedResetFace (F m).domain (S.cube m i) (S.pose m i)
        (S.side m i) (clearance m i))
      (_hSupport : ∀ m, U m \ (F m).domain ⊆ ⋃ i, S.pose m i '' resetDoublePyramid (S.cube m i) bReset)
      (_hParent : ∀ m i, S.pose m i '' resetDoublePyramid (S.cube m i) bReset ⊆ B)
      {η : ℝ}, 0 < η →
      ∀ᶠ m in atTop, wolff (G.fluid u) p - η < wolff (U m) (pole m) := by
  intro B hCover hWindows S T clearance hclear hMark hSupport hParent η hη
  obtain ⟨Λ,hΛ,e,he,hRaise⟩ := exists_actual_octadic_indexed_swept_wolff_raise_budget
    (I := I) (ι := ι) (R := R) G hMount u p A hA hOldConn hOldUpper hOldComp hp
    hOldCover hOldMass hd hDim ha ha₁ hC hbReset hK hM hτ hτK hH hr hell hb' hbb hCe hae hbp o hη
  exact hRaise hL F U hU hsub hShape hShapeU hConn hLower hThin hAnchor pole hPole hComp
    hCover (hWindows Λ hΛ e he) S T clearance hclear hMark hSupport hParent
/-- The swept candidates eventually retain the actual predecessor's Wolff
excess up to any positive loss. The hypotheses specify the physical cap
and first-level supports, retained windows and their seam, and the
recorded terminal-cut cover. List concentration and the raised score
follow from these inputs and the predecessor's exact aperture law. -/
theorem eventually_actual_octadic_swept_wolff_raise
    {k : ℕ} {X I ι J : Type*} [TopologicalSpace X] [MeasurableSpace I] [Countable I]
    [MeasurableSingletonClass I]
    (G : ResetMotion (k+3) X J) (hMount : G.Mounted) (u : X)
    (p : Space k) (A : Set (Space k)) (hA : MeasurableSet A)
    (hOldConn : IsPreconnected (G.fluid u)) (hOldUpper : upperHalfSpace (k+2) ⊆ G.fluid u)
    (hOldComp : IsCompact (closure (G.fluid u \ upperHalfSpace (k+2))))
    (hp : p ∈ upperHalfSpace (k+2))
    (hOldCover : frontier (G.fluid u) ⊆ A ∪ {x | x.ofLp (Fin.last (k+2)) = 0})
    (hOldMass : harmonicMeasure (G.fluid u) p A ≠ 0) {d : ℝ≥0}
    (hd : (k+2:ℕ) < (d : ℝ))
    (hDim : ∀ᵐ x ∂harmonicApertureMeasure (G.fluid u) p A,
      Tendsto (localDimensionQuotient (harmonicApertureMeasure (G.fluid u) p A) x)
        (𝓝[>] 0) (𝓝 (d : ℝ)))
    {a C bReset K M τ H R r ell b b' L Ce ae bp : ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1) (hC : 0 ≤ C) (hbReset : 0 ≤ bReset)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hH : 0 < H) (hr : 0 < r) (hell : 0 < ell) (hb' : 0 ≤ b') (hbb : b' < b)
    (hL : 1 < L) (hCe : 0 < Ce) (hae : 0 < ae) (hbp : 0 < bp)
    (o : Space (k+1)) (F : ℕ → FrozenCapArray (k+2) ι a C) (U : ℕ → Set (Space (k+1)))
    (hU : ∀ m, IsOpen (U m)) (hsub : ∀ m, (F m).domain ⊆ U m)
    (hShape : ∀ m, OutwardPhaseModels (k+3) K M τ (capVerticalSwap (k+2) ⁻¹' (F m).domain))
    (hShapeU : ∀ m, OutwardPhaseModels (k+3) K M τ (capVerticalSwap (k+2) ⁻¹' U m))
    (hConn : ∀ m, IsPreconnected (U m))
    (hLower : ∀ m z, z ∈ U m → -H ≤ z.ofLp (Fin.last (k+2)).castSucc)
    (hThin : ∀ m, doublePyramidRoot (capVerticalSwap (k+2) ⁻¹' (F m).domain) o ell b ⊆
      closedThinPyramid o ell b')
    (hAnchor : ∀ m, ∃ x ∈ frontier (capVerticalSwap (k+2) ⁻¹' (F m).domain),
      ‖x‖ ≤ R ∧ ball x r ⊆ rootDoublePyramid o ell b)
    (pole : ℕ → Space (k+1))
    (hPole : ∀ m, capVerticalSwap (k+2) (pole m) ∈ upperHalfSpace (k+3))
    (hComp : ∀ m, IsCompact (closure (U m \ gluingHalfSpace (Fin.last (k+2)).castSucc))) :
    let B := capVerticalSwap (k+2) ⁻¹' rootDoublePyramid o ell b
    (∀ m, frontier (U m) ⊆ B ∪ {x | x.ofLp (Fin.last (k+2)).castSucc = 0}) →
    (∀ (Λ : ℝ), 1 < Λ → ∀ δ : ENNReal, 0 < δ →
      Nonempty (OctadicFrozenWindows G u p A F B K M τ H bp Λ δ)) →
    ∀ (S : OctadicSweptCoding I (fun m ↦ capPlanarEntranceMeasure (hU m)) B L Ce ae bReset)
      (_T : OctadicSweptTerminalRecords hU B S)
      (clearance : ℕ → I → ℝ) (_hclear : ∀ m i, 0 < clearance m i)
      (_hMark : ∀ m i, MarkedResetFace (F m).domain (S.cube m i) (S.pose m i)
        (S.side m i) (clearance m i))
      (_hSupport : ∀ m, U m \ (F m).domain ⊆ ⋃ i, S.pose m i '' resetDoublePyramid (S.cube m i) bReset)
      (_hParent : ∀ m i, S.pose m i '' resetDoublePyramid (S.cube m i) bReset ⊆ B)
      {η : ℝ}, 0 < η →
      ∀ᶠ m in atTop, wolff (G.fluid u) p - η < wolff (U m) (pole m) := by
  intro B hCover hWindows S T clearance hclear hMark hSupport hParent η hη
  obtain ⟨Λ,hΛ,e,he,hRaise⟩ := exists_actual_octadic_swept_wolff_raise_budget
    (I := I) (ι := ι) (R := R) G hMount u p A hA hOldConn hOldUpper hOldComp hp
    hOldCover hOldMass hd hDim ha ha₁ hC hbReset hK hM hτ hτK hH hr hell hb' hbb hCe hae hbp o hη
  exact hRaise hL F U hU hsub hShape hShapeU hConn hLower hThin hAnchor pole hPole hComp
    hCover (hWindows Λ hΛ e he) S T clearance hclear hMark hSupport hParent

end

end ABG5
