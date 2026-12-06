module

public import ABG5.HighSeedArrayTerminalRecords

/-! Integrate the native seed cuts with the actual indexed address law. -/

@[expose] public section

namespace ABG5.HighSeedReference

open ABG4.PhysicalMixedLayout Harmonic MeasureTheory Metric Set Filter
open scoped ENNReal

noncomputable section

universe u v

/-- Separated native cut recordings give the indexed measured terminal
cover. The law already determines the normalizing mass and its null
sets, so there is no need to change the address code. -/
theorem InitialNativeCutFamily.indexed_records {I : ℕ → Type u}
    [∀ m, MeasurableSpace (I m)] [∀ m, Countable (I m)] [∀ m, MeasurableSingletonClass (I m)]
    {U : ℕ → Set (Ambient 3)} {hU : ∀ m, IsOpen (U m)} {L C a b : ℝ} {J : Type v} [Fintype J]
    (hL : 0 < L) (N : InitialNativeCutFamily L J)
    (S : OctadicIndexedSweptCoding (n := 1) I (fun m => planarEntranceMeasure (hU m))
      initialRootAperture L C a b)
    (nearCut : ∀ m i x, 0 < S.age m i →
      x ∈ closure (S.pose m i '' resetDoublePyramid (S.cube m i) b) →
      ∃ k ≤ m, ∃ u e,
        x ∈ entryTube (N.cut m k u e).points
          (N.cutFactor * terminalBlockSide L⁻¹ (m + S.age m i)) ∧
        x ∈ ball (N.center m k u) (N.radiusFactor * terminalBlockSide L⁻¹ k)) :
    Nonempty (InitialIndexedRepeatTerminalRecords.{u,v} hU S) := by
  classical
  let _ := N.finiteCarrier
  let X (m k : ℕ) := N.Carrier m k × J
  obtain ⟨Q,hQ⟩ := exists_recording_ball_overlap_bound 3 N.centerDist_pos
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) N.radiusFactor_pos.le)
  refine ⟨{
    rootCenter := N.rootCenter
    rootRadius := N.rootRadius
    rootRadius_pos := N.rootRadius_pos
    radiusFactor := N.radiusFactor
    radiusFactor_pos := N.radiusFactor_pos
    cutFactor := N.cutFactor
    cutFactor_pos := N.cutFactor_pos
    overlap := Q * Fintype.card J
    Index := X
    finiteIndex := fun _ _ => inferInstance
    center := fun m k p => N.center m k p.1
    direction := fun m k p => (N.cut m k p.1 p.2).direction
    anchor := fun m k p => (N.cut m k p.1 p.2).anchor
    codim := fun m k p => (N.cut m k p.1 p.2).codim
    enclosed := fun m k p => N.enclosed m k p.1
    overlap_bound := ?_
    cover := ?_
  }⟩
  · intro m k x
    apply recording_overlap_with_edge_types (N.center m k) _ Q _ x
    intro z
    simpa only [mul_assoc] using hQ (N.center m k)
      (terminalBlockSide_pos (inv_pos.mpr hL) k) (N.separated m k) z
  · intro m j
    let μ := planarEntranceMeasure (hU m)
    have hFin : μ initialRootAperture ≠ ∞ := by
      intro hTop
      have hZero : (S.root m : Measure (ℕ → I m)) = 0 := by
        rw [S.root_eq,normalizeOn,show planarEntranceMeasure (hU m) initialRootAperture = ∞ from hTop,
          ENNReal.inv_top,zero_smul,Measure.map_zero]
      have hh := congrArg (fun ν : Measure (ℕ → I m) => ν univ) hZero
      simp at hh
    have hSupp := S.coded_support m
    change ∀ᵐ x ∂((μ initialRootAperture)⁻¹ • μ.restrict initialRootAperture),
      x ∈ closure (S.pose m (S.code m x 0) '' resetDoublePyramid (S.cube m (S.code m x 0)) b) at hSupp
    have hSupp' := (Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.mpr hFin)).mp hSupp
    have hB : MeasurableSet initialRootAperture := (isOpen_rootDoublePyramid _ _ _).measurableSet
    filter_upwards [(ae_restrict_iff' hB).mp hSupp'] with x hx hxE
    have hxS := hx hxE.1
    have hShort := hxE.2
    have hPos : 0 < S.age m (S.code m x 0) := by
      by_contra! h
      have hAge : S.age m (S.code m x 0) = 0 := Nat.eq_zero_of_le_zero h
      change terminalBlockSide L⁻¹ (m+S.age m (S.code m x 0)) < terminalBlockSide L⁻¹ (m+j) at hShort
      rw [hAge,Nat.add_zero] at hShort
      have hScale : terminalBlockSide L⁻¹ (m+j) ≤ terminalBlockSide L⁻¹ m := by
        unfold terminalBlockSide
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hL.le)
        change (8:ℝ)⁻¹^(m+j) ≤ (8:ℝ)⁻¹^m
        rw [pow_add]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
      exact hShort.not_ge hScale
    obtain ⟨k,hk,u,e,hTube,hBall⟩ := nearCut m (S.code m x 0) x hPos hxS
    refine mem_iUnion₂.mpr ⟨k,Finset.mem_range.mpr (Nat.lt_succ_of_le hk),
      mem_iUnion_of_mem (u,e) ⟨?_,hBall⟩⟩
    exact hTube.trans (mul_lt_mul_of_pos_left hShort N.cutFactor_pos)

/-- Supply the literal saturated atlas and its physical address to obtain
the measured three-dimensional terminal records used by the score
theorem. The depth and width identities are those of the same labels. -/
theorem exists_initialArray_indexedTerminalRecords
    {t : Ambient 2 → ℝ} (B : GeneratorBounds t) {l c r L A b η C a : ℝ}
    (hl : 0 < l) (hl₁ : l ≤ 1) (hc : 0 < c) (hc₁ : c ≤ 1/4)
    (hr : 0 < r) (hrc : r ≤ c/16) (hL : 0 < L) (hA : 0 < A) (hb : 0 < b)
    (hη : 0 ≤ η) (hηR : η < 1/4)
    (hWitnessAffine : FiniteAffineSet (tunableCollarWitness c r))
    (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool)
    {I : ℕ → Type u} [∀ m, MeasurableSpace (I m)] [∀ m, Countable (I m)]
    [∀ m, MeasurableSingletonClass (I m)]
    {U : ℕ → Set (Ambient 3)} {hU : ∀ m, IsOpen (U m)}
    (S : OctadicIndexedSweptCoding (n := 1) I (fun m => planarEntranceMeasure (hU m))
      initialRootAperture L C a b)
    {K : ℕ → Type*} {chart : ∀ m, K m → TiltedTerminalChart 2} {minLevel : ℕ → ℕ}
    (site : ∀ m, I m →
      TiltedTerminalSite (chart m) (sweepUnitBase 2) (IsometryEquiv.refl _) A (minLevel m))
    (hMarked : ∀ m i, (chart m i).physicalPatch ⊆
      frontier (initialArray B hl (tunableCollarWitness c r) σ flip m) ∩ closedThinPyramid 0 1 η)
    (hNonflat : ∀ m i z, z ∈ frontier (chart m i).patch →
      (chart m i).pose (resetFrameBasePoint z) ∈ initialRootAperture →
      ¬ HasFlatGerm (initialArray B hl (tunableCollarWitness c r) σ flip m)
        ((chart m i).pose (resetFrameBasePoint z)))
    (hDepth : ∀ m i, (site m i).1.2.1 = minLevel m + S.age m i)
    (hWidth : ∀ m i, (site m i).width = S.side m i)
    (hPlaced : ∀ m i, S.pose m i '' resetDoublePyramid (S.cube m i) b = (site m i).support b)
    (hRooted : ∀ m i, (site m i).support b ⊆ initialRootAperture) :
    Nonempty (InitialIndexedRepeatTerminalRecords.{u,0} hU S) := by
  obtain ⟨J,hJ,N,hNear⟩ :=
    exists_initialArray_nativeCutFamily B hl hl₁ hc hc₁ hr hrc hL hA hb hη hηR hWitnessAffine σ flip
  apply N.indexed_records hL S
  intro m i x hPos hx
  have hDepth' : minLevel m < (site m i).1.2.1 := by rw [hDepth]; omega
  have hClock : (site m i).width = terminalBlockSide L⁻¹ (m + S.age m i) := by
    rw [hWidth,S.side_eq,terminalBlockSide,resetOctadicSide]
    have hExponent : -(m:ℝ)-(S.age m i:ℝ) = -((m+S.age m i:ℕ):ℝ) := by
      push_cast
      ring
    rw [hExponent,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 8),Real.rpow_natCast,inv_pow]
  have hScale : (site m i).width ≤ terminalBlockSide L⁻¹ m := by
    rw [hClock]
    unfold terminalBlockSide
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hL.le)
    change (8:ℝ)⁻¹^(m+S.age m i) ≤ (8:ℝ)⁻¹^m
    rw [pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have hx' : x ∈ closure ((site m i).support b) := hPlaced m i ▸ hx
  simpa only [hClock] using
    hNear (hMarked m) (hNonflat m) (site m i) hDepth' hScale (hRooted m i) x hx'

end

end ABG5.HighSeedReference
