module

public import ABG5.HighSeedIndexedPrefixPower
public import ABG5.HighSeedStationaryEntropy

/-! The actual indexed coding of the repeated three-dimensional seed. -/

@[expose] public section

namespace ABG5.HighSeedReference

open ABG4.PhysicalMixedLayout Harmonic MeasureTheory Metric Set Filter
open scoped ENNReal Pointwise

noncomputable section

universe u

abbrev InitialPhysicalSite {K : Type u} (chart : K → TiltedTerminalChart 2) (A : ℝ) (level : ℕ) :=
  TiltedTerminalSite chart (sweepUnitBase 2) (IsometryEquiv.refl _) A level

/-- The actual saturated seed atlas gives a concrete indexed address
with the literal root, calibrated physical side, stationary entropy
and the metric trap for that same root. -/
theorem exists_initialAtlas_indexedCoding
    {t : Ambient 2 → ℝ} (B : GeneratorBounds t) {l c r A b η K M τ C a : ℝ}
    (hl : 0 < l) (hl₁ : l ≤ 1) (hc : 0 < c) (hc₁ : c ≤ 1/4)
    (hr : 0 < r) (hrc : r ≤ c/16) {q : ℕ}
    (hA : 0 < A) (hη : 0 < η) (hηb : 2*η < b) (hb : b ≤ 1/4)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hC : 0 < C) (ha : 0 < a) (hPrefix : InitialPrefixPower.{u} η b K M τ C a)
    (hWitnessAffine : FiniteAffineSet (tunableCollarWitness c r))
    (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool)
    {Labels : ℕ → Type u} [∀ m, Countable (Labels m)] {chart : ∀ m, Labels m → TiltedTerminalChart 2}
    [∀ m, MeasurableSpace (InitialPhysicalSite (chart m) A (q+m))]
    [∀ m, MeasurableSingletonClass (InitialPhysicalSite (chart m) A (q+m))]
    {J : ℕ → Type*} [∀ m, Countable (J m)] (seam : ∀ m, J m → TerminalAffineCut 3)
    (G : ∀ m, ResetMotion 3 Unit (InitialPhysicalSite (chart m) A (q+m)))
    (P : ∀ m, InitialMarkedRepeat (initialArray B hl (tunableCollarWitness c r) σ flip m)
      (G m) b η (((8:ℝ)^q)⁻¹*resetOctadicSide m))
    (H : ∀ m, InitialMarkedHierarchy (G m) b η)
    (hMounted : ∀ m, (G m).Mounted)
    (hGen : ∀ m, initialArray B hl (tunableCollarWitness c r) σ flip m \ upperHalfSpace 2 ⊆
      closedThinPyramid 0 1 η)
    (hShape : ∀ m, OutwardPhaseModels 2 K M τ ((G m).fluid ()))
    (hMarking : ∀ m, frontier (initialArray B hl (tunableCollarWitness c r) σ flip m) ∩
      initialRootAperture ⊆ (⋃ i, (chart m i).physicalPatch) ∪ ⋃ j, (seam m j).points)
    (hMarked : ∀ m i, (chart m i).physicalPatch ⊆
      frontier (initialArray B hl (tunableCollarWitness c r) σ flip m) ∩ closedThinPyramid 0 1 η)
    (hNonflat : ∀ m i z, z ∈ frontier (chart m i).patch →
      (chart m i).pose (resetFrameBasePoint z) ∈ initialRootAperture →
      ¬ HasFlatGerm (initialArray B hl (tunableCollarWitness c r) σ flip m)
        ((chart m i).pose (resetFrameBasePoint z)))
    (hSite : ∀ m (i : InitialPhysicalSite (chart m) A (q+m)),
      (G m).siteWidth () [i] = i.width ∧ (G m).placedWordPose () [i] = i.centeredPose) :
    let I m := InitialPhysicalSite (chart m) A (q+m)
    ∃ S : OctadicIndexedSweptCoding (n := 1) I
      (fun m => planarEntranceMeasure ((G m).open_fluid ())) initialRootAperture ((8:ℝ)^q) C a b,
      (∀ m i, i.1.2.1 = q+m+S.age m i) ∧
      (∀ m i, S.side m i = i.width) ∧
      (∀ m i, S.pose m i '' resetDoublePyramid (S.cube m i) b = i.support b) ∧
      (∀ m (i : I m), i.support b ⊆ initialRootAperture) ∧
      (∀ m k (w : Fin k → I m), (S.root m : Measure (ℕ → I m)) (addressCylinder w) =
        (normalizeOn (planarEntranceMeasure ((G m).open_fluid ())) initialRootAperture)
          ((G m).wordBoundaryCell () (initialReturnAperture b) (List.ofFn w))) ∧
      (∀ m k w, (S.metric m).cell k w = (G m).wordAperture () (initialReturnAperture b) (List.ofFn w)) := by
  classical
  intro I
  let F := initialArray B hl (tunableCollarWitness c r) σ flip
  let L := (8:ℝ)^q
  let μ m := normalizeOn (planarEntranceMeasure ((G m).open_fluid ())) initialRootAperture
  let age (m : ℕ) (i : I m) := i.1.2.1-(q+m)
  let side (m : ℕ) (i : I m) := i.width
  let cube (m : ℕ) (i : I m) := resetOctadicCube i.1.2.1 i.1.2.2
  let pose (m : ℕ) (i : I m) := (chart m i.1.1).pose
  let diameter (m : ℕ) (i : I m) := Real.sqrt 2 * i.width
  have hL : 0 < L := by dsimp [L]; positivity
  have hb₀ : 0 < b := by linarith
  have hηb' : η < b := by linarith
  have hηR : η < 1/4 := hηb'.trans_le hb
  have hOpenF m := isOpen_initialArray B hl (tunableCollarWitness_uniform c r).isOpen σ flip m
  have hDepth (m : ℕ) (i : I m) : i.1.2.1 = q+m+age m i := by
    have hh := i.2.1.1
    dsimp [age]
    omega
  have hWidth (m : ℕ) (i : I m) : i.width = terminalBlockSide L⁻¹ (m+age m i) := by
    rw [show i.width = resetOctadicSide i.1.2.1 from rfl, hDepth]
    rw [show q+m+age m i = m+q+age m i by omega]
    exact (initial_octadic_clock m q (age m i)).symm
  have hCutoff m : resetOctadicSide (q+m) = terminalBlockSide L⁻¹ m := by
    simpa only [add_zero,Nat.add_comm q m] using (initial_octadic_clock m q 0).symm
  have hSiteBound (m : ℕ) (i : I m) : i.width ≤ terminalBlockSide L⁻¹ m :=
    (hCutoff m) ▸ i.side_le_cutoff
  have hPhysicalPlaced (m : ℕ) (i : I m) :
      (G m).placedWordPose () [i] '' resetDoublePyramid ((G m).siteWidth () [i] • sweepUnitBase 2) b =
        i.support b := by
    rw [(hSite m i).1,(hSite m i).2]
    exact resetOctadicCentered_pyramid_image _ _ _ _
  have hSupport (m : ℕ) (i : I m) :
      (G m).placedWord () (H m).ratio_pos [i] '' initialReturnAperture b = i.support b :=
    ((G m).placedWord_unitSupport_eq () (H m).ratio_pos [i] b).trans (hPhysicalPlaced m i)
  have hRooted (m : ℕ) (i : I m) : i.support b ⊆ initialRootAperture := by
    rw [← hSupport m i]
    exact ((H m).first_inside i).trans (initialReturnAperture_subset_root hb₀ hb)
  have hDis (m : ℕ) : Pairwise (fun i j : I m => Disjoint (i.support b) (j.support b)) := by
    intro i j hij
    have hh := (H m).hierarchy.disjoint [i] [j] (by simpa using hij) (by simpa using hij.symm)
    rw [(H m).support_eq] at hh
    change Disjoint ((G m).placedWord () (H m).ratio_pos [i] '' initialReturnAperture b)
      ((G m).placedWord () (H m).ratio_pos [j] '' initialReturnAperture b) at hh
    rwa [hSupport m i,hSupport m j] at hh
  have hCharts (m : ℕ) (i : I m) : ThinOutwardResetChart (F m) ((G m).fluid ()) (i.support b) b η :=
    hPhysicalPlaced m i ▸ (H m).firstChart (P m).frozen_eq i
  have hExistRoot (m : ℕ) :
      ∃ (root : ProbabilityMeasure (ℕ → I m)) (encode : Ambient 3 → ℕ → I m),
        MeasurePreserving encode (μ m) (root : Measure (ℕ → I m)) ∧
        (∀ k (w : Fin k → I m), (root : Measure (ℕ → I m)) (addressCylinder w) =
          (μ m) ((G m).wordBoundaryCell () (initialReturnAperture b) (List.ofFn w))) ∧
        ∀ᵐ x ∂μ m, x ∈ (G m).placedWordPose () [encode x 0] ''
          resetDoublePyramid ((G m).siteWidth () [encode x 0] • sweepUnitBase 2) b :=
    (P m).exists_rootAddress_of_tiltedCharts (seam m) (H m) hA hη hηb hb (hOpenF m) (hGen m)
      (hShape m) hK hM hτ hτK (hMarking m) (hSite m)
  choose root encode hEncode hLaw hFirst using hExistRoot
  have hPower := hPrefix P H hGen hShape root encode hLaw
  have hExistStationary (m : ℕ) :
      ∃ π : ProbabilityMeasure (ℕ → I m), Ergodic (addressShift 1) (π : Measure (ℕ → I m)) ∧
        AddressPowerComparison (π : Measure (ℕ → I m)) (root m : Measure (ℕ → I m)) C a := by
    obtain ⟨ν,hν,hStat,hComp,_,_⟩ :=
      exists_ergodic_addressLaw_of_powerComparison (root m : Measure (ℕ → I m)) hC ha (hPower m)
    exact ⟨⟨ν,hν⟩,hStat,hComp⟩
  choose π hStat hComp using hExistStationary
  obtain ⟨J₀,hJ₀,N,hNear⟩ := exists_initialArray_nativeCutFamily B hl hl₁ hc hc₁ hr hrc hL hA hb₀
    hη.le hηR hWitnessAffine σ flip
  have hNative (m : ℕ) : ∀ᵐ x ∂μ m, 0 < age m (encode m x 0) → ∃ k ≤ m, ∃ u e,
      x ∈ entryTube (N.cut m k u e).points
        (N.cutFactor*terminalBlockSide L⁻¹ (m+age m (encode m x 0))) ∧
      x ∈ ball (N.center m k u) (N.radiusFactor*terminalBlockSide L⁻¹ k) := by
    filter_upwards [hFirst m] with x hx hAge
    let i := encode m x 0
    have hx' : x ∈ i.support b := hPhysicalPlaced m i ▸ hx
    have hDeep : q+m < i.1.2.1 := by
      rw [hDepth]
      exact Nat.lt_add_of_pos_right (show 0 < age m i from hAge)
    simpa only [hWidth m i] using
      hNear (hMarked m) (hNonflat m) i hDeep (hSiteBound m i) (hRooted m i) x (subset_closure hx')
  obtain ⟨A₁,γ,hA₁,hγ,hTail⟩ := N.rootAgeDecay hL
    hK hM hτ hτK hη.le hηR hShape (fun m => (P m).fluid_floor hη.le (hGen m))
    root encode (fun m => (hEncode m).measurable) (fun m => (hEncode m).map_eq.symm) age hNative
  have hEntropy (m : ℕ) : Summable fun i : I m => Real.negMulLog ((π m : Measure (ℕ → I m)).real {x | x 0 = i}) := by
    obtain ⟨D,hCount⟩ := initial_terminal_age_count hb₀ (hRooted m) (hDis m)
    exact stationary_entropy_of_octal_age_count (root m : Measure (ℕ → I m)) (π m : Measure (ℕ → I m))
      (age m) (hStat m).toMeasurePreserving hC ha hA₁ hγ (by norm_num : (0:ℝ) ≤ 8^3)
      (hComp m) (hTail m) hCount
  have hExistMetric (m : ℕ) :
      ∃ metric : AddressMetricCoding (root m : Measure (ℕ → I m)) (μ m),
        (∀ k w, metric.cell k w = (G m).wordAperture () (initialReturnAperture b) (List.ofFn w)) ∧
        Nonempty (AddressBallTrap metric (side m)) := by
    obtain ⟨metric,hCell,hTrap⟩ := (H m).exists_initialMetricTrap (P m) (hMounted m) (hGen m)
      hη.le hηb' hb hK hM hτ hτK (hShape m) (root m) (encode m) (hEncode m) (hLaw m)
    have hRatio : (G m).ratio () = side m := by
      funext i
      have h := (hSite m i).1
      simpa only [ResetMotion.siteWidth_cons,ResetMotion.siteWidth_nil,mul_one] using h
    exact ⟨metric,hCell,hRatio ▸ hTrap⟩
  choose metric hCell hTrap using hExistMetric
  let S : OctadicIndexedSweptCoding (n := 1) I
      (fun m => planarEntranceMeasure ((G m).open_fluid ())) initialRootAperture L C a b := by
    refine {
      root := root
      stationary := π
      code := encode
      measurable_code := fun m => (hEncode m).measurable
      root_eq := fun m => (hEncode m).map_eq.symm
      age := age
      side := side
      side_eq := ?_
      shift_invariant := fun m => (hStat m).toMeasurePreserving
      finite_entropy := hEntropy
      root_power := hPower
      stationary_power := hComp
      metric := metric
      trap := fun m => (hTrap m).some
      cube := cube
      pose := pose
      diameter := diameter
      aperture := fun _ _ z hz => resetOctadicCube_wall_le (by decide) z hz
      diameter_bound := fun _ _ _ hx _ hy => resetOctadicCube_dist_le hx hy
      size_bound := ?_
      coded_support := ?_ }
    · intro m i
      change i.width = _
      rw [hWidth,terminalBlockSide,resetOctadicSide]
      rw [show -(m:ℝ)-(age m i:ℝ) = -((m+age m i:ℕ):ℝ) by push_cast; ring,
        Real.rpow_neg (by norm_num : (0:ℝ) ≤ 8),Real.rpow_natCast,inv_pow]
    · refine ⟨Real.sqrt 2+2*b,fun m i => ?_⟩
      change Real.sqrt 2*i.width + 2*b*i.width ≤ (Real.sqrt 2+2*b)*terminalBlockSide L⁻¹ m
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_left (hSiteBound m i) (by positivity)
    · intro m
      filter_upwards [hFirst m] with x hx
      change x ∈ closure ((encode m x 0).support b)
      exact subset_closure (hPhysicalPlaced m (encode m x 0) ▸ hx)
  exact ⟨S,hDepth,fun _ _ => rfl,fun _ _ => rfl,hRooted,hLaw,hCell⟩

end

end ABG5.HighSeedReference
