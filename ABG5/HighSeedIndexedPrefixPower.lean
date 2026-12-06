module

public import ABG5.HighSeedActualRootData

/-! Uniform physical return comparison for a varying initial seed alphabet. -/

@[expose] public section

namespace ABG5.HighSeedReference

open Harmonic MeasureTheory Metric Set Filter
open scoped ENNReal Function

noncomputable section

universe u

/-- Prefix comparison for the actual return law, across arbitrary
countable choices of the physical alphabet at each cutoff. -/
def InitialPrefixPower (η b K M τ C θ : ℝ) : Prop :=
  ∀ {I : ℕ → Type u} [∀ m, MeasurableSpace (I m)] [∀ m, Countable (I m)]
    [∀ m, MeasurableSingletonClass (I m)]
    {F : ℕ → Set (Ambient 3)} {G : ∀ m, ResetMotion 3 Unit (I m)} {r : ℕ → ℝ}
    (_P : ∀ m, InitialMarkedRepeat (F m) (G m) b η (r m))
    (_H : ∀ m, InitialMarkedHierarchy (G m) b η)
    (_hGen : ∀ m, F m \ upperHalfSpace 2 ⊆ closedThinPyramid 0 1 η)
    (_hShape : ∀ m, OutwardPhaseModels 2 K M τ ((G m).fluid ()))
    (root : ∀ m, ProbabilityMeasure (ℕ → I m))
    (_encode : ∀ m, Ambient 3 → ℕ → I m)
    (_hLaw : ∀ m j (w : Fin j → I m), (root m : Measure (ℕ → I m)) (addressCylinder w) =
      (normalizeOn (planarEntranceMeasure ((G m).open_fluid ())) initialRootAperture)
        ((G m).wordBoundaryCell () (initialReturnAperture b) (List.ofFn w))),
    ∀ m, AddressPowerComparison (root m : Measure (ℕ → I m)) (root m : Measure (ℕ → I m)) C θ

set_option maxHeartbeats 2000000 in
/-- The common power constants are chosen before the frozen array, its
cutoff-dependent alphabets, and its actual probabilities. -/
theorem exists_uniform_initialIndexedRoot_prefixPower
    {η b K M τ : ℝ} (hη : 0 ≤ η) (hηb : η < b) (hbR : b ≤ 1/4)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2)) :
    ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ < 1 ∧ InitialPrefixPower.{u} η b K M τ C θ := by
  let R := initialReturnAperture b
  have hb := hη.trans_lt hηb
  have hR : R = rootDoublePyramid (0 : Ambient 3) 1 b :=
    centered_resetDoublePyramid_eq_rootDoublePyramid (n := 1) hb
  have hOpen := isOpen_resetDoublePyramid (sweepUnitBase 2) b
  have hDiam (x : Ambient 3) (hx : x ∈ R) (y : Ambient 3) (hy : y ∈ R) : dist x y ≤ 10 := by
    have hx' : dist x 0 < 5 := initialRootAperture_bounded (initialReturnAperture_subset_root hb hbR hx)
    have hy' : dist y 0 < 5 := initialRootAperture_bounded (initialReturnAperture_subset_root hb hbR hy)
    have h := dist_triangle x 0 y
    rw [dist_comm 0 y] at h
    linarith
  obtain ⟨C,θ,hC,hθ,hθ₁,hCompare⟩ :=
    uniform_phase_aperture_power_comparison_similarity 2 (by decide : 0 < 2)
      hK hM hτ hτK hη hηb (show 0 < (1/2:ℝ) by norm_num)
  obtain ⟨q,c,hq,hc,hMass⟩ := uniform_initialRoot_aperture_and_ball_mass hK hM hτ hτK
    hη (hηb.trans_le hbR) (0 : Ambient 3) (show (0:ℝ)<1 by norm_num)
  refine ⟨max 1 C, θ, lt_of_lt_of_le zero_lt_one (le_max_left ..), hθ, hθ₁,?_⟩
  intro I _ _ _ F G r P H hGen hShape root encode hLaw m
  let g := G m
  let p := P m
  let h := H m
  let flux := planarEntranceMeasure (g.open_fluid ())
  let μ := normalizeOn flux initialRootAperture
  let B := doublePyramidRoot (g.fluid ()) 0 1 b
  have hMass' := hMass (g.open_fluid ()) (hShape m) (p.fluid_floor hη (hGen m))
  have hFin : flux initialRootAperture ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top hMass'.2.1
  have hPos : 0 < flux initialRootAperture := (ENNReal.coe_pos.mpr hq).trans_le hMass'.1
  have hProb : IsProbabilityMeasure μ := normalizeOn_isProbabilityMeasure _ _ hPos hFin.lt_top
  have hNorm : μ = normalizeOn flux B :=
    (p.rootMeasure_eq_centered hη hηb hbR (hGen m) (hShape m)).trans
      (g.centeredRootMeasure_eq_return () hη hηb p.base_eq (p.fluid_thin (hGen m)) (hShape m))
  have hLayout := h.centeredFirstGeneration p (hGen m)
  have hChild := hLayout.wordMap_subset g
  have hSib := hLayout.wordMap_disjoint g
  have hCover := h.ae_covered_of_cylinderLaw p (hGen m) hb hbR μ (root m) (hLaw m)
  let cells := g.nestedWordBoundaryCells () hOpen (show (0:ℝ) ≤ 10 by norm_num) hDiam hChild hSib hCover
  let z₀ := encode m 0 0
  have : IsProbabilityMeasure (cells.addressLaw z₀) := cells.addressLaw_isProbabilityMeasure z₀
  have hRootEq : (root m : Measure (ℕ → I m)) = cells.addressLaw z₀ := by
    apply ResetMotion.addressLaw_eq_of_cylinder_eq
    intro j w
    rw [hLaw,cells.addressLaw_cylinder_eq_cell]
    rfl
  have hPower : AddressPowerComparison (cells.addressLaw z₀) (cells.addressLaw z₀) C θ := by
    apply cells.addressPowerComparison_of_aperture_charts (Y := Ambient 3) z₀ _
    intro j w hw
    let v := List.ofFn w
    have hv : 0 < g.siteWidth () v := g.positive_word_width () h.ratio_pos v
    let e := g.wordSimilarity () v hv
    let Fw := chartDoublePyramidRoot (g.fluid ()) e 0 b
    have hCell : cells.cell j w = Fw := by
      change g.wordBoundaryCell () R v = _
      rw [ResetMotion.wordBoundaryCell,g.wordAperture_eq_image () R v hv,hR]
      rfl
    have hSub : Fw ⊆ B := by
      rw [← hCell]
      change frontier (g.fluid ()) ∩ g.wordAperture () R v ⊆
        frontier (g.fluid ()) ∩ rootDoublePyramid 0 1 b
      rw [← hR]
      exact inter_subset_inter_right _ (g.wordAperture_subset () R hChild v)
    have hBSub : B ⊆ initialRootAperture := by
      change frontier (g.fluid ()) ∩ rootDoublePyramid 0 1 b ⊆ _
      rw [← hR]
      exact inter_subset_right.trans (initialReturnAperture_subset_root hb hbR)
    have hMeas : MeasurableSet Fw := isClosed_frontier.measurableSet.inter
      (e.isOpenMap _ (isOpen_rootDoublePyramid 0 1 b)).measurableSet
    have hCond : normalizeOn μ (cells.cell j w) = normalizeOn flux Fw := by
      rw [hCell,hNorm]
      exact normalizeOn_cell_eq_aperture_of_ae (measurableSet_doublePyramidRoot _ _ _ _)
        hMeas (measure_ne_top_of_subset hBSub hFin) hSub (Eventually.of_forall fun _ => Iff.rfl)
    have hAgree := g.fluid_word_agrees_of_first_generation () R h.root_piece hChild hSib
      (hLayout.wordMap_flat g) v hv
    have hThin := g.centeredThinCenter_for_return () hη hηb p.base_eq (p.fluid_thin (hGen m)) (hShape m)
    obtain ⟨hFor,hBack⟩ := hCompare (g.open_fluid ()) (g.open_fluid ()) (hShape m) (hShape m)
      0 (g.wordMap () v 0) hv (g.wordTurn v) (hR ▸ hAgree) hThin.1 hThin.2
    refine ⟨(normalizeOn flux Fw).map e.symm,normalizeOn flux B,cells.encode z₀,
      cells.measurable_encode z₀,hFor,hBack,?_,?_⟩
    · have hLabel := cells.ae_addressShift_encode_eq_encode_chartSymm z₀ w e.toMeasurableEquiv
        (fun k z => by
          change g.wordBoundaryCell () R (List.ofFn (Fin.addCases w z))
            =ᵐ[_] e '' g.wordBoundaryCell () R (List.ofFn z)
          have he : List.ofFn (Fin.addCases w z) = v ++ List.ofFn z := List.ofFn_fin_append w z
          rw [he,g.wordBoundaryCell_append_of_agreement () hOpen hChild
            v (List.ofFn z) hv hAgree])
      rw [hCond] at hLabel
      rw [hCond,Measure.map_map (cells.measurable_encode z₀) e.symm.measurable]
      exact Measure.map_congr hLabel
    · exact congrArg (fun ν => ν.map (cells.encode z₀)) hNorm
  intro j w hw E hE
  rw [hRootEq] at hw ⊢
  obtain ⟨h₁,h₂⟩ := hPower j w hw E hE
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg measureReal_nonneg _)),
    h₂.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg measureReal_nonneg _))⟩

end

end ABG5.HighSeedReference
