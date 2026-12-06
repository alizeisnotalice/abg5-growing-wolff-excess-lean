module

public import ABG5.OctadicProductCutoff
public import ABG5.PhysicalFrozenGain

/-! Same-dimensional Brownian grid transfer for the first marked macroblock. -/

open Harmonic MeasureTheory Metric Set Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

@[expose] public section

namespace ABG5

noncomputable section

/-- Continue the actual cutoff exit into the full predecessor. Nearby
continuations of a cutoff grid list stay in the adjacent list in the same
ambient space. The exceptional mass is charged only on the retained patch. -/
theorem planar_cutoff_grid_transfer_same_dim {n : ℕ} {D U : Set (Ambient (n+1))}
    (hD : IsOpen D) (hU : IsOpen U) (hsub : D ⊆ U) (hfin : FiniteExits U)
    {B R : Set (Ambient (n+1))} (hB : MeasurableSet B) (hR : MeasurableSet R)
    {s : ℝ} (hs : 0 < s) {ε : ENNReal}
    (hmove : ∀ᵐ x ∂planarEntranceMeasure hD, x ∈ B →
      harmonicMeasure U x {y | s < dist y x} ≤ ε)
    (hclear : ∀ x ∈ B, closedBall x s ⊆ R)
    (S : Finset (Grid (n+1))) :
    planarEntranceMeasure hD (B ∩ cellEvent s S) ≤
      planarEntranceMeasure hU (R ∩ cellEvent s (S.biUnion adjacent)) +
        ε * planarEntranceMeasure hD B := by
  let E := B ∩ cellEvent s S
  let F := R ∩ cellEvent s (S.biUnion adjacent)
  let μ := planarEntranceMeasure hD
  have hE : MeasurableSet E := hB.inter (measurable_cellEvent _ _)
  have hF : MeasurableSet F := hR.inter (measurable_cellEvent _ _)
  have hPoint : ∀ᵐ x ∂μ, E.indicator (1 : Ambient (n+1) → ENNReal) x ≤
      harmonicMeasure U x F + B.indicator (fun _ ↦ ε) x := by
    filter_upwards [hmove] with x hx
    by_cases hxE : x ∈ E
    · have hxB : x ∈ B := hxE.1
      have hCover : F ∪ {y | s < dist y x} = univ := by
        apply eq_univ_of_forall
        intro y
        by_cases hy : dist y x ≤ s
        · have hCoord (i : Fin (n+1)) : |y i - x i| ≤ s :=
            (show |y i - x i| ≤ dist y x by
              simpa only [Real.dist_eq] using PiLp.dist_apply_le y x i).trans hy
          exact Or.inl ⟨hclear x hxB hy,
            Finset.mem_biUnion.mpr ⟨_, hxE.2, cell_adjacent hs hCoord⟩⟩
        · exact Or.inr (lt_of_not_ge hy)
      let _ : IsProbabilityMeasure (harmonicMeasure U x) :=
        firstExitLaw_isProbabilityMeasure hU _ (hfin x)
      rw [indicator_of_mem hxE, Pi.one_apply, indicator_of_mem hxB,
        ← measure_univ (μ := harmonicMeasure U x), ← hCover]
      exact (measure_union_le _ _).trans (add_le_add le_rfl (hx hxB))
    · simp [indicator_of_notMem hxE]
  have h := lintegral_mono_ae hPoint
  rw [lintegral_indicator_one hE, lintegral_add_right _ (measurable_const.indicator hB),
    lintegral_indicator hB, lintegral_const, Measure.restrict_apply_univ,
    ← planarEntranceMeasure_nested_apply hD hU hsub hfin hF] at h
  exact h

/-- At a fixed placement in three dimensions, the actual mounted predecessor's
width cutoffs have vanishing list mass for every exponent below the old
finite-pole root exponent. The retained cutoff region may vary with depth.
All probabilities here are the physical three-dimensional entrance laws. -/
theorem actual_predecessor_octadic_cutoff_small_lists_three
    {X I : Type*} [TopologicalSpace X]
    (G : ResetMotion 3 X I) (hMount : G.Mounted) (u : X)
    (o : Ambient 3) {l : ℝ} (hl : 0 < l) (O : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3)
    {a H L R₀ : ℝ} (ha : 0 < a) (hH : 0 ≤ H) (hL : 0 < L) (hR₀ : 0 < R₀)
    (hOut : ∀ m, upperHalfSpace 2 ⊆ exitSimilarity o hl O '' G.widthCutoff u m)
    (hLow : ∀ x ∈ exitSimilarity o hl O '' G.fluid u, -H ≤ planarHeight x)
    (hCork : ∀ m, TwoSidedPhaseBalls (exitSimilarity o hl O '' G.widthCutoff u m) a)
    {p : Ambient 3} (hp : p ∈ upperHalfSpace 2)
    {P R : Set (Ambient 3)} (hR : MeasurableSet R) (hRb : Bornology.IsBounded R)
    (hCarrier : R ∩ frontier (exitSimilarity o hl O '' G.fluid u) ⊆ P)
    (hP : harmonicMeasure (exitSimilarity o hl O '' G.fluid u) p P ≠ 0)
    {d : ℝ} (hd : ∀ᵐ x ∂harmonicApertureMeasure (exitSimilarity o hl O '' G.fluid u) p P,
      Tendsto (localDimensionQuotient
        (harmonicApertureMeasure (exitSimilarity o hl O '' G.fluid u) p P) x)
        (𝓝[>] 0) (𝓝 d))
    (B : ℕ → Set (Ambient 3)) (hB : ∀ m, MeasurableSet (B m))
    (hBb : ∀ m, B m ⊆ ball 0 R₀)
    (hclear : ∀ᶠ m in atTop, ∀ x ∈ B m, closedBall x (octadicCoarseSide L m) ⊆ R)
    {D : ℝ} (hdpos : 0 < d) (hD : D < d) (N : ℕ) {ε : ENNReal} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ S : Finset (Grid 3), S.card ≤ N * octadicListLength L D m →
      planarEntranceMeasure ((exitSimilarity o hl O).isOpenMap _ (G.isOpen_widthCutoff u m))
        (B m ∩ cellEvent (octadicCoarseSide L m) S) < ε := by
  let f := exitSimilarity o hl O
  let U := f '' G.fluid u
  let V (m : ℕ) := f '' G.widthCutoff u m
  have hU : IsOpen U := f.isOpenMap _ (G.open_fluid u)
  have hV (m : ℕ) : IsOpen (V m) := f.isOpenMap _ (G.isOpen_widthCutoff u m)
  have hSub (m : ℕ) : V m ⊆ U := image_mono (G.widthCutoff_subset_fluid u m)
  have hUpper : upperHalfSpace 2 ⊆ U := (hOut 0).trans (hSub 0)
  have hVLow (m : ℕ) (x : Ambient 3) (hx : x ∈ V m) : -H ≤ planarHeight x :=
    hLow x (hSub m hx)
  have hfin : FiniteExits U := finiteExits_of_lower_coordinate (Fin.last 2) hLow
  let _ := (planarEntranceMeasure_distributionalFlux hU hUpper hLow).1
  let _ : IsFiniteMeasure ((planarEntranceMeasure hU).restrict R) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      hRb.measure_lt_top (μ := planarEntranceMeasure hU)⟩
  have hd' := predecessor_entrance_exact_dimension hU hUpper hLow hp hR hRb hCarrier hP hd
  obtain ⟨q₀, hq₀, hq₁⟩ := exists_between (max_lt hD hdpos)
  let q : ℝ≥0 := ⟨q₀, (le_max_right D 0).trans hq₀.le⟩
  have hq : D < (q : ℝ) := (le_max_left D 0).trans_lt hq₀
  have hs := octadicCoarseSide_pos hL
  have hRad : Tendsto (fun m ↦ (4 : ℝ)*octadicCoarseSide L m) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using (tendsto_octadicCoarseSide_zero hL).const_mul (4:ℝ),
      .of_forall fun m ↦ mul_pos (by norm_num) (hs m)⟩
  have hLim : ∀ᶠ m in atTop, ∀ S : Finset (Grid 3),
      S.card ≤ (N * 3^3) * octadicListLength L D m →
      planarEntranceMeasure hU (R ∩ cellEvent (octadicCoarseSide L m) S) < ε/2 := by
    have h := concentration_of_exact_dimension ((planarEntranceMeasure hU).restrict R)
      hd' (a := q) hq₁ _ hRad
      (fun m x ↦ cell (octadicCoarseSide L m) x.ofLp)
      (fun m ↦ (N*3^3)*octadicListLength L D m)
      (fun m x y hxy ↦ by
        have hc := cube_diameter (hs m) y x hxy.symm
        norm_num at hc
        exact hc)
      (octadic_list_weight_tendsto_zero hL hq (by norm_num : 0 < (4:ℝ)) _)
      (ENNReal.div_pos hε.ne' (by norm_num : (2 : ENNReal) ≠ ∞))
    filter_upwards [h] with m hm S hS
    have h := hm S hS
    change ((planarEntranceMeasure hU).restrict R) (cellEvent (octadicCoarseSide L m) S) < ε/2 at h
    simpa only [Measure.restrict_apply (measurable_cellEvent _ _), inter_comm] using h
  obtain ⟨δ, hδ, hMove⟩ := exists_planar_octadic_cutoff_displacement
    (n := 2) ha (A := 2*G.truncationConstant*l) (by positivity [G.truncationConstant_pos]) hL
  have hDisp := hMove hU hfin V hV hOut hVLow hCork
    (fun m _ hy ↦ G.placed_fluid_shadow_widthCutoff hMount u m o hl O hy)
  obtain ⟨C,hMass⟩ := uniform_planar_ball_mass_upper (n := 1) hH
    (le_refl 0) hR₀
  have hCM (m : ℕ) : planarEntranceMeasure (hV m) (B m) ≤ (C : ENNReal) :=
    (measure_mono (hBb m)).trans (hMass (hV m) (hOut m) (hVLow m) 0 (by simp))
  have hErr : Tendsto (fun m ↦ δ m * planarEntranceMeasure (hV m) (B m)) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.mul_const hδ (Or.inr (ENNReal.coe_ne_top (r := C)))
    simp only [zero_mul] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ ↦ bot_le) (fun m ↦ mul_le_mul' le_rfl (hCM m))
  filter_upwards [hDisp, hclear, hLim,
    hErr.eventually_lt_const (ENNReal.div_pos hε.ne' (by norm_num : (2 : ENNReal) ≠ ∞))]
    with m hm hclear hLim hErr S hS
  have h := planar_cutoff_grid_transfer_same_dim (hV m) hU (hSub m) hfin
    (hB m) hR (hs m) (hm.mono (fun _ hx _ ↦ hx)) hclear S
  have hAdjacent : (S.biUnion adjacent).card ≤ (N*3^3)*octadicListLength L D m := by
    have hp := (Finset.card_biUnion_le_card_mul S adjacent _ (fun z _ ↦ (adjacent_count z).le)).trans
      (Nat.mul_le_mul_right _ hS)
    rwa [mul_assoc, mul_comm (octadicListLength L D m), ← mul_assoc] at hp
  calc
    _ ≤ _ := h
    _ < ε/2 + ε/2 := ENNReal.add_lt_add (hLim _ hAdjacent) hErr
    _ = ε := ENNReal.add_halves ε

end

end ABG5
