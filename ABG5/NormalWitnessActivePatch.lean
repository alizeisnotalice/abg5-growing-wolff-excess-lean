module

public import ABG5.NormalWitnessReset
import ABG5.PhaseFluxDoubling
import Mathlib.Tactic

/-! Open pieces of the active frontier contain full physical reset cylinders. -/

@[expose] public section
namespace ABG5.NormalWitness

noncomputable section

open Harmonic MeasureTheory Metric Set Filter
open scoped ENNReal Topology

private theorem unitRoot_subset_ball {d : ℕ} (hd : 0 < d) (o : Ambient (d+1))
    {b : ℝ} (hb : 0 < b) :
    rootDoublePyramid o 1 b ⊆ ball o ((d+2 : ℝ)*(1+b)) := by
  refine (show rootDoublePyramid o 1 b ⊆ closedThinPyramid o 1 b from ?_).trans ?_
  · intro x hx i
    have hi : pyramidHeight o x < b*pyramidWallGap o 1 i x := hx i
    exact ⟨(pos_of_mul_pos_right ((abs_nonneg _).trans_lt hi) hb.le).le, hi.le⟩
  · simpa only [mul_one] using closedThinPyramid_subset_ball (o := o) hd one_pos hb.le

/-- The actual normalized planar entrance flux gives positive mass to every
open set meeting the active frontier inside the physical root aperture. -/
theorem normalizedRootFlux_open_pos {d : ℕ} (hd : 0 < d) {D : Set (Ambient (d+1))}
    (hD : IsOpen D) {K M ε : ℝ} (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M)
    (hε : 0 ≤ ε) (hεK : ε ≤ 1/(16*K^2)) (shape : OutwardPhaseModels d K M ε D)
    (o : Ambient (d+1)) {b : ℝ} (hb : 0 < b) {U : Set (Ambient (d+1))}
    (hU : IsOpen U) (hMeet : (doublePyramidRoot D o 1 b ∩ U).Nonempty) :
    0 < normalizeOn (planarEntranceMeasure hD) (doublePyramidRoot D o 1 b) U := by
  let A := rootDoublePyramid o 1 b
  let F := doublePyramidRoot D o 1 b
  let m := planarEntranceMeasure hD
  obtain ⟨floor, hFloor⟩ := shape.lower
  have hLow : ∀ x ∈ D, -(-floor) ≤ planarHeight x := by simpa using hFloor
  have : IsFiniteMeasureOnCompacts m := (planarEntranceMeasure_distributionalFlux hD shape.upper hLow).1
  have hFin : m F ≠ ∞ := measure_ne_top_of_subset
    (inter_subset_right.trans (unitRoot_subset_ball hd o hb)) (measure_ball_lt_top (μ := m)).ne
  have hFSupport : m (frontier D)ᶜ = 0 := planarEntranceMeasure_frontier_compl_of_outward hD shape.upper
  obtain ⟨_, _, hFlux⟩ := planarEntranceMeasure_doubling_of_bilateral_phase_models d hK hM hε hεK
  obtain ⟨z, ⟨hzF, hzA⟩, hzU⟩ := hMeet
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    ((isOpen_rootDoublePyramid o 1 b).inter hU) z ⟨hzA,hzU⟩
  have hpos : 0 < m (ball z r) :=
    (hFlux hD shape.connected shape.upper hLow shape.localModels z hzF r hr).1
  have hMass : 0 < m (U ∩ F) := by
    rw [← measure_inter_conull hFSupport] at hpos
    exact hpos.trans_le (measure_mono (fun x hx => ⟨(hball hx.1).2, hx.2, (hball hx.1).1⟩))
  change 0 < normalizeOn m F U
  rw [normalizeOn, smul_apply, smul_eq_mul, Measure.restrict_apply hU.measurableSet]
  exact ENNReal.mul_pos (by simpa using hFin) hMass.ne'

private theorem unitRoot_word_dist_le {d : ℕ} {X ι : Type*} [TopologicalSpace X]
    (G : ResetMotion (d+1) X ι) (t : X) (hd : 0 < d) (o : Ambient (d+1)) {b : ℝ} (hb : 0 < b)
    {w : List ι} {x y : Ambient (d+1)}
    (hx : x ∈ G.wordAperture t (rootDoublePyramid o 1 b) w)
    (hy : y ∈ G.wordAperture t (rootDoublePyramid o 1 b) w) :
    dist x y ≤ G.contraction ^ w.length * (2*((d+2 : ℝ)*(1+b))) := by
  have hw : 0 < G.siteWidth t w := by
    by_contra hn
    simp [ResetMotion.wordAperture, hn] at hx
  rw [ResetMotion.wordAperture, ite_eq_left hw] at hx hy
  obtain ⟨x₀, hx₀, rfl⟩ := hx
  obtain ⟨y₀, hy₀, rfl⟩ := hy
  have hB : 0 ≤ 2*((d+2 : ℝ)*(1+b)) := by positivity
  have hxB := mem_ball.mp (unitRoot_subset_ball hd o hb hx₀)
  have hyB := mem_ball.mp (unitRoot_subset_ball hd o hb hy₀)
  have hdist : dist x₀ y₀ ≤ 2*((d+2 : ℝ)*(1+b)) := by
    linarith [dist_triangle x₀ o y₀, dist_comm o y₀]
  rw [G.wordMap_dist]
  exact (mul_le_mul_of_nonneg_left hdist hw.le).trans
    (mul_le_mul_of_nonneg_right (G.siteWidth_bounds t w).2 hB)

/-- At arbitrarily large prescribed depth, a nonempty relatively open active
patch contains the closure of a full positive-width word aperture. Its full
frontier cell has positive normalized root flux. -/
theorem exists_full_reset_word_in_active_patch {d : ℕ} {X ι : Type*} [TopologicalSpace X]
    (G : ResetMotion (d+1) X ι) (t : X) (hd : 0 < d) {K M ε : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hε : 0 ≤ ε) (hεK : ε ≤ 1/(16*K^2))
    (shape : OutwardPhaseModels d K M ε (G.fluid t))
    (o : Ambient (d+1)) {b : ℝ} (hb : 0 < b)
    (C : NestedAddressCells ι (Ambient (d+1)) (normalizeOn (planarEntranceMeasure (G.open_fluid t))
      (doublePyramidRoot (G.fluid t) o 1 b)))
    (hCell : ∀ n (w : Fin n → ι), C.cell n w = G.wordBoundaryCell t (rootDoublePyramid o 1 b) (List.ofFn w))
    {U : Set (Ambient (d+1))} (hU : IsOpen U)
    (hMeet : (doublePyramidRoot (G.fluid t) o 1 b ∩ U).Nonempty) (N : ℕ) :
    ∃ n ≥ N, ∃ w : Fin n → ι, ∃ hw : 0 < G.siteWidth t (List.ofFn w),
      closure (G.wordSimilarity t (List.ofFn w) hw '' rootDoublePyramid o 1 b) ⊆
        rootDoublePyramid o 1 b ∩ U ∧
      0 < normalizeOn (planarEntranceMeasure (G.open_fluid t))
        (doublePyramidRoot (G.fluid t) o 1 b) (C.cell n w) ∧
      closure (C.cell n w) ⊆ doublePyramidRoot (G.fluid t) o 1 b ∩ U := by
  let A := rootDoublePyramid o 1 b
  let F := doublePyramidRoot (G.fluid t) o 1 b
  let μ := normalizeOn (planarEntranceMeasure (G.open_fluid t)) F
  let R := 2*((d+2 : ℝ)*(1+b))
  obtain ⟨z, ⟨hzF, hzA⟩, hzU⟩ := hMeet
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp ((isOpen_rootDoublePyramid o 1 b).inter hU)
    z ⟨hzA, hzU⟩
  have hSmallMass : 0 < μ (ball z (r/4)) :=
    normalizedRootFlux_open_pos hd (G.open_fluid t) hK hM hε hεK shape o hb isOpen_ball
      ⟨z, ⟨hzF,hzA⟩, mem_ball_self (by positivity)⟩
  have hlim : Tendsto (fun n : ℕ => G.contraction^n * R) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one G.contraction_nonneg G.contraction_lt_one).mul_const R
  obtain ⟨n, hN, hn⟩ := ((eventually_ge_atTop N).and
    (hlim.eventually_lt_const (show 0 < r/4 by positivity))).exists
  obtain ⟨y, hyBall, w, hyCell⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hSmallMass.ne'
    (ae_restrict_of_ae (C.ae_cover n))
  have hyWord : y ∈ G.wordBoundaryCell t A (List.ofFn w) := (hCell n w) ▸ hyCell
  have hw : 0 < G.siteWidth t (List.ofFn w) := by
    by_contra hn'
    simp [ResetMotion.wordBoundaryCell, ResetMotion.wordAperture, hn'] at hyWord
  have hAperture : closure (G.wordAperture t A (List.ofFn w)) ⊆ A ∩ U := by
    refine (closure_minimal (s := G.wordAperture t A (List.ofFn w))
      (t := closedBall z (r/2)) ?_ isClosed_closedBall).trans ?_
    · intro x hx
      have hh := unitRoot_word_dist_le G t hd o hb hx hyWord.2
      rw [List.length_ofFn] at hh
      exact mem_closedBall.mpr (by linarith [dist_triangle x y z, mem_ball.mp hyBall])
    · exact (closedBall_subset_ball (by linarith)).trans hBall
  refine ⟨n, hN, w, hw, ?_, ?_, ?_⟩
  · rw [← G.wordAperture_eq_image t A _ hw]
    exact hAperture
  · let B := G.wordAperture t A (List.ofFn w)
    have hyF : y ∈ F := ⟨hyWord.1, (hBall (ball_subset_ball (by linarith) hyBall)).1⟩
    have hB : 0 < μ B := normalizedRootFlux_open_pos hd (G.open_fluid t) hK hM hε hεK
      shape o hb (G.isOpen_wordAperture t (isOpen_rootDoublePyramid o 1 b) _) ⟨y, hyF, hyWord.2⟩
    have hSupport : μ (frontier (G.fluid t))ᶜ = 0 := by
      have hs : F ⊆ frontier (G.fluid t) := inter_subset_left
      have hs' : (frontier (G.fluid t))ᶜ ∩ F = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr (fun x hx => hx.1 (hs hx.2))
      change normalizeOn (planarEntranceMeasure (G.open_fluid t)) F (frontier (G.fluid t))ᶜ = 0
      rw [normalizeOn, smul_apply, Measure.restrict_apply isClosed_frontier.measurableSet.compl,
        hs', measure_empty, smul_zero]
    change 0 < μ (C.cell n w)
    rw [hCell n w, ResetMotion.wordBoundaryCell, inter_comm, measure_inter_conull hSupport]
    exact hB
  · rw [hCell n w, ResetMotion.wordBoundaryCell]
    intro x hx
    have hxF := closure_minimal inter_subset_left isClosed_frontier hx
    have hxA := hAperture (closure_mono inter_subset_right hx)
    exact ⟨⟨hxF,hxA.1⟩,hxA.2⟩

private theorem phase_comparison_of_agree_on_aperture {d : ℕ}
    {D D' F A : Set (Ambient (d+1))} (hA : IsOpen A) (hEq : D' ∩ A = D ∩ A)
    {c : Ambient (d+1)} {R e : ℝ} (he : 0 ≤ e) (hRoom : ball c (R+e) ⊆ A)
    (h : BilateralPhaseComparison D F (ball c R) e) :
    BilateralPhaseComparison D' F (ball c R) e := by
  have hMem {x : Ambient (d+1)} (hx : x ∈ A) : x ∈ D' ↔ x ∈ D :=
    ⟨fun h => (show x ∈ D ∩ A from hEq ▸ ⟨h,hx⟩).1,
      fun h => (show x ∈ D' ∩ A from hEq.symm ▸ ⟨h,hx⟩).1⟩
  let val : A → Ambient (d+1) := Subtype.val
  have hpre : val ⁻¹' D' = val ⁻¹' D := Set.ext (fun x => hMem x.property)
  have hCl : val ⁻¹' closure D' = val ⁻¹' closure D := by
    rw [hA.isOpenMap_subtype_val.preimage_closure_eq_closure_preimage continuous_subtype_val,
      hA.isOpenMap_subtype_val.preimage_closure_eq_closure_preimage continuous_subtype_val, hpre]
  have hClosure {x : Ambient (d+1)} (hx : x ∈ A) : x ∈ closure D' ↔ x ∈ closure D :=
    Set.ext_iff.mp hCl ⟨x,hx⟩
  have hInside {x y : Ambient (d+1)} (hx : x ∈ ball c R) (hy : dist x y ≤ e) : y ∈ A := by
    apply hRoom
    exact mem_ball.mpr (by linarith [mem_ball.mp hx, dist_triangle y x c, dist_comm x y])
  have hStart : ball c R ⊆ A := (ball_subset_ball (by linarith)).trans hRoom
  constructor
  · intro x hx hxD'
    exact h.fluid x hx ((hClosure (hStart hx)).mp hxD')
  · intro x hx hxF
    obtain ⟨y, hy, hdist⟩ := h.fluid_rev x hx hxF
    exact ⟨y, (hClosure (hInside hx hdist)).mpr hy, hdist⟩
  · intro x hx hxD'
    exact h.solid x hx (fun h => hxD' ((hMem (hStart hx)).mpr h))
  · intro x hx hxF
    obtain ⟨y, hy, hdist⟩ := h.solid_rev x hx hxF
    exact ⟨y, fun h => hy ((hMem (hInside hx hdist)).mp h), hdist⟩

/-- A single sufficiently thin comparison on the root witness windows rules out
local translations on every nonempty relatively open active-frontier patch.
The actual reset-word fluid match transfers the comparison, including its
companions, without any word-dependent error assumption. -/
theorem no_local_translation_on_active_patch {d : ℕ} {X ι : Type*} [TopologicalSpace X]
    (G : ResetMotion (d+1) X ι) (t : X) (hd : 0 < d) {K M ε : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hε : 0 ≤ ε) (hεK : ε ≤ 1/(16*K^2))
    (shape : OutwardPhaseModels d K M ε (G.fluid t))
    (o : Ambient (d+1)) {b : ℝ} (hb : 0 < b)
    (C : NestedAddressCells ι (Ambient (d+1)) (normalizeOn (planarEntranceMeasure (G.open_fluid t))
      (doublePyramidRoot (G.fluid t) o 1 b)))
    (hCell : ∀ n (w : Fin n → ι), C.cell n w = G.wordBoundaryCell t (rootDoublePyramid o 1 b) (List.ofFn w))
    (hCap : G.piece t [] ⊆ rootDoublePyramid o 1 b)
    (hChild : ∀ i, 0 < G.ratio t i → G.wordMap t [i] '' rootDoublePyramid o 1 b ⊆ rootDoublePyramid o 1 b)
    (hSiblings : ∀ i j, i ≠ j → 0 < G.ratio t i → 0 < G.ratio t j →
      Disjoint (G.wordMap t [i] '' rootDoublePyramid o 1 b) (G.wordMap t [j] '' rootDoublePyramid o 1 b))
    (hFlat : ∀ i, 0 < G.ratio t i → ∀ x ∈ rootDoublePyramid o 1 b,
      G.wordMap t [i] x ∈ G.base ∪ G.piece t [] ↔ x ∈ G.base)
    {a ρ e : ℝ} {i₀ : Fin d} (ha : 0 < a) (hρ : 0 < ρ) (he : 0 ≤ e)
    {F U : Set (Ambient (d+1))}
    (hsmall : (1+a)*e < windowRadius ρ/8)
    (hthin₁ : 2*((1+a)*e) < segmentTime d ρ) (hthin₂ : 4*((1+a)*e) < a * segmentTime d ρ)
    (hRoom : ∀ j, ball (panelCenter a ρ i₀ j) (windowRadius ρ+e) ⊆ rootDoublePyramid o 1 b)
    (hfrozen : ∀ j, ∀ x ∈ ball (panelCenter a ρ i₀ j) (affineRadius ρ),
      x ∈ F ↔ 0 < panelLinear a j (x-panelCenter a ρ i₀ j))
    (hcompare : ∀ j, BilateralPhaseComparison (G.fluid t) F (ball (panelCenter a ρ i₀ j) (windowRadius ρ)) e)
    (hU : IsOpen U) (hMeet : (doublePyramidRoot (G.fluid t) o 1 b ∩ U).Nonempty)
    {v : Ambient (d+1)} (h : LocallyTranslates (frontier (G.fluid t)) U v) : v = 0 := by
  obtain ⟨n, _, w, hw, hClosure, _, _⟩ := exists_full_reset_word_in_active_patch G t hd
    hK hM hε hεK shape o hb C hCell hU hMeet 1
  let A := rootDoublePyramid o 1 b
  let E := G.wordSimilarity t (List.ofFn w) hw
  have hEq : E ⁻¹' G.fluid t ∩ A = G.fluid t ∩ A :=
    G.fluid_word_agrees_of_first_generation t A hCap hChild hSiblings hFlat _ hw
  have hA := isOpen_rootDoublePyramid o 1 b
  apply no_local_translation_in_reset_word G t (List.ofFn w) hw ha hρ he hsmall hthin₁ hthin₂
    _ hfrozen _ h
  · intro j x hx
    have hxA : x ∈ A := hRoom j (ball_subset_ball (by linarith) hx)
    exact (hClosure (subset_closure (mem_image_of_mem E hxA))).2
  · intro j
    exact phase_comparison_of_agree_on_aperture hA hEq he (hRoom j) (hcompare j)

end

end ABG5.NormalWitness
