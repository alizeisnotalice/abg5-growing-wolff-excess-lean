module

public import ABG5.NormalWitness
public import ABG5.NestedResetApertures
import Mathlib.Tactic

/-! Transfer the G26 witness from frozen facets to a repeated physical reset word. -/

@[expose] public section
namespace ABG5.NormalWitness

open Harmonic Metric Set

noncomputable section

theorem panelLinear_dist_bound {d : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (j : Option (Fin d)) (x y : Ambient (d+1)) :
    |panelLinear a j x - panelLinear a j y| ≤ (1+a)*dist x y := by
  have hc (i : Fin (d+1)) : |x.ofLp i-y.ofLp i| ≤ dist x y := by
    rw [dist_eq_norm]
    exact PiLp.norm_apply_le (x-y) i
  cases j with
  | none =>
    rw [panelLinear_flat, panelLinear_flat]
    exact (hc _).trans (by nlinarith [dist_nonneg (x := x) (y := y)])
  | some i =>
    simp only [panelLinear_tilt]
    rw [show x.ofLp (Fin.last d) - a*x.ofLp i.castSucc -
        (y.ofLp (Fin.last d) - a*y.ofLp i.castSucc) =
        (x.ofLp (Fin.last d)-y.ofLp (Fin.last d)) - a*(x.ofLp i.castSucc-y.ofLp i.castSucc) by ring]
    have h := abs_sub_le (x.ofLp (Fin.last d)-y.ofLp (Fin.last d)) 0
      (a*(x.ofLp i.castSucc-y.ofLp i.castSucc))
    rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg ha] at h
    refine h.trans ?_
    calc
      _ ≤ dist x y + a*dist x y := add_le_add (hc _) (mul_le_mul_of_nonneg_left (hc _) ha)
      _ = _ := by ring

theorem closure_panel_nonnegative {d : ℕ} {F : Set (Ambient (d+1))} {a R : ℝ}
    {c : Ambient (d+1)} {j : Option (Fin d)}
    (hF : ∀ u ∈ ball c R, u ∈ F ↔ 0 < panelLinear a j (u-c))
    {u : Ambient (d+1)} (hu : u ∈ ball c R) (huF : u ∈ closure F) :
    0 ≤ panelLinear a j (u-c) := by
  let I := ball c R
  let val : I → Ambient (d+1) := Subtype.val
  have hu' : (⟨u,hu⟩ : I) ∈ closure (val ⁻¹' F) := by
    rw [← isOpen_ball.isOpenMap_subtype_val.preimage_closure_eq_closure_preimage continuous_subtype_val]
    exact huF
  have hc : IsClosed {x : I | 0 ≤ panelLinear a j ((x : Ambient (d+1))-c)} :=
    isClosed_le continuous_const ((panelLinear a j).continuous.comp (continuous_subtype_val.sub continuous_const))
  have hsub : val ⁻¹' F ⊆ {x : I | 0 ≤ panelLinear a j ((x : Ambient (d+1))-c)} :=
    fun x hx => ((hF (x : Ambient (d+1)) x.property).mp hx).le
  exact closure_minimal hsub hc hu'

private theorem small_window_frontier {d : ℕ} {D : Set (Ambient (d+1))}
    {c u v : Ambient (d+1)} {R : ℝ} (hu : u ∈ ball c R) (hv : v ∈ ball c R)
    (huD : u ∈ D) (hvD : v ∉ D) : ∃ z ∈ frontier D, z ∈ ball c R := by
  let I := ball c R
  let val : I → Ambient (d+1) := Subtype.val
  have : PreconnectedSpace I := Subtype.preconnectedSpace (convex_ball c R).isPreconnected
  have hne : (val ⁻¹' D).Nonempty := ⟨⟨u, hu⟩, huD⟩
  have hnot : val ⁻¹' D ≠ univ := fun he => hvD (by
    change (⟨v,hv⟩ : I) ∈ val ⁻¹' D
    rw [he]
    exact mem_univ _)
  obtain ⟨z, hz⟩ := nonempty_frontier_iff.mpr ⟨hne, hnot⟩
  have he : val ⁻¹' frontier D = frontier (val ⁻¹' D) :=
    isOpen_ball.isOpenMap_subtype_val.preimage_frontier_eq_frontier_preimage continuous_subtype_val D
  exact ⟨z, by rw [← he] at hz; exact hz, z.property⟩

/-- Bilateral physical phase closeness produces actual boundary companions
and both sides of the slab bound. The frozen model can be any open macroblock
with the literal witness facet on each larger ball. -/
theorem windowBands_of_phase_comparison {d : ℕ} {a ρ e : ℝ} {i₀ : Fin d}
    {D F P : Set (Ambient (d+1))} (ha : 0 ≤ a) (hρ : 0 < ρ) (he : 0 ≤ e) (hD : IsOpen D)
    (hsmall : (1+a)*e < windowRadius ρ/8)
    (hwindows : ∀ j, ball (panelCenter a ρ i₀ j) (windowRadius ρ) ⊆ P)
    (hfrozen : ∀ j, ∀ x ∈ ball (panelCenter a ρ i₀ j) (affineRadius ρ),
      x ∈ F ↔ 0 < panelLinear a j (x-panelCenter a ρ i₀ j))
    (hcompare : ∀ j, BilateralPhaseComparison D F
      (ball (panelCenter a ρ i₀ j) (windowRadius ρ)) e) :
    WindowBands a ρ i₀ (frontier D) P ((1+a)*e) := by
  have hR : 0 < windowRadius ρ := by unfold windowRadius; positivity
  have he' : e < windowRadius ρ/8 := by nlinarith
  refine ⟨hwindows, ?_, ?_⟩
  · intro j
    let c := panelCenter a ρ i₀ j
    let t := windowRadius ρ/8
    let u := c + t • verticalUnit d
    let v := c - t • verticalUnit d
    have ht : 0 < t := by dsimp [t]; positivity
    have hthin : (1+a)*e < t := hsmall
    have hdist (k : ℝ) : dist (c + k • verticalUnit d) c = |k| := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_verticalUnit, mul_one, Real.norm_eq_abs]
    have hu : u ∈ ball c (windowRadius ρ/4) := by
      change dist u c < _
      rw [hdist t, abs_of_pos ht]
      dsimp [t]; linarith
    have hv : v ∈ ball c (windowRadius ρ/4) := by
      change dist (c - t • verticalUnit d) c < _
      rw [sub_eq_add_neg, ← neg_smul, hdist (-t), abs_neg, abs_of_pos ht]
      dsimp [t]; linarith
    have huR : u ∈ ball c (windowRadius ρ) := ball_subset_ball (by linarith) hu
    have hvR : v ∈ ball c (windowRadius ρ) := ball_subset_ball (by linarith) hv
    have huL : panelLinear a j (u-c) = t := by
      simp [u, panelLinear_verticalUnit]
    have hvL : panelLinear a j (v-c) = -t := by
      rw [show v-c = -(t • verticalUnit d) by dsimp [v]; abel]
      simp [panelLinear_verticalUnit]
    have hU : u ∈ D := by
      by_contra hU
      obtain ⟨p, hpF, hpDist⟩ := (hcompare j).solid u huR hU
      have hpWin : p ∈ ball c (affineRadius ρ) := by
        have hu' := mem_ball.mp hu
        rw [dist_comm] at hpDist
        apply mem_ball.mpr
        have hh : affineRadius ρ = 2*windowRadius ρ := by unfold affineRadius windowRadius; ring
        linarith [dist_triangle p u c]
      have hpL : panelLinear a j (p-c) ≤ 0 := le_of_not_gt (fun h => hpF ((hfrozen j p hpWin).mpr h))
      have hd := panelLinear_dist_bound ha j (u-c) (p-c)
      rw [dist_sub_right, huL] at hd
      have hh := hd.trans (mul_le_mul_of_nonneg_left hpDist (by linarith))
      have hle := (le_abs_self _).trans hh
      linarith only [hle, hpL, hthin]
    have hV : v ∉ D := by
      intro hV
      obtain ⟨p, hpF, hpDist⟩ := (hcompare j).fluid v hvR (subset_closure hV)
      have hpWin : p ∈ ball c (affineRadius ρ) := by
        have hv' := mem_ball.mp hv
        rw [dist_comm] at hpDist
        apply mem_ball.mpr
        have hh : affineRadius ρ = 2*windowRadius ρ := by unfold affineRadius windowRadius; ring
        linarith [dist_triangle p v c]
      have hpL := closure_panel_nonnegative (hfrozen j) hpWin hpF
      have hd := panelLinear_dist_bound ha j (p-c) (v-c)
      rw [dist_sub_right, dist_comm p v, hvL] at hd
      have hh := hd.trans (mul_le_mul_of_nonneg_left hpDist (by linarith))
      change 0 ≤ panelLinear a j (p-c) at hpL
      have hle := (le_abs_self _).trans hh
      linarith only [hle, hpL, hthin]
    exact small_window_frontier hu hv hU hV
  · intro j x hx
    let c := panelCenter a ρ i₀ j
    have hwin : ∀ p, dist x p ≤ e → p ∈ ball c (affineRadius ρ) := by
      intro p hp
      have hx' := mem_ball.mp hx.2
      rw [dist_comm] at hp
      apply mem_ball.mpr
      have hh : affineRadius ρ = 2*windowRadius ρ := by unfold affineRadius windowRadius; ring
      linarith [dist_triangle p x c]
    have hxF : x ∈ closure D := frontier_subset_closure hx.1
    have hxS : x ∉ D := by
      have h := hx.1
      rw [frontier, hD.interior_eq] at h
      exact h.2
    obtain ⟨p, hp, hpDist⟩ := (hcompare j).fluid x hx.2 hxF
    obtain ⟨q, hq, hqDist⟩ := (hcompare j).solid x hx.2 hxS
    have hpL := closure_panel_nonnegative (hfrozen j) (hwin p hpDist) hp
    have hqL : panelLinear a j (q-c) ≤ 0 :=
      le_of_not_gt (fun h => hq ((hfrozen j q (hwin q hqDist)).mpr h))
    have hdp := panelLinear_dist_bound ha j (p-c) (x-c)
    have hdq := panelLinear_dist_bound ha j (x-c) (q-c)
    rw [dist_sub_right, dist_comm p x] at hdp
    rw [dist_sub_right] at hdq
    have hdp' := hdp.trans (mul_le_mul_of_nonneg_left hpDist (by linarith))
    have hdq' := hdq.trans (mul_le_mul_of_nonneg_left hqDist (by linarith))
    apply abs_le.mpr
    exact ⟨by linarith [le_abs_self (panelLinear a j (p-c) - panelLinear a j (x-c))],
      by linarith [le_abs_self (panelLinear a j (x-c) - panelLinear a j (q-c))]⟩

/-- The actual thin reset chart comparison supplies the companion and slab tests
when all immediate child supports clip the witness windows. -/
theorem windowBands_of_clipped_reset_charts {d : ℕ} {ι : Type*} {a ρ b η : ℝ} {i₀ : Fin d}
    {D F P : Set (Ambient (d+1))} (ha : 0 ≤ a) (hρ : 0 < ρ) (hη : 0 < η) (hηb : 2*η < b)
    (hD : IsOpen D) (hF : F.Nonempty) (support : ι → Set (Ambient (d+1)))
    (hchart : ∀ i, ThinOutwardResetChart F D (support i) b η)
    (hsmall : (1+a)*(4*η*(1+b)/(b-η)*windowRadius ρ) < windowRadius ρ/8)
    (hwindows : ∀ j, ball (panelCenter a ρ i₀ j) (windowRadius ρ) ⊆ P)
    (hfrozen : ∀ j, ∀ x ∈ ball (panelCenter a ρ i₀ j) (affineRadius ρ),
      x ∈ F ↔ 0 < panelLinear a j (x-panelCenter a ρ i₀ j))
    (hout : ∀ j, ∀ x ∈ ball (panelCenter a ρ i₀ j) (windowRadius ρ), x ∈ F → x ∈ D)
    (hcover : ∀ j, ∀ x ∈ ball (panelCenter a ρ i₀ j) (windowRadius ρ),
      x ∈ D → x ∉ F → ∃ i, x ∈ support i)
    (hclip : ∀ j i, ¬ ball (panelCenter a ρ i₀ j) (windowRadius ρ) ⊆ support i) :
    WindowBands a ρ i₀ (frontier D) P ((1+a)*(4*η*(1+b)/(b-η)*windowRadius ρ)) := by
  have hb : 0 < b := by linarith
  have hgap : 0 < b-η := by linarith
  have hR : 0 < windowRadius ρ := by unfold windowRadius; positivity
  apply windowBands_of_phase_comparison ha hρ (by positivity) hD hsmall hwindows hfrozen
  intro j
  exact bilateralPhaseComparison_of_clipped_reset_charts hF support hη hηb hchart hR
    (hout j) (hcover j) (hclip j)

private theorem no_local_translation_of_similarity {d : ℕ} {a ρ δ : ℝ} {i₀ : Fin d}
    (ha : 0 < a) (hρ : 0 < ρ) {c : Ambient (d+1)} {r : ℝ} (hr : 0 < r)
    (L : Ambient (d+1) ≃ₗᵢ[ℝ] Ambient (d+1)) {S P : Set (Ambient (d+1))} (hS : IsClosed S)
    (bands : WindowBands a ρ i₀ ((exitSimilarity c hr L) ⁻¹' S) ((exitSimilarity c hr L) ⁻¹' P) δ)
    (hthin₁ : 2*δ < segmentTime d ρ) (hthin₂ : 4*δ < a * segmentTime d ρ)
    {v : Ambient (d+1)} (h : LocallyTranslates S P v) : v = 0 := by
  let e := exitSimilarity c hr L
  let w := r⁻¹ • L.symm v
  have hw : r • L w = v := by
    simp [w, smul_smul, hr.ne']
  have he (x : Ambient (d+1)) (t : ℝ) : e (x+t • w) = e x + t • v := by
    simp only [e, exitSimilarity_apply, map_add, map_smul, smul_add, add_assoc]
    rw [smul_comm r t, hw]
  have hloc : LocallyTranslates (e ⁻¹' S) (e ⁻¹' P) w := by
    intro x hx
    obtain ⟨ε, hε, hstep⟩ := h (e x) ⟨hx.1, hx.2⟩
    refine ⟨ε, hε, fun t ht => ?_⟩
    change e (x+t • w) ∈ S
    rw [he]
    exact hstep t ht
  have hz : w = 0 := no_local_translation ha hρ (hS.preimage e.continuous) bands hthin₁ hthin₂ hloc
  rw [hz, map_zero, smul_zero] at hw
  exact hw.symm

/-- In a positive-width physical reset word, phase comparisons in the actual
normalized descendant domain exclude nonzero local translation on the parent patch. -/
theorem no_local_translation_in_reset_word {d : ℕ} {X ι : Type*} [TopologicalSpace X]
    (G : ResetMotion (d+1) X ι) (t : X) (w : List ι) (hw : 0 < G.siteWidth t w)
    {a ρ e : ℝ} {i₀ : Fin d} (ha : 0 < a) (hρ : 0 < ρ) (he : 0 ≤ e)
    {F P : Set (Ambient (d+1))}
    (hsmall : (1+a)*e < windowRadius ρ/8)
    (hthin₁ : 2*((1+a)*e) < segmentTime d ρ) (hthin₂ : 4*((1+a)*e) < a * segmentTime d ρ)
    (hwindows : ∀ j, ball (panelCenter a ρ i₀ j) (windowRadius ρ) ⊆ (G.wordSimilarity t w hw) ⁻¹' P)
    (hfrozen : ∀ j, ∀ x ∈ ball (panelCenter a ρ i₀ j) (affineRadius ρ),
      x ∈ F ↔ 0 < panelLinear a j (x-panelCenter a ρ i₀ j))
    (hcompare : ∀ j, BilateralPhaseComparison ((G.wordSimilarity t w hw) ⁻¹' G.fluid t) F
      (ball (panelCenter a ρ i₀ j) (windowRadius ρ)) e)
    {v : Ambient (d+1)} (h : LocallyTranslates (frontier (G.fluid t)) P v) : v = 0 := by
  let E := G.wordSimilarity t w hw
  have hOpen : IsOpen (E ⁻¹' G.fluid t) := (G.open_fluid t).preimage E.continuous
  have hbands := windowBands_of_phase_comparison ha.le hρ he hOpen hsmall hwindows hfrozen hcompare
  rw [← E.preimage_frontier (G.fluid t)] at hbands
  exact no_local_translation_of_similarity ha hρ hw (G.wordTurn w) isClosed_frontier
    hbands hthin₁ hthin₂ h

end

end ABG5.NormalWitness
