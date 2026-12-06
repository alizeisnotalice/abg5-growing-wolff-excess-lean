module

public import ABG5.NormalWitnessActivePatch
public import ABG5.PhysicalTerminalTail
import Mathlib.Tactic

/-! Quantitative root witness comparison from an upper bound on terminal widths. -/

@[expose] public section
namespace ABG5.NormalWitness

open Filter Harmonic Metric Set
open scoped ENNReal Topology

noncomputable section

private theorem truncatedFluid_eq_frozen_root_of_ratio_lt {n : ℕ} {X ι : Type*} [TopologicalSpace X]
    (G : ResetMotion n X ι) (t : X) (k : ℕ) {u : ℝ} (hu : u ≤ 1)
    (hWidth : ∀ i, G.ratio t i < u) :
    G.truncatedFluid t k u = closure (G.base ∪ G.piece t []) := by
  rw [ResetMotion.truncatedFluid, closure_union]
  ext x
  simp only [mem_union, mem_iUnion, mem_ofPred_eq]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨w, ⟨_, hw⟩, hx⟩
    cases w with
    | nil => exact hx
    | cons i w =>
      rw [G.siteWidth_cons] at hw
      exact ((mul_le_of_le_one_right (G.ratio_bounds t i).1 (G.siteWidth_le_one t w)).trans_lt
        (hWidth i)).not_ge hw |>.elim
  · intro hx
    exact ⟨[], ⟨by simp, by simpa using hu⟩, hx⟩

/-- All descendants of the mounted first generation are at distance at most
`2*truncationConstant*u` from the closed frozen root when all child widths
are strictly below the common width floor `u`. -/
theorem repeated_root_near_frozen {n : ℕ} {X ι : Type*} [TopologicalSpace X]
    (G : ResetMotion n X ι) (hMount : G.Mounted) (t : X) {u : ℝ} (hu : 0 < u) (hu₁ : u ≤ 1)
    (hWidth : ∀ i, G.ratio t i < u) {x : Ambient n} (hx : x ∈ closure (G.fluid t)) :
    ∃ y ∈ closure (G.base ∪ G.piece t []), dist x y ≤ 2*G.truncationConstant*u := by
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one G.contraction_nonneg
    G.contraction_lt_one).eventually_lt_const hu).exists
  let F := G.base ∪ G.piece t []
  have hF : F.Nonempty := G.base_nonempty.mono subset_union_left
  have hTrunc : G.truncatedFluid t k u = closure F :=
    truncatedFluid_eq_frozen_root_of_ratio_lt G t k hu₁ hWidth
  have hClose := G.closure_fluid_subset_truncation hMount t k u hu.le hx
  rw [hTrunc, mem_cthickening_iff, infEDist_closure] at hClose
  obtain ⟨y, hy, hDist⟩ := exists_mem_closure_infDist_eq_dist hF x
  refine ⟨y, hy, ?_⟩
  rw [← hDist]
  have hFirst := ENNReal.toReal_mono ENNReal.ofReal_ne_top hClose
  have hBound : 0 ≤ G.truncationConstant * (G.contraction^k + u) :=
    mul_nonneg G.truncationConstant_pos.le (add_nonneg (pow_nonneg G.contraction_nonneg k) hu.le)
  rw [ENNReal.toReal_ofReal hBound] at hFirst
  exact hFirst.trans (by nlinarith [mul_nonneg G.truncationConstant_pos.le (sub_nonneg.mpr hk.le)])

private theorem phase_comparison_from_frozen_displacement {d : ℕ} {D F : Set (Ambient (d+1))}
    {a ρ e s : ℝ} {i₀ : Fin d} (ha : 0 ≤ a) (hρ : 0 < ρ) (hs : 0 ≤ s)
    (hOut : F ⊆ D) (hNear : ∀ x ∈ closure D, ∃ y ∈ closure F, dist x y ≤ s)
    (hError : (1+a)*s < e) (hRoom : e+s ≤ windowRadius ρ)
    (hF : ∀ j, ∀ x ∈ ball (panelCenter a ρ i₀ j) (affineRadius ρ),
      x ∈ F ↔ 0 < panelLinear a j (x-panelCenter a ρ i₀ j))
    (j : Option (Fin d)) :
    BilateralPhaseComparison D F (ball (panelCenter a ρ i₀ j) (windowRadius ρ)) e := by
  have hse : s ≤ e := by nlinarith
  have he : 0 < e := hs.trans_lt (lt_of_le_of_lt (by nlinarith) hError)
  constructor
  · intro x _ hx
    obtain ⟨y, hy, hDist⟩ := hNear x hx
    exact ⟨y, hy, hDist.trans hse⟩
  · intro x _ hx
    exact ⟨x, closure_mono hOut hx, by simp [he.le]⟩
  · intro x _ hx
    exact ⟨x, fun h => hx (hOut h), by simp [he.le]⟩
  · intro x hx hxF
    let c := panelCenter a ρ i₀ j
    let y := x - e • verticalUnit d
    have hxAf : x ∈ ball c (affineRadius ρ) := by
      apply ball_subset_ball _ hx
      unfold windowRadius affineRadius
      linarith
    have hxL : panelLinear a j (x-c) ≤ 0 := le_of_not_gt (fun h => hxF ((hF j x hxAf).mpr h))
    have hyx : dist x y = e := by
      rw [dist_eq_norm, show x-y = e • verticalUnit d by dsimp [y]; abel,
        norm_smul, norm_verticalUnit, mul_one, Real.norm_eq_abs, abs_of_pos he]
    refine ⟨y, ?_, hyx.le⟩
    intro hyD
    obtain ⟨z, hz, hyz⟩ := hNear y (subset_closure hyD)
    have hzAf : z ∈ ball c (affineRadius ρ) := by
      apply mem_ball.mpr
      have hR : affineRadius ρ = 2*windowRadius ρ := by unfold affineRadius windowRadius; ring
      linarith [dist_triangle z y c, dist_triangle y x c, mem_ball.mp hx, dist_comm z y,
        dist_comm y x]
    have hzL := closure_panel_nonnegative (hF j) hzAf hz
    change 0 ≤ panelLinear a j (z-c) at hzL
    have hyL : panelLinear a j (y-c) = panelLinear a j (x-c) - e := by
      simp only [y, map_sub, map_smul, panelLinear_verticalUnit, smul_eq_mul, mul_one]
      ring
    have hd := panelLinear_dist_bound ha j (z-c) (y-c)
    rw [dist_sub_right, dist_comm z y, hyL] at hd
    have hle := (le_abs_self _).trans (hd.trans (mul_le_mul_of_nonneg_left hyz (by positivity)))
    linarith only [hle, hzL, hxL, hError]

/-- A width floor above all first-generation widths gives the actual bilateral
phase comparison on the root witness windows, with the stated error budget. -/
theorem root_phase_comparison_of_small_children {d : ℕ} {X ι : Type*} [TopologicalSpace X]
    (G : ResetMotion (d+1) X ι) (hMount : G.Mounted) (t : X) {u : ℝ} (hu : 0 < u) (hu₁ : u ≤ 1)
    (hWidth : ∀ i, G.ratio t i < u) {a ρ e : ℝ} {i₀ : Fin d} (ha : 0 ≤ a) (hρ : 0 < ρ)
    (hError : (1+a)*(2*G.truncationConstant*u) < e)
    (hRoom : e+2*G.truncationConstant*u ≤ windowRadius ρ)
    (hfrozen : ∀ j, ∀ x ∈ ball (panelCenter a ρ i₀ j) (affineRadius ρ),
      x ∈ G.base ∪ G.piece t [] ↔ 0 < panelLinear a j (x-panelCenter a ρ i₀ j))
    (j : Option (Fin d)) :
    BilateralPhaseComparison (G.fluid t) (G.base ∪ G.piece t [])
      (ball (panelCenter a ρ i₀ j) (windowRadius ρ)) e := by
  have hOut : G.base ∪ G.piece t [] ⊆ G.fluid t := by
    rw [G.fluid_eq_motionDomain]
    rintro x (hx | hx)
    · exact Or.inl hx
    · exact Or.inr (mem_iUnion.mpr ⟨[], hx⟩)
  exact phase_comparison_from_frozen_displacement ha hρ (by positivity [G.truncationConstant_pos])
    hOut (fun _ hx => repeated_root_near_frozen G hMount t hu hu₁ hWidth hx) hError hRoom hfrozen j

/-- The octadic terminal depth required by the unscaled witness inequalities
can be fixed using only the prototype radius, slope and uniform mounting bound. -/
theorem exists_witness_octadic_depth (d : ℕ) {a ρ H l : ℝ}
    (ha : 0 < a) (hρ : 0 < ρ) (_hH : 0 < H) (_hl : 0 < l) :
    ∃ k₀, ∀ k ≥ k₀,
      let s := terminalBlockSide l k
      let E := 8*(1+a)*H*s
      2*s < 1 ∧ E+4*H*s < windowRadius ρ ∧ (1+a)*E < windowRadius ρ/8 ∧
        2*((1+a)*E) < segmentTime d ρ ∧ 4*((1+a)*E) < a*segmentTime d ρ := by
  have hR : 0 < windowRadius ρ := by unfold windowRadius; positivity
  have hT : 0 < segmentTime d ρ := by unfold segmentTime; positivity
  have hlim : Tendsto (terminalBlockSide l) atTop (𝓝 0) := by
    unfold terminalBlockSide resetOctadicSide
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (8:ℝ)⁻¹)
      (by norm_num : (8:ℝ)⁻¹ < 1)).const_mul l
  have hLimit (c R : ℝ) (hR : 0 < R) : ∀ᶠ k in atTop, c*terminalBlockSide l k < R :=
    ((by simpa only [mul_zero] using hlim.const_mul c :
      Tendsto (fun k => c*terminalBlockSide l k) atTop (𝓝 0)).eventually_lt_const hR)
  apply eventually_atTop.mp
  filter_upwards [hLimit 2 1 one_pos, hLimit (8*(1+a)*H+4*H) (windowRadius ρ) hR,
    hLimit ((1+a)*(8*(1+a)*H)) (windowRadius ρ/8) (by positivity),
    hLimit (2*((1+a)*(8*(1+a)*H))) (segmentTime d ρ) hT,
    hLimit (4*((1+a)*(8*(1+a)*H))) (a*segmentTime d ρ) (mul_pos ha hT)] with k h₁ h₂ h₃ h₄ h₅
  dsimp only
  refine ⟨h₁, ?_, ?_, ?_, ?_⟩
  · linarith only [h₂]
  · simpa only [mul_assoc] using h₃
  · simpa only [mul_assoc] using h₄
  · simpa only [mul_assoc] using h₅

/-- With terminal width at most `x * terminalBlockSide l k`, the same
unscaled depth test works at every positive attenuation `x ≤ 1`.
The test radii and the actual comparison error both scale by `x`. -/
theorem root_phase_comparison_at_scaled_terminal_side {d : ℕ} {X ι : Type*} [TopologicalSpace X]
    (G : ResetMotion (d+1) X ι) (hMount : G.Mounted) (t : X)
    {a ρ H l x : ℝ} {i₀ : Fin d} (ha : 0 < a) (hρ : 0 < ρ) (hH : G.truncationConstant ≤ H)
    (hl : 0 < l) (hx : 0 < x) (hx₁ : x ≤ 1) (k : ℕ)
    (hWidth : ∀ i, G.ratio t i ≤ x * terminalBlockSide l k)
    (hfrozen : ∀ j, ∀ y ∈ ball (panelCenter a (x*ρ) i₀ j) (affineRadius (x*ρ)),
      y ∈ G.base ∪ G.piece t [] ↔ 0 < panelLinear a j (y-panelCenter a (x*ρ) i₀ j)) :
    let s := terminalBlockSide l k
    let E := 8*(1+a)*H*s
    2*s < 1 → E+4*H*s < windowRadius ρ → (1+a)*E < windowRadius ρ/8 →
      2*((1+a)*E) < segmentTime d ρ → 4*((1+a)*E) < a*segmentTime d ρ →
      0 < x*E ∧ (1+a)*(x*E) < windowRadius (x*ρ)/8 ∧
      2*((1+a)*(x*E)) < segmentTime d (x*ρ) ∧ 4*((1+a)*(x*E)) < a*segmentTime d (x*ρ) ∧
      ∀ j, BilateralPhaseComparison (G.fluid t) (G.base ∪ G.piece t [])
        (ball (panelCenter a (x*ρ) i₀ j) (windowRadius (x*ρ))) (x*E) := by
  dsimp only
  intro hWidth₁ hRoom hsmall hthin₁ hthin₂
  let s := terminalBlockSide l k
  let E := 8*(1+a)*H*s
  let u := 2*x*s
  have hs : 0 < s := terminalBlockSide_pos hl k
  have hHpos : 0 < H := G.truncationConstant_pos.trans_le hH
  have hu : 0 < u := by dsimp [u]; positivity
  have hScale (R : ℝ) : windowRadius (x*R) = x*windowRadius R := by unfold windowRadius; ring
  have hTime : segmentTime d (x*ρ) = x*segmentTime d ρ := by
    unfold segmentTime
    rw [hScale, mul_div_assoc]
  have hu₁ : u ≤ 1 := by
    have h := mul_le_of_le_one_left (by positivity : 0 ≤ 2*s) hx₁
    change 2*s < 1 at hWidth₁
    dsimp [u]
    linarith only [h, hWidth₁]
  have hBound : 2*G.truncationConstant*u ≤ x*(4*H*s) := by
    have h := mul_le_mul_of_nonneg_right hH (show 0 ≤ 2*u by positivity)
    dsimp [u] at h ⊢
    linarith only [h]
  have hErr : (1+a)*(2*G.truncationConstant*u) < x*E := by
    apply (mul_le_mul_of_nonneg_left hBound (by positivity : 0 ≤ 1+a)).trans_lt
    have h := mul_pos hx (show 0 < 4*(1+a)*H*s by positivity)
    dsimp [E]
    linarith only [h]
  have hAvail : x*E + 2*G.truncationConstant*u ≤ windowRadius (x*ρ) := by
    change E+4*H*s < windowRadius ρ at hRoom
    rw [hScale]
    linarith only [hBound, mul_lt_mul_of_pos_left hRoom hx]
  have hWidth' (i : ι) : G.ratio t i < u := by
    have h : 0 < x*s := mul_pos hx hs
    linarith only [hWidth i, h]
  refine ⟨by positivity, ?_, ?_, ?_, fun j =>
    root_phase_comparison_of_small_children G hMount t hu hu₁ hWidth' ha.le (mul_pos hx hρ)
      hErr hAvail hfrozen j⟩
  · rw [hScale]
    linarith only [mul_lt_mul_of_pos_left hsmall hx]
  · rw [hTime]
    linarith only [mul_lt_mul_of_pos_left hthin₁ hx]
  · rw [hTime]
    linarith only [mul_lt_mul_of_pos_left hthin₂ hx]

end

end ABG5.NormalWitness
