module

public import ABG5.RootWallCover
public import ABG5.LocalReturnGeometry
public import ABG5.NestedAddressCoding
import ABG5.PhaseFluxDoubling
import Harmonic.PlanarBalance

/-! Uniform power comparison of the actual planar fluxes in a common aperture. -/

@[expose] public section

namespace ABG5

noncomputable section

open Harmonic MeasureTheory Set Metric TopologicalSpace
open scoped ENNReal InnerProductSpace

private theorem uniform_affine_edge_tube_decay
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SeparableSpace E]
    {a B : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1/4) (hB : 0 < B) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ (μ : Measure E) (D : Set E),
      (∀ x r, μ (ball x r) ≠ ∞) → μ (frontier D)ᶜ = 0 →
      (∀ z ∈ frontier D, ∀ r > 0, ∃ x y : E,
        ball x (a*r) ⊆ D ∩ ball z (r/4) ∧ ball y (a*r) ⊆ Dᶜ ∩ ball z (r/4)) →
      (∀ p ∈ frontier D, ∀ r > 0, μ (ball p (2*r)) ≤ ENNReal.ofReal B * μ (ball p r)) →
      ∀ (V : Submodule ℝ E), 2 ≤ Module.finrank ℝ Vᗮ →
      ∀ origin x : E, ∀ R > 0, ∀ u : ℝ, 0 < u → u < 1 →
        μ.real (entryTube {q | q-origin ∈ V} (u*R) ∩ ball x R) ≤
          C * u^γ * μ.real (ball x (2*R)) := by
  let η := a/8
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (4/η) (show (1 : ℝ) < 2 by norm_num)
  let A := B^N
  let κ := A/(1+A)
  have hA : 0 < A := pow_pos hB _
  have hden : 0 < 1+A := by positivity
  have hκ : 0 < κ := div_pos hA hden
  have hκ₁ : κ < 1 := (div_lt_iff₀ hden).mpr (by linarith)
  let γ := Real.log κ / Real.log ((a/4)/2)
  have hb : 0 < (a/4)/2 := by positivity
  have hb₁ : (a/4)/2 < 1 := by linarith
  have hγ : 0 < γ := div_pos_of_neg_of_neg (Real.log_neg hκ hκ₁) (Real.log_neg hb hb₁)
  refine ⟨κ⁻¹, γ, inv_pos.mpr hκ, hγ, ?_⟩
  intro μ D hfin hsupp hcorkscrew hdoub V hV origin x
  have hscale (p : E) (hp : p ∈ frontier D) (r : ℝ) (hr : 0 < r) :
      μ (ball p (4*r)) ≤ ENNReal.ofReal A * μ (ball p (η*r)) := by
    have hiter (j : ℕ) (t : ℝ) (ht : 0 < t) :
        μ (ball p ((2:ℝ)^j*t)) ≤ (ENNReal.ofReal B)^j * μ (ball p t) := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
        exact (hdoub p hp _ (mul_pos (by positivity) ht)).trans (by gcongr)
    have hratio : 4*r ≤ (2:ℝ)^N*(η*r) := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right ((div_le_iff₀ hη).mp hN.le) hr.le
    rw [show A = B^N from rfl, ENNReal.ofReal_pow hB.le]
    exact (measure_mono (ball_subset_ball hratio)).trans (hiter N _ (mul_pos hη hr))
  apply entryTube_power_of_step x (hfin x) (show 0 < a/4 by positivity)
    (show a/4 ≤ 1 by linarith) hκ hκ₁
  intro r hr R
  refine entryTube_step hsupp (show a/4 ≤ 1 by linarith) hη hA.le hr x (hfin _ _) ?_
    (fun p hp => hscale p hp r hr)
  intro z hz
  obtain ⟨p, q, hp, hq⟩ := hcorkscrew z hz r hr
  simpa only [η, mul_div_assoc, div_mul_eq_mul_div] using
    affine_submodule_edge_hole V hV origin (mul_pos ha hr)
      (by linarith [mul_le_mul_of_nonneg_right ha₁ hr.le]) hp hq

theorem uniform_normalized_doublePyramid_wall_strip_decay (n : ℕ) (hn : 0 < n)
    {a B : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1/4) (hB : 0 < B) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ (μ : Measure (Ambient (n+1))) (D : Set (Ambient (n+1))),
      (∀ x r, μ (ball x r) ≠ ∞) → μ (frontier D)ᶜ = 0 →
      (∀ z ∈ frontier D, ∀ r > 0, ∃ x y : Ambient (n+1),
        ball x (a*r) ⊆ D ∩ ball z (r/4) ∧ ball y (a*r) ⊆ Dᶜ ∩ ball z (r/4)) →
      (∀ p ∈ frontier D, ∀ r > 0, μ (ball p (2*r)) ≤ ENNReal.ofReal B * μ (ball p r)) →
      ∀ (o : Ambient (n+1)) {ell b b' : ℝ},
        0 < ell → 0 ≤ b' → doublePyramidRoot D o ell b ⊆ closedThinPyramid o ell b' →
        0 < μ (doublePyramidRoot D o ell b) → ∀ {δ : ℝ}, 0 < δ →
        (1+b') * δ < (n+2 : ℝ)*((1+b')*ell) →
        let R := (n+2 : ℝ)*((1+b')*ell)
        (normalizeOn μ (doublePyramidRoot D o ell b)).real (doublePyramidBadWall D o ell b δ) ≤
          (2*(n : ℝ)) * C * (((1+b') / R) ^ γ) *
            (μ.real (ball o (2*R)) / μ.real (doublePyramidRoot D o ell b)) * δ ^ γ := by
  obtain ⟨C, γ, hC, hγ, htube⟩ := uniform_affine_edge_tube_decay (E := Ambient (n+1)) ha ha₁ hB
  refine ⟨C, γ, hC, hγ, ?_⟩
  intro μ D hfin hsupp hcork hdoub o ell b b' hell hb' hthin hpos δ hδ hδR R
  let F := doublePyramidRoot D o ell b
  let Bad := doublePyramidBadWall D o ell b δ
  let d := (1+b')*δ
  let u := d/R
  have hR : 0 < R := by dsimp [R]; positivity
  have hU : 0 < u := div_pos (mul_pos (by positivity) hδ) hR
  have hU1 : u < 1 := (div_lt_one hR).mpr hδR
  have huR : u*R = d := div_mul_cancel₀ d hR.ne'
  have hF : F ⊆ ball o R := hthin.trans (closedThinPyramid_subset_ball hn hell hb')
  have hFfin : μ F ≠ ∞ := measure_ne_top_of_subset hF (hfin o R)
  have hRootPos : 0 < μ.real F := ENNReal.toReal_pos hpos.ne' hFfin
  let U (j : Fin n × Bool) := entryTube (pyramidWallEdge o ell j.1 j.2) d ∩ ball o R
  have hsub : Bad ∩ F ⊆ ⋃ j, U j := by
    intro x hx
    have hxWall : x ∈ pyramidWallStrip o ell δ := hx.1.resolve_left (not_not.mpr hx.2)
    obtain ⟨i, hi⟩ := hxWall
    obtain ⟨s, hs⟩ := thin_pyramid_wall_tube hb' (hthin hx.2) i hi
    exact mem_iUnion.mpr ⟨(i,s), hs, hF hx.2⟩
  have hBall : (⋃ j, U j) ⊆ ball o R := iUnion_subset fun _ => inter_subset_right
  have hPiece (j : Fin n × Bool) : μ.real (U j) ≤ C * u^γ * μ.real (ball o (2*R)) := by
    simpa only [U, pyramidWallEdge, huR] using htube μ D hfin hsupp hcork hdoub
      _ (pyramidWallDirection_codim j.1) (pyramidWallOrigin o ell j.1 j.2) o R hR u hU hU1
  have hcount : μ.real (Bad ∩ F) ≤ (2*(n : ℝ)) * (C * u^γ * μ.real (ball o (2*R))) := by
    calc
      _ ≤ μ.real (⋃ j, U j) := measureReal_mono hsub (measure_ne_top_of_subset hBall (hfin o R))
      _ ≤ ∑ j : Fin n × Bool, μ.real (U j) := measureReal_iUnion_fintype_le U
      _ ≤ ∑ _j : Fin n × Bool, C * u^γ * μ.real (ball o (2*R)) := Finset.sum_le_sum fun j _ => hPiece j
      _ = _ := by simp [Fintype.card_prod, Nat.cast_mul, nsmul_eq_mul, mul_comm (n : ℝ) 2]
  have hEq : (normalizeOn μ F).real Bad = μ.real (Bad ∩ F) / μ.real F := by
    rw [normalizeOn, measureReal_ennreal_smul_apply, ENNReal.toReal_inv,
      measureReal_restrict_apply (measurableSet_doublePyramidBadWall D o ell b δ), inv_mul_eq_div]
    rfl
  rw [hEq]
  refine (div_le_div_of_nonneg_right hcount hRootPos.le).trans_eq ?_
  have hufact : u = ((1+b') / R) * δ := by dsimp [u, d]; ring
  rw [hufact, Real.mul_rpow (by positivity) hδ.le]
  ring

theorem planarEntranceMeasure_frontier_compl_of_outward {n : ℕ}
    {D : Set (Ambient (n+1))} (hD : IsOpen D) (hUpper : upperHalfSpace n ⊆ D) :
    planarEntranceMeasure hD (frontier D)ᶜ = 0 := by
  have hEq : restrictedEntranceMeasure hD univ = planarEntranceMeasure hD := by
    ext E hE
    rw [restrictedEntranceMeasure_apply hD univ hE, planarEntranceMeasure_apply hD hE,
      Measure.restrict_univ]
  rw [← hEq]
  exact restrictedEntranceMeasure_frontier_compl hD hUpper univ


theorem uniform_retained_root_power (n : ℕ) (hn : 0 < n)
    {b b' L θ Q A β W : ℝ} (hb' : 0 ≤ b') (hbb : b' < b) (hL : 0 ≤ L)
    (hθ : 0 < θ) (hθ₁ : θ < 1) (hQ : 0 ≤ Q) (hA : 0 < A) (hβ : 0 < β) :
    ∃ C η : ℝ, 0 ≤ C ∧ 0 < η ∧ η < 1 ∧
      ∀ (D : Set (Ambient (n+1))) (o : Ambient (n+1))
        (μ ν : Measure (Ambient (n+1))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        doublePyramidRoot D o 1 b ⊆ closedThinPyramid o 1 b' →
        (∀ s, 0 < s → s < 1 →
          μ.real (doublePyramidBadWall D o 1 b s) ≤ W * s^β) →
        (∀ s, 0 < s → s < 1 → ∀ y ∈ retainedWallPatch D o 1 b' s,
          ∀ {E : Set (Ambient (n+1))}, MeasurableSet E →
          E ⊆ ball y (rootWallWindowRadius b b' L s/2) →
          μ.real E ≤ Q * s^(-A) * (ν.real E)^θ) →
        MeasurePowerBound μ ν C η := by
  classical
  let τ := (b-b')/(1+b)/(L+1)
  let R := (n+2 : ℝ)*(1+b')
  let P := (4*R*(n+2 : ℝ)/τ+2)^(n+1)
  let H := max (P*Q) W
  have hb : 0 < b := hb'.trans_lt hbb
  have hτ : 0 < τ := by dsimp [τ]; positivity [sub_pos.mpr hbb]
  have hR : 0 < R := by dsimp [R]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hH : 0 ≤ H := (mul_nonneg hP hQ).trans (le_max_left _ _)
  have hden : 0 < A + (n+1 : ℝ) + β := by positivity
  have hratio : 0 < β / (A + (n+1 : ℝ) + β) := div_pos hβ hden
  have hratio_lt : β / (A + (n+1 : ℝ) + β) < 1 := by
    rw [div_lt_one hden]
    linarith
  have hη : 0 < θ * (β / (A + (n+1 : ℝ) + β)) := mul_pos hθ hratio
  have hη_lt : θ * (β / (A + (n+1 : ℝ) + β)) < 1 := by
    calc
      _ < θ := (mul_lt_mul_of_pos_left hratio_lt hθ).trans_eq (mul_one θ)
      _ < 1 := hθ₁
  refine ⟨H * ((1/2)^(-(A+(n+1 : ℝ))) + (1/2)^β),
    θ * (β / (A+(n+1 : ℝ)+β)), by positivity, hη, hη_lt, ?_⟩
  intro D o μ ν _ _ hthin hTail hLocal
  let r := rootWallWindowRadius b b' L
  let Bad := doublePyramidBadWall D o 1 b
  have hr (s : ℝ) : r s = τ * s := by dsimp [r, τ, rootWallWindowRadius]; ring
  have hheight : (((n+1 : ℕ) : ℝ)+1) = (n : ℝ)+2 := by push_cast; ring
  have hEx (s : ℝ) (hs : 0 < s) (hcut : s < 1) :
      ∃ T : Finset (Ambient (n+1)), (∀ y ∈ T, y ∈ retainedWallPatch D o 1 b' s) ∧
        (Bad s)ᶜ ⊆ ⋃ y ∈ T, ball y (r s/2) ∧
        (T.card : ℝ) ≤ P * s^(-(n+1 : ℝ)) := by
    obtain ⟨T, hT, hCov, _, hCard⟩ :=
      exists_counted_retained_wall_cover hn D o (by norm_num : 0 < (1 : ℝ)) hb' hbb hL hs
    refine ⟨T, hT, ?_, ?_⟩
    · change (doublePyramidBadWall D o 1 b s)ᶜ ⊆ _
      rwa [compl_badWall_eq_retainedWallPatch hb' hbb hs hthin]
    · have hbase : 2*R/((r s/2)/((n+1 : ℕ)+1 : ℝ))+2 ≤
          (4*R*(n+2 : ℝ)/τ+2)/s := by
        calc
          _ = (4*R*(n+2 : ℝ)/τ+2*s)/s := by
            rw [hr, hheight]
            field_simp [hτ.ne', hs.ne', show (n : ℝ)+2 ≠ 0 from by positivity]
            ring
          _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hs.le
      have hbase₀ : 0 ≤ 2*R/((r s/2)/((n+1 : ℕ)+1 : ℝ))+2 := by
        rw [hr]
        positivity
      have hCard' : (T.card : ℝ) ≤
          (2*R/((r s/2)/((n+1 : ℕ)+1 : ℝ))+2)^(n+1) := by
        simpa only [R, r, mul_one] using hCard
      calc
        _ ≤ ((4*R*(n+2 : ℝ)/τ+2)/s)^(n+1) :=
          hCard'.trans (pow_le_pow_left₀ hbase₀ hbase (n+1))
        _ = _ := by
          have he : (n : ℝ)+1 = ((n+1 : ℕ) : ℝ) := (Nat.cast_succ n).symm
          rw [div_pow, Real.rpow_neg hs.le, he, Real.rpow_natCast, div_eq_mul_inv]
  let U (s : ℝ) (j : ℕ) : Set (Ambient (n+1)) := if j = 0 then (Bad s)ᶜ else ∅
  let cf (s : ℝ) (j : ℕ) : ℝ := if j = 0 then H * (max s 0)^(-(A+(n+1 : ℝ))) else 0
  refine measurePowerBound_of_return_wall_cover hθ hH (by positivity : 0 < A+(n+1 : ℝ))
    hβ (by norm_num : 0 < (1 : ℝ)) Bad U cf (measurableSet_doublePyramidBadWall D o 1 b) ?_ ?_ ?_ ?_ ?_ ?_
  · intro s j
    by_cases h : j = 0
    · simpa [U, h, Bad] using (measurableSet_doublePyramidBadWall D o 1 b s).compl
    · simp [U, h]
  · intro s hs hs₁ y hy
    exact mem_iUnion.mpr ⟨0, by simpa only [U, ite_eq_left rfl] using hy⟩
  · intro s j
    by_cases h : j = 0
    · exact by simpa only [cf, ite_eq_left h] using mul_nonneg hH (Real.rpow_nonneg (le_max_right s 0) (-(A+(n+1 : ℝ))))
    · simp [cf, h]
  · intro s hs hs₁
    rw [tsum_eq_single 0]
    · simp [cf, max_eq_left hs.le]
    · intro j hj
      simp [cf, hj]
  · intro s hs hs₁ j E hE hESub
    by_cases hj : j = 0
    · subst j
      simp only [U, cf, ite_eq_left rfl, max_eq_left hs.le] at hESub ⊢
      obtain ⟨T, hT, hCover, hCard⟩ := hEx s hs hs₁
      let V (y : Ambient (n+1)) := E ∩ ball y (r s/2)
      have hEcover : E ⊆ ⋃ y ∈ T, V y := by
        intro x hx
        obtain ⟨y, hy, hxB⟩ := mem_iUnion₂.mp (hCover (hESub hx))
        exact mem_iUnion₂.mpr ⟨y, hy, hx, hxB⟩
      have hPiece (y : Ambient (n+1)) (hy : y ∈ T) :
          μ.real (V y) ≤ Q*s^(-A)*(ν.real E)^θ :=
        (hLocal s hs hs₁ y (hT y hy) (hE.inter measurableSet_ball) inter_subset_right).trans
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow ENNReal.toReal_nonneg (measureReal_mono inter_subset_left) hθ.le)
            (mul_nonneg hQ (Real.rpow_nonneg hs.le _)))
      calc
        μ.real E ≤ μ.real (⋃ y ∈ T, V y) := measureReal_mono hEcover (measure_ne_top _ _)
        _ ≤ ∑ y ∈ T, μ.real (V y) := measureReal_biUnion_finset_le T V
        _ ≤ ∑ _y ∈ T, Q*s^(-A)*(ν.real E)^θ :=
          Finset.sum_le_sum fun y hy => hPiece y hy
        _ = (T.card : ℝ)*(Q*s^(-A)*(ν.real E)^θ) := by simp
        _ ≤ (P*s^(-(n+1 : ℝ)))*(Q*s^(-A)*(ν.real E)^θ) :=
          mul_le_mul_of_nonneg_right hCard (mul_nonneg (mul_nonneg hQ (Real.rpow_nonneg hs.le _))
            (Real.rpow_nonneg ENNReal.toReal_nonneg _))
        _ = (P*Q)*s^(-(A+(n+1 : ℝ)))*(ν.real E)^θ := by
          rw [show -(A+(n+1 : ℝ)) = -(n+1 : ℝ)+(-A) by ring, Real.rpow_add hs]
          ring
        _ ≤ H*s^(-(A+(n+1 : ℝ)))*(ν.real E)^θ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hs.le _))
            (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    · have hEmpty : E = ∅ := subset_empty_iff.mp (by simpa [U, hj] using hESub)
      simp [hEmpty, cf, hj]
  · intro s hs hs₁
    exact (hTail s hs hs₁).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hs.le _))

set_option maxHeartbeats 2500000 in
/-- The actual entrance fluxes in a common unit double pyramid satisfy a
two-sided power comparison, with constants uniform in the domains and
center. The common frontier is contained in a thinner pyramid and has
one point with fixed positive clearance from every base wall. -/
theorem uniform_phase_aperture_power_comparison (n : ℕ) (hn : 0 < n)
    {K M ε b b' c₀ : ℝ} (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M)
    (hε : 0 ≤ ε) (hεK : ε ≤ 1/(16*K^2))
    (hb' : 0 ≤ b') (hbb : b' < b) (hc₀ : 0 < c₀) :
    ∃ C η : ℝ, 0 ≤ C ∧ 0 < η ∧ η < 1 ∧
      ∀ {D₁ D₂ : Set (Ambient (n+1))} (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂),
        OutwardPhaseModels n K M ε D₁ → OutwardPhaseModels n K M ε D₂ →
        ∀ o : Ambient (n+1),
          D₁ ∩ rootDoublePyramid o 1 b = D₂ ∩ rootDoublePyramid o 1 b →
          doublePyramidRoot D₁ o 1 b ⊆ closedThinPyramid o 1 b' →
          (∃ x ∈ doublePyramidRoot D₁ o 1 b, ∀ i, c₀ ≤ pyramidWallGap o 1 i x) →
          let F := doublePyramidRoot D₁ o 1 b
          let μ₁ := normalizeOn (planarEntranceMeasure hD₁) F
          let μ₂ := normalizeOn (planarEntranceMeasure hD₂) F
          MeasurePowerBound μ₁ μ₂ C η ∧ MeasurePowerBound μ₂ μ₁ C η := by
  classical
  let a := (1/(4*K))/4
  have hK₀ := zero_lt_one.trans_le hK
  have ha : 0 < a := by dsimp [a]; positivity
  have ha₁ : a ≤ 1/4 := by
    dsimp [a]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact (div_le_one (by positivity)).mpr (by linarith)
  obtain ⟨L, Cret, θ, hL, hCret, hθ, hθ₁, hReturn⟩ :=
    uniform_phase_return_power_comparison n hK hM hε hεK
  obtain ⟨B₀, _, hPhaseDouble⟩ :=
    planarEntranceMeasure_doubling_of_bilateral_phase_models n hK hM hε hεK
  obtain ⟨_, _, _, _, _, _, hPhaseCork⟩ :=
    exists_localized_log_harnackChains_of_bilateral_phase_models (n := n+1) hK hM hε hεK
  let B := max 1 B₀
  have hB : 1 ≤ B := le_max_left _ _
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  obtain ⟨Cedge, β, hCedge, hβ, hWall⟩ :=
    uniform_normalized_doublePyramid_wall_strip_decay n hn ha ha₁ hB₀
  let R := (n+2 : ℝ)*((1+b')*1)
  let d := (b-b')/(1+b)
  let rc := min (d*c₀) R
  let k := (d/(L+1))/2
  let t := Real.logb 2 B
  let c := B⁻¹ * (k/(2*R))^t
  let A := 1+t*θ
  let Q := Cret*c⁻¹^θ
  let W := (2*(n : ℝ))*Cedge*((1+b')/R)^β*(B*((3*R)/rc)^t)
  have hb : 0 < b := hb'.trans_lt hbb
  have hd : 0 < d := div_pos (sub_pos.mpr hbb) (by positivity)
  have hd₁ : d ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hR : 0 < R := by dsimp [R]; positivity
  have hR₂ : 1 ≤ R := by
    have hn₂ : (1 : ℝ) ≤ (n:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    calc
      1 = 1*1 := by ring
      _ ≤ R := by
        simpa only [R, mul_one] using mul_le_mul hn₂ (show (1:ℝ) ≤ 1+b' by linarith)
          (by norm_num : (0:ℝ) ≤ 1) (by positivity : 0 ≤ (n:ℝ)+2)
  have hrc : 0 < rc := lt_min (mul_pos hd hc₀) hR
  have hk : 0 < k := by dsimp [k]; positivity
  have hk₁ : k ≤ 1 := by
    dsimp [k]
    apply (div_le_one (by norm_num)).mpr
    calc
      d/(L+1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      _ ≤ 2 := by norm_num
  have ht : 0 ≤ t := Real.logb_nonneg (by norm_num) hB
  have hc : 0 < c := by dsimp [c]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hWbase : 0 ≤ (2*(n : ℝ))*Cedge*((1+b')/R)^β := by positivity
  have hWindow (s : ℝ) : rootWallWindowRadius b b' L s / 2 = k*s := by
    dsimp [rootWallWindowRadius, k, d]
    ring
  obtain ⟨C, η, hC, hη, hη₁, hGlue⟩ :=
    uniform_retained_root_power n hn hb' hbb (zero_lt_one.trans hL).le hθ hθ₁ hQ hA hβ (W := W)
  refine ⟨C, η, hC, hη, hη₁, ?_⟩
  have hFlux {D : Set (Ambient (n+1))} (hD : IsOpen D) (hModel : OutwardPhaseModels n K M ε D) :
      (∀ x r, planarEntranceMeasure hD (ball x r) ≠ ∞) ∧
      planarEntranceMeasure hD (frontier D)ᶜ = 0 ∧
      (∀ z ∈ frontier D, ∀ r > 0, ∃ x y : Ambient (n+1),
        ball x (a*r) ⊆ D ∩ ball z (r/4) ∧ ball y (a*r) ⊆ Dᶜ ∩ ball z (r/4)) ∧
      ∀ x ∈ frontier D, ∀ r > 0,
        0 < planarEntranceMeasure hD (ball x r) ∧
        planarEntranceMeasure hD (ball x (2*r)) ≤
          ENNReal.ofReal B * planarEntranceMeasure hD (ball x r) := by
    obtain ⟨floor, hFloor⟩ := hModel.lower
    have hLow : ∀ z ∈ D, -(-floor) ≤ planarHeight z := by simpa only [neg_neg] using hFloor
    let _ := (planarEntranceMeasure_distributionalFlux hD hModel.upper hLow).1
    refine ⟨fun x r => measure_ne_top_of_subset ball_subset_closedBall
      (isCompact_closedBall x r).measure_lt_top.ne,
      planarEntranceMeasure_frontier_compl_of_outward hD hModel.upper, ?_, ?_⟩
    · intro z hz r hr
      obtain ⟨x, y, hx, hy⟩ := (hPhaseCork hD hModel.localModels).1 z hz (r/4) (by positivity)
      have hrad : (1/(4*K))*(r/4) = a*r := by dsimp [a]; ring
      rw [hrad] at hx hy
      exact ⟨x, y, hx, hy.trans (inter_subset_inter_left _ (compl_subset_compl.mpr subset_closure))⟩
    · intro x hx r hr
      obtain ⟨hp, hd⟩ := hPhaseDouble hD hModel.connected hModel.upper hLow hModel.localModels x hx r hr
      refine ⟨hp, hd.trans ?_⟩
      gcongr
      exact le_max_right _ _
  have hOne : ∀ {D₁ D₂ : Set (Ambient (n+1))} (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂),
      OutwardPhaseModels n K M ε D₁ → OutwardPhaseModels n K M ε D₂ →
      ∀ o : Ambient (n+1),
        D₁ ∩ rootDoublePyramid o 1 b = D₂ ∩ rootDoublePyramid o 1 b →
        doublePyramidRoot D₁ o 1 b ⊆ closedThinPyramid o 1 b' →
        (∃ x ∈ doublePyramidRoot D₁ o 1 b, ∀ i, c₀ ≤ pyramidWallGap o 1 i x) →
        MeasurePowerBound
          (normalizeOn (planarEntranceMeasure hD₁) (doublePyramidRoot D₁ o 1 b))
          (normalizeOn (planarEntranceMeasure hD₂) (doublePyramidRoot D₂ o 1 b)) C η := by
    intro D₁ D₂ hD₁ hD₂ hModel₁ hModel₂ o hAgree hThin₁ hCenter
    obtain ⟨x, hx₁, hxgap⟩ := hCenter
    let F₁ := doublePyramidRoot D₁ o 1 b
    let F₂ := doublePyramidRoot D₂ o 1 b
    let m₁ := planarEntranceMeasure hD₁
    let m₂ := planarEntranceMeasure hD₂
    let μ₁ := normalizeOn m₁ F₁
    let μ₂ := normalizeOn m₂ F₂
    have hEqF : F₁ = F₂ := doublePyramidRoot_eq_of_agree hAgree
    have hx₂ : x ∈ F₂ := hEqF ▸ hx₁
    have hThin₂ : F₂ ⊆ closedThinPyramid o 1 b' := hEqF ▸ hThin₁
    obtain ⟨hFin₁, hSupp₁, hCork₁, hDouble₁⟩ := hFlux hD₁ hModel₁
    obtain ⟨hFin₂, hSupp₂, _, hDouble₂⟩ := hFlux hD₂ hModel₂
    have hF₁ : F₁ ⊆ ball o R := hThin₁.trans (by simpa only [R, mul_one] using closedThinPyramid_subset_ball (o := o) hn one_pos hb')
    have hF₂ : F₂ ⊆ ball o R := hThin₂.trans (by simpa only [R, mul_one] using closedThinPyramid_subset_ball (o := o) hn one_pos hb')
    have hFfin₁ : m₁ F₁ < ∞ := (measure_ne_top_of_subset hF₁ (hFin₁ o R)).lt_top
    have hFfin₂ : m₂ F₂ < ∞ := (measure_ne_top_of_subset hF₂ (hFin₂ o R)).lt_top
    have hFpos₁ : 0 < m₁ F₁ := (hDouble₁ x hx₁.1 (d*c₀) (mul_pos hd hc₀)).1.trans_le
      (doublePyramidRoot_mass_bracket hn hSupp₁ one_pos hb' hbb hThin₁ (hThin₁ hx₁) hxgap).1
    have hFpos₂ : 0 < m₂ F₂ := (hDouble₂ x hx₂.1 (d*c₀) (mul_pos hd hc₀)).1.trans_le
      (doublePyramidRoot_mass_bracket hn hSupp₂ one_pos hb' hbb hThin₂ (hThin₂ hx₂) hxgap).1
    let _ : IsProbabilityMeasure μ₁ := normalizeOn_isProbabilityMeasure m₁ F₁ hFpos₁ hFfin₁
    let _ : IsProbabilityMeasure μ₂ := normalizeOn_isProbabilityMeasure m₂ F₂ hFpos₂ hFfin₂
    apply hGlue D₁ o μ₁ μ₂ hThin₁
    · intro s hs hs₁
      have hball : ball x rc ⊆ rootDoublePyramid o 1 b :=
        (ball_subset_ball (min_le_left (d*c₀) R)).trans
          (ball_subset_rootDoublePyramid_of_clearance hb' hbb (hThin₁ hx₁) hxgap)
      have hRat := doublePyramid_enclosing_ball_ratio_le_of_central_ball
        hFin₁ hSupp₁ hB hrc ((min_le_right _ _).trans (by linarith)) (hF₁ hx₁)
        hF₁ hFpos₁ hball (fun r hr => (hDouble₁ x hx₁.1 r hr).2)
      have hsR : (1+b')*s < R := by
        dsimp [R]
        rw [mul_one, mul_comm (1+b') s]
        exact mul_lt_mul_of_pos_right (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
      have hStrip := hWall m₁ D₁ hFin₁ hSupp₁ hCork₁
        (fun p hp r hr => (hDouble₁ p hp r hr).2) o one_pos hb' hThin₁ hFpos₁ hs hsR
      exact hStrip.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hRat hWbase) (Real.rpow_nonneg hs.le _))
    · intro s hs hs₁ y hy E hE hEBall
      let r := rootWallWindowRadius b b' L s
      have hrk : r/2 = k*s := hWindow s
      have hr : 0 < r := by linarith [mul_pos hk hs]
      have hLarge : ball y (L*r) ⊆ rootDoublePyramid o 1 b := by
        refine (ball_subset_ball ?_).trans
          (ball_subset_rootDoublePyramid_of_clearance hb' hbb hy.1.2 hy.2)
        change L*(d*s/(L+1)) ≤ d*s
        rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < L+1)]
        nlinarith [mul_pos hd hs]
      have hSmall : ball y (r/2) ⊆ rootDoublePyramid o 1 b :=
        (ball_subset_ball (by nlinarith [mul_lt_mul_of_pos_right hL hr])).trans hLarge
      have hy₁ : y ∈ F₁ := ⟨hy.1.1, hSmall (mem_ball_self (half_pos hr))⟩
      have hy₂ : y ∈ F₂ := hEqF ▸ hy₁
      have hAgreeBall : D₁ ∩ ball y (L*r) = D₂ ∩ ball y (L*r) := by
        have he := congrArg (fun S => S ∩ ball y (L*r)) hAgree
        simpa only [inter_assoc, inter_eq_right.mpr hLarge] using he
      have hNorm₁ := normalizeOn_root_inner_eq_return_target hD₁ hSupp₁ hSmall hFpos₁ hFfin₁
        (hDouble₁ y hy₁.1 (r/2) (half_pos hr)).1 (hFin₁ y _).lt_top
      have hNorm₂ := normalizeOn_root_inner_eq_return_target hD₂ hSupp₂ hSmall hFpos₂ hFfin₂
        (hDouble₂ y hy₂.1 (r/2) (half_pos hr)).1 (hFin₂ y _).lt_top
      have hEqTarget := return_target_eq_of_agree_in_pyramid hAgree hSmall
      have hBound : MeasurePowerBound (normalizeOn μ₁ (ball y (r/2)))
          (normalizeOn μ₂ (ball y (r/2))) Cret θ := by
        change MeasurePowerBound (normalizeOn (normalizeOn m₁ F₁) (ball y (r/2)))
          (normalizeOn (normalizeOn m₂ F₂) (ball y (r/2))) Cret θ
        rw [hNorm₁, hNorm₂, ← hEqTarget]
        exact (hReturn hD₁ hD₂ hModel₁ hModel₂ y hy₁.1 hy₂.1 r hr hAgreeBall).1
      have hrR : k*s ≤ 2*R := by
        have hks := mul_le_mul hk₁ hs₁.le hs.le (by norm_num : (0:ℝ) ≤ 1)
        nlinarith
      have hSmall' : ball y (k*s) ⊆ rootDoublePyramid o 1 b := hrk ▸ hSmall
      have hLower₁ : c*s^t ≤ μ₁.real (ball y (r/2)) := by
        rw [hrk]
        exact normalized_doublePyramid_relative_ball_mass_lower hFin₁ hSupp₁ hB hk hs hrR hy₁
          hF₁ hFpos₁ hSmall' (fun r hr => (hDouble₁ y hy₁.1 r hr).2)
      have hLower₂ : c*s^t ≤ μ₂.real (ball y (r/2)) := by
        rw [hrk]
        exact normalized_doublePyramid_relative_ball_mass_lower hFin₂ hSupp₂ hB hk hs hrR hy₂
          hF₂ hFpos₂ hSmall' (fun r hr => (hDouble₂ y hy₂.1 r hr).2)
      have hPos₁ : 0 < μ₁ (ball y (r/2)) := ENNReal.toReal_pos_iff.mp
        ((mul_pos hc (Real.rpow_pos_of_pos hs t)).trans_le hLower₁) |>.1
      have hLocal := local_power_coefficient_of_target_mass hE hEBall hPos₁ hc hs hCret hθ.le hLower₂ hBound
      exact hLocal.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hs hs₁.le (by dsimp [A]; linarith)) hQ)
        (Real.rpow_nonneg ENNReal.toReal_nonneg _))
  intro D₁ D₂ hD₁ hD₂ hModel₁ hModel₂ o hAgree hThin hCenter
  have hEqF := doublePyramidRoot_eq_of_agree hAgree
  have hForward := hOne hD₁ hD₂ hModel₁ hModel₂ o hAgree hThin hCenter
  have hBack := hOne hD₂ hD₁ hModel₂ hModel₁ o hAgree.symm (hEqF ▸ hThin)
    (by simpa only [← hEqF] using hCenter)
  simpa only [← hEqF] using And.intro hForward hBack

namespace NestedAddressCells

variable {ι X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  (C : NestedAddressCells ι X μ)

variable [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- Conditioning the actual address law on a cylinder is precisely the
pushforward of the corresponding normalized physical cell under the encoded
future map.  No positivity assumption is needed: both normalizations use the
same inverse cell mass. -/
theorem addressFutureLaw_eq_normalizeOn_map (a₀ : ι) (n : ℕ) (w : Fin n → ι) :
    addressFutureLaw (C.addressLaw a₀) w =
      (normalizeOn μ (C.cell n w)).map (addressShift n ∘ C.encode a₀) := by
  have hpre := C.ae_encode_preimage_cylinder a₀ n w
  have hrest : μ.restrict (C.encode a₀ ⁻¹' addressCylinder w) =
      μ.restrict (C.cell n w) := Measure.restrict_congr_set hpre
  have hmass : (μ.map (C.encode a₀)) (addressCylinder w) = μ (C.cell n w) := by
    rw [Measure.map_apply (C.measurable_encode a₀)
      (addressFiltration.le n _ (measurableSet_addressCylinder w))]
    exact measure_congr hpre
  rw [addressFutureLaw, addressLaw, normalizeOn,
    Measure.restrict_map (C.measurable_encode a₀)
      (addressFiltration.le n _ (measurableSet_addressCylinder w)),
    Measure.map_map (measurable_addressShift n) (C.measurable_encode a₀), hmass, hrest,
    Measure.map_smul _ ((measurable_addressShift n).comp (C.measurable_encode a₀)).aemeasurable]

/-- A power bound for a normalized physical cell transfers to its actual
conditional future law by the encoded future map.  Geometric identification
of the reference measure on the right is intentionally an input. -/
theorem addressFutureLaw_powerBound_of_normalizeOn
    (a₀ : ι) (n : ℕ) (w : Fin n → ι) {ν : Measure X} {K a : ℝ}
    (h : MeasurePowerBound (normalizeOn μ (C.cell n w)) ν K a) :
    MeasurePowerBound (addressFutureLaw (C.addressLaw a₀) w)
      (ν.map (addressShift n ∘ C.encode a₀)) K a := by
  rw [C.addressFutureLaw_eq_normalizeOn_map a₀ n w]
  exact h.map ((measurable_addressShift n).comp (C.measurable_encode a₀))

/-- A common measurable address chart transfers a uniform aperture comparison
to every positive-mass conditional future. The two pushforward identities
specify how the chart represents the actual future and reference laws. -/
theorem addressPowerComparison_of_aperture_charts
    {Y : Type*} [MeasurableSpace Y]
    (a₀ : ι) (ν : Measure (ℕ → ι)) {K a : ℝ}
    (hCharts : ∀ n (w : Fin n → ι), C.addressLaw a₀ (addressCylinder w) ≠ 0 →
      ∃ (m₁ m₂ : Measure Y) (coding : Y → (ℕ → ι)),
        Measurable coding ∧ MeasurePowerBound m₁ m₂ K a ∧ MeasurePowerBound m₂ m₁ K a ∧
        (normalizeOn μ (C.cell n w)).map (addressShift n ∘ C.encode a₀) = m₁.map coding ∧
        ν = m₂.map coding) :
    AddressPowerComparison (C.addressLaw a₀) ν K a := by
  intro n w hw E hE
  obtain ⟨m₁, m₂, coding, hCoding, h₁₂, h₂₁, hFuture, hRoot⟩ := hCharts n w hw
  rw [C.addressFutureLaw_eq_normalizeOn_map a₀ n w, hFuture, hRoot]
  exact ⟨h₁₂.map hCoding E hE, h₂₁.map hCoding E hE⟩

/-- Realizations of the conditional cell laws in common unit apertures give a
single two-way power comparison for all positive-mass address histories.
Each realization includes the two geometric chart identities. -/
theorem uniform_addressPowerComparison_of_phase_apertures
    (d : ℕ) (hd : 0 < d) {K M ε b b' c₀ : ℝ} (hK : 1 ≤ K)
    (hM : (K+3)*(32*K) ≤ M) (hε : 0 ≤ ε) (hεK : ε ≤ 1/(16*K^2))
    (hb' : 0 ≤ b') (hbb : b' < b) (hc₀ : 0 < c₀) :
    ∃ C₀ η : ℝ, 0 ≤ C₀ ∧ 0 < η ∧ η < 1 ∧
      ∀ (a₀ : ι) (ν : Measure (ℕ → ι)),
      (∀ n (w : Fin n → ι), C.addressLaw a₀ (addressCylinder w) ≠ 0 →
        ∃ (D₁ D₂ : Set (Ambient (d+1))) (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂)
          (o : Ambient (d+1)),
          OutwardPhaseModels d K M ε D₁ ∧ OutwardPhaseModels d K M ε D₂ ∧
          D₁ ∩ rootDoublePyramid o 1 b = D₂ ∩ rootDoublePyramid o 1 b ∧
          doublePyramidRoot D₁ o 1 b ⊆ closedThinPyramid o 1 b' ∧
          (∃ x ∈ doublePyramidRoot D₁ o 1 b, ∀ i, c₀ ≤ pyramidWallGap o 1 i x) ∧
          ∃ coding : Ambient (d+1) → (ℕ → ι), Measurable coding ∧
            let F := doublePyramidRoot D₁ o 1 b
            (normalizeOn μ (C.cell n w)).map (addressShift n ∘ C.encode a₀) =
              (normalizeOn (planarEntranceMeasure hD₁) F).map coding ∧
            ν = (normalizeOn (planarEntranceMeasure hD₂) F).map coding) →
      AddressPowerComparison (C.addressLaw a₀) ν C₀ η := by
  obtain ⟨C₀, η, hC, hη, hη₁, hCompare⟩ :=
    uniform_phase_aperture_power_comparison d hd hK hM hε hεK hb' hbb hc₀
  refine ⟨C₀, η, hC, hη, hη₁, ?_⟩
  intro a₀ ν hChart
  apply C.addressPowerComparison_of_aperture_charts (Y := Ambient (d+1)) a₀ ν
  intro n w hw
  obtain ⟨D₁, D₂, hD₁, hD₂, o, hModel₁, hModel₂, hAgree, hThin, hCenter, coding,
    hMeas, hFuture, hRoot⟩ := hChart n w hw
  obtain ⟨hForward, hBack⟩ :=
    hCompare hD₁ hD₂ hModel₁ hModel₂ o hAgree hThin hCenter
  exact ⟨_, _, coding, hMeas, hForward, hBack, hFuture, hRoot⟩

end NestedAddressCells

end

end ABG5
