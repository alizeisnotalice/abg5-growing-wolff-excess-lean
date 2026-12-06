module

public import ABG5.FrozenProductFlux
public import ABG5.LocalReturnGeometry
public import ABG5.RootWallCover
public import ABG5.GainFromLists
public import Harmonic.PlanarMass

/-!
# Physical gain on the frozen cap

The same-window return comparison applies to the exact product middle.
Planar entrance estimates and doubling control the comparison denominators.
-/

@[expose] public section

namespace ABG5

open Harmonic MeasureTheory ProbabilityTheory Set Metric Filter
open scoped ENNReal NNReal Topology

noncomputable section

universe u v

variable {n : ℕ}

/-- The common target for the ordinary planar return window, expressed in
the physical coordinates in which the cap is assembled. -/
def frozenMiddleWindow {ι : Type*} {a C : ℝ} (F : FrozenCapArray n ι a C)
    (x : Ambient ((n+1)+1)) (r : ℝ) : Set (Ambient ((n+1)+1)) :=
  F.domainᶜ ∩ capVerticalSwap n ⁻¹' ball x (r/2)

theorem measurableSet_frozenMiddleWindow {ι : Type*} {a C : ℝ} (F : FrozenCapArray n ι a C)
    (x : Ambient ((n+1)+1)) (r : ℝ) : MeasurableSet (frozenMiddleWindow F x r) :=
  F.isOpen_domain.measurableSet.compl.inter
    (measurableSet_ball.preimage (continuous_capVerticalSwap n).measurable)

private theorem normalizeOn_capSwap_map
    (μ : Measure (Ambient ((n+1)+1))) {W : Set (Ambient ((n+1)+1))}
    (hW : MeasurableSet W) :
    (normalizeOn μ (capVerticalSwap n ⁻¹' W)).map (capVerticalSwap n) =
      normalizeOn (μ.map (capVerticalSwap n)) W := by
  let j := capVerticalSwap n
  have hj := (continuous_capVerticalSwap n).measurable
  ext S hS
  rw [normalizeOn, normalizeOn, Measure.map_apply hj hS, Measure.map_apply hj hW,
    smul_apply, Measure.restrict_apply (hS.preimage hj), smul_apply,
    Measure.restrict_apply hS, Measure.map_apply hj (hS.inter hW), preimage_inter]

private theorem preimage_capSwap_window {ι : Type*} {a C : ℝ}
    (F : FrozenCapArray n ι a C) (x : Ambient ((n+1)+1)) (r : ℝ) :
    capVerticalSwap n ⁻¹' frozenMiddleWindow F x r =
      (capVerticalSwap n ⁻¹' F.domain)ᶜ ∩ ball x (r/2) := by
  ext z
  change (capVerticalSwap n z ∉ F.domain ∧
    capVerticalSwap n (capVerticalSwap n z) ∈ ball x (r/2)) ↔
    (capVerticalSwap n z ∉ F.domain ∧ z ∈ ball x (r/2))
  rw [capVerticalSwap_involutive n z]

private theorem frozenMiddleWindow_common_ball {ι : Type*} {a C : ℝ}
    (F : FrozenCapArray n ι a C) (i : ι)
    (x : Ambient ((n+1)+1)) (R : ℝ)
    (hret : ∀ z : Ambient ((n+1)+1), capVerticalSwap n z ∈ ball x R →
      let t := z.ofLp (Fin.last (n+1))
      F.width ≤ t - F.lo ∧ F.width ≤ F.hi - t ∧
        dropLast (dropLast z) ∈ F.footprint t i) :
    (capVerticalSwap n ⁻¹' F.domain) ∩ ball x R =
      planarProductDomain (F.middleProductBase i) ∩ ball x R := by
  let j := capVerticalSwap n
  let A := Harmonic.dropLast ⁻¹' F.middleProductBase i
  have h := F.domain_inter_middle_eq_product i (j ⁻¹' ball x R) hret
  change F.domain ∩ j ⁻¹' ball x R = A ∩ j ⁻¹' ball x R at h
  have H := congrArg (Set.preimage j) h
  have hJJ : j ∘ j = id := funext (capVerticalSwap_involutive n)
  change (j ⁻¹' F.domain) ∩ ball x R = (j ⁻¹' A) ∩ ball x R
  simpa only [preimage_inter, ← preimage_comp, hJJ, preimage_id] using H

private theorem frontier_of_window_agreement {E : Type*} [MetricSpace E]
    {D V : Set E} {x : E} {R : ℝ} (hR : 0 < R) (hx : x ∈ frontier D)
    (h : D ∩ ball x R = V ∩ ball x R) :
    x ∈ frontier V := by
  have hxx : x ∈ frontier D ∩ ball x R := ⟨hx, mem_ball_self hR⟩
  rw [← frontier_inter_open_inter isOpen_ball, h, frontier_inter_open_inter isOpen_ball] at hxx
  exact hxx.1

/-- The return constants are common to all microcell index types. -/
theorem uniform_frozenMiddleWindow_power_uniform_index {a C K M τ : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2)) :
    ∃ Λ P θ : ℝ, 1 < Λ ∧ 0 ≤ P ∧ 0 < θ ∧ θ < 1 ∧
      ∀ {ι : Type u} (F : FrozenCapArray n ι a C) (i : ι),
        OutwardPhaseModels (n+1) K M τ (capVerticalSwap n ⁻¹' F.domain) →
        OutwardPhaseModels (n+1) K M τ
          (planarProductDomain (F.middleProductBase i)) →
        ∀ x ∈ frontier (capVerticalSwap n ⁻¹' F.domain), ∀ r > 0,
        (∀ z : Ambient ((n+1)+1), capVerticalSwap n z ∈ ball x (Λ*r) →
          let t := z.ofLp (Fin.last (n+1))
          F.width ≤ t - F.lo ∧ F.width ≤ F.hi - t ∧
            dropLast (dropLast z) ∈ F.footprint t i) →
        let W := frozenMiddleWindow F x r
        let μ := normalizeOn (capPlanarEntranceMeasure F.isOpen_domain) W
        let ν := normalizeOn
          (capPlanarEntranceMeasure ((F.isOpen_middleProductBase i).preimage
            (continuous_dropLast (n+1)))) W
        MeasurePowerBound μ ν P θ ∧ MeasurePowerBound ν μ P θ := by
  obtain ⟨Λ, P, θ, hΛ, hP, hθ, hθ', hcompare⟩ :=
    uniform_phase_return_power_comparison (n+1) hK hM hτ hτK
  refine ⟨Λ, P, θ, hΛ, hP, hθ, hθ', ?_⟩
  intro ι F i hF hProd x hx r hr hret
  let j := capVerticalSwap n
  let D := j ⁻¹' F.domain
  let V := planarProductDomain (F.middleProductBase i)
  let W := frozenMiddleWindow F x r
  have hD := F.isOpen_domain.preimage (continuous_capVerticalSwap n)
  have hV := isOpen_planarProductDomain (F.isOpen_middleProductBase i)
  have hcomp := frozenMiddleWindow_common_ball F i x (Λ*r) hret
  have hxV := frontier_of_window_agreement (mul_pos (zero_lt_one.trans hΛ) hr) hx hcomp
  have hc := hcompare hD hV hF hProd x hx hxV r hr hcomp
  change MeasurePowerBound (normalizeOn (planarEntranceMeasure hD)
    (Dᶜ ∩ ball x (r/2))) (normalizeOn (planarEntranceMeasure hV) (Dᶜ ∩ ball x (r/2))) P θ ∧ _
    at hc
  have he := preimage_capSwap_window F x r
  rw [← he] at hc
  have hM := (continuous_capVerticalSwap n).measurable
  have hu := (hc.1.map hM)
  have hv := (hc.2.map hM)
  rw [normalizeOn_capSwap_map _ (measurableSet_frozenMiddleWindow F x r),
    normalizeOn_capSwap_map _ (measurableSet_frozenMiddleWindow F x r)] at hu hv
  exact ⟨hu, hv⟩

/-- At full amplitude a retained ball lying over one footprint has the
uniform two-way power comparison of the actual frozen cap flux and the
actual isolated cutoff product flux. Both measures use the same target. -/
theorem uniform_frozenMiddleWindow_power {ι : Type*} {a C K M τ : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2)) :
    ∃ Λ P θ : ℝ, 1 < Λ ∧ 0 ≤ P ∧ 0 < θ ∧ θ < 1 ∧
      ∀ (F : FrozenCapArray n ι a C) (i : ι),
        OutwardPhaseModels (n+1) K M τ (capVerticalSwap n ⁻¹' F.domain) →
        OutwardPhaseModels (n+1) K M τ
          (planarProductDomain (F.middleProductBase i)) →
        ∀ x ∈ frontier (capVerticalSwap n ⁻¹' F.domain), ∀ r > 0,
        (∀ z : Ambient ((n+1)+1), capVerticalSwap n z ∈ ball x (Λ*r) →
          let t := z.ofLp (Fin.last (n+1))
          F.width ≤ t - F.lo ∧ F.width ≤ F.hi - t ∧
            dropLast (dropLast z) ∈ F.footprint t i) →
        let W := frozenMiddleWindow F x r
        let μ := normalizeOn (capPlanarEntranceMeasure F.isOpen_domain) W
        let ν := normalizeOn
          (capPlanarEntranceMeasure ((F.isOpen_middleProductBase i).preimage
            (continuous_dropLast (n+1)))) W
        MeasurePowerBound μ ν P θ ∧ MeasurePowerBound ν μ P θ := by
  obtain ⟨Λ,P,θ,hΛ,hP,hθ,hθ',h⟩ :=
    uniform_frozenMiddleWindow_power_uniform_index (n := n) (a := a) (C := C) hK hM hτ hτK
  exact ⟨Λ,P,θ,hΛ,hP,hθ,hθ',h (ι := ι)⟩


private theorem norm_planeEmbed (z : Ambient (n+1)) : ‖planeEmbed z‖ = ‖z‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
  simp [planeEmbed]

/-- Uniform absolute lower bounds at fixed observation scales follow by
iterating doubling back from a ball receiving a fixed positive amount
of planar entrance mass. The pole depths and windows may vary. -/
theorem uniform_phase_planar_ball_mass_lower {K M τ H R r : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hH : 0 < H) (hr : 0 < r) :
    ∃ c : ℝ≥0, 0 < c ∧
      ∀ {D : Set (Ambient ((n+1)+1))} (hD : IsOpen D)
        (_hShape : OutwardPhaseModels (n+1) K M τ D)
        (_hLower : ∀ y ∈ D, -H ≤ planarHeight y)
        (x : Ambient ((n+1)+1)) (_hx : x ∈ frontier D) (_hR : ‖x‖ ≤ R),
      (c : ENNReal) ≤ planarEntranceMeasure hD (ball x r) := by
  obtain ⟨Λ, _, c₀, hc₀, hcOne, hLarge⟩ := planar_entrance_mass_positive (n+1)
  obtain ⟨B₀, hB₀, hDoubling⟩ :=
    planarEntranceMeasure_doubling_of_bilateral_phase_models (n+1) hK hM hτ hτK
  let B := max 1 B₀
  have hB : 1 ≤ B := le_max_left _ _
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((R+1+4*H*Λ)/r)
    (show (1:ℝ) < 2 by norm_num)
  have hk' : R+1+4*H*Λ < (2:ℝ)^k*r := (div_lt_iff₀ hr).mp hk
  let Q : Set (Ambient (n+1)) := ball 0 1
  let d : ENNReal := (ENNReal.ofReal B)^k
  have hd₀ : d ≠ 0 := by
    apply pow_ne_zero
    exact (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hB)).ne'
  have hd₁ : d ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  let v := volume Q * c₀
  have hv₀ : 0 < v := ENNReal.mul_pos
    (measure_ball_pos volume 0 zero_lt_one).ne' hc₀.ne'
  have hv₁ : v ≠ ∞ := ENNReal.mul_ne_top measure_ball_lt_top.ne
    (ne_top_of_le_ne_top ENNReal.one_ne_top hcOne)
  have hvd₁ : v/d ≠ ∞ := ENNReal.div_ne_top hv₁ hd₀
  let c : ℝ≥0 := (v/d).toNNReal
  have hce : (c : ENNReal) = v/d := ENNReal.coe_toNNReal hvd₁
  refine ⟨c, by exact_mod_cast (hce ▸ ENNReal.div_pos hv₀.ne' hd₁ : 0 < (c : ENNReal)), ?_⟩
  intro D hD hShape hLower x hx hR
  let μ := planarEntranceMeasure hD
  have hBall (y : Ambient (n+1)) (hy : y ∈ Q) :
      closedBall (planeEmbed y) (4*H*Λ) ⊆ ball x ((2:ℝ)^k*r) := by
    intro z hz
    have hplane : dist (planeEmbed y) x < R+1 := by
      refine (dist_triangle (planeEmbed y) 0 x).trans_lt ?_
      rw [dist_zero_right, dist_zero_left, norm_planeEmbed]
      have hy' : ‖y‖ < 1 := by simpa [Q, mem_ball, dist_zero_right] using hy
      linarith
    apply (dist_triangle z (planeEmbed y) x).trans_lt
    linarith [mem_closedBall.mp hz]
  have hLarge' : v ≤ μ (ball x ((2:ℝ)^k*r)) := by
    rw [planarEntranceMeasure_apply hD measurableSet_ball]
    exact (hLarge hD hH hLower measurableSet_ball (measure_ball_pos volume _ zero_lt_one)
      measurableSet_ball hBall).2
  have hIter (j : ℕ) : μ (ball x ((2:ℝ)^j*r)) ≤ (ENNReal.ofReal B)^j * μ (ball x r) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', pow_succ', mul_assoc (2:ℝ)]
      have hs : 0 < (2:ℝ)^j*r := by positivity
      have hstep := (hDoubling hD hShape.connected hShape.upper hLower
        hShape.localModels x hx _ hs).2
      refine hstep.trans ?_
      rw [mul_assoc]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) ih
  rw [hce, ENNReal.div_le_iff hd₀ hd₁, mul_comm]
  exact hLarge'.trans (hIter k)

/-- The actual entrance mass of an enclosing ball is uniformly finite when
the outward depth and its center are bounded. -/
theorem uniform_planar_ball_mass_upper {H R r : ℝ}
    (hH : 0 ≤ H) (hR : 0 ≤ R) (hr : 0 < r) :
    ∃ c : ℝ≥0, ∀ {D : Set (Ambient ((n+1)+1))} (hD : IsOpen D)
      (_hOut : upperHalfSpace (n+1) ⊆ D) (_hLower : ∀ y ∈ D, -H ≤ planarHeight y)
      (x : Ambient ((n+1)+1)) (_hx : ‖x‖ ≤ R), planarEntranceMeasure hD (ball x r) ≤ c := by
  obtain ⟨C, hC, hUpper⟩ := planarFlux_upper_of_profile (n+1)
  let V := 2*(2*r+R)+H
  let c := Real.toNNReal (C * (r ^ ((n+1)+1) / r^2) * V)
  refine ⟨c, ?_⟩
  intro D hD hOut hLower x hx
  let μ := planarEntranceMeasure hD
  let _ := (planarEntranceMeasure_distributionalFlux hD hOut hLower).1
  have hProfile (y : Ambient ((n+1)+1)) (hy : y ∈ ball x (2*r)) :
      |planarFluxPotential D y| ≤ V := by
    have hy' : ‖y‖ ≤ 2*r+R := by
      have h := dist_triangle y x 0
      rw [dist_zero_right, dist_zero_right] at h
      exact h.trans (add_le_add (mem_ball.mp hy).le hx)
    have hheight : |planarHeight y| ≤ ‖y‖ := by
      simpa only [planarHeight, Real.norm_eq_abs] using PiLp.norm_apply_le y (Fin.last (n+1))
    have hmean : |meanExitHeight D y| ≤ max H ‖y‖ := by
      simpa only [Real.norm_eq_abs] using norm_meanExitHeight_le hD hOut hLower y
    have hmax : max H ‖y‖ ≤ (2*r+R)+H := max_le (by linarith) (by linarith)
    calc
      _ ≤ |planarHeight y| + |meanExitHeight D y| := abs_sub _ _
      _ ≤ (2*r+R) + ((2*r+R)+H) :=
        add_le_add (hheight.trans hy') (hmean.trans hmax)
      _ = V := by dsimp [V]; ring
  have hReal := hUpper hD hOut hLower x hr hProfile
  have hfin : μ (ball x r) ≠ ∞ := measure_ball_lt_top.ne
  calc
    μ (ball x r) = ENNReal.ofReal (μ.real (ball x r)) := (ofReal_measureReal hfin).symm
    _ ≤ c := ENNReal.ofReal_le_ofReal hReal


private theorem capFlux_frozen_window_eq_ball {ι : Type*} {a C : ℝ}
    (F : FrozenCapArray n ι a C) (x : Ambient ((n+1)+1)) (r : ℝ)
    {V : Set (Ambient ((n+1)+1))} (hV : IsOpen V)
    (h : (capVerticalSwap n ⁻¹' F.domain) ∩ ball x (r/2) = V ∩ ball x (r/2))
    (hm : ∀ᵐ z ∂planarEntranceMeasure hV, z ∈ frontier V) :
    ((planarEntranceMeasure hV).map (capVerticalSwap n)) (frozenMiddleWindow F x r) =
      planarEntranceMeasure hV (ball x (r/2)) := by
  rw [Measure.map_apply (continuous_capVerticalSwap n).measurable
    (measurableSet_frozenMiddleWindow F x r), preimage_capSwap_window]
  apply measure_congr
  filter_upwards [hm] with z hz
  have hzV : z ∉ V := by
    rw [frontier, hV.interior_eq] at hz
    exact hz.2
  constructor
  · exact fun hz' ↦ hz'.2
  · intro hzBall
    refine ⟨fun hzD ↦ hzV (show z ∈ V ∩ ball x (r/2) from h ▸ ⟨hzD, hzBall⟩).1, hzBall⟩

/-- The absolute window flux comparison has constants uniform across microcell index types. -/
theorem uniform_frozenMiddleWindow_flux_power_after_window_uniform_index {a C K M τ : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    : ∃ Λ : ℝ, 1 < Λ ∧ ∀ {H R s t : ℝ}, 0 < H → 0 ≤ R → 0 < s → s ≤ t →
      ∃ P θ : ℝ, 0 ≤ P ∧ 0 < θ ∧ θ < 1 ∧
      ∀ {ι : Type u} (F : FrozenCapArray n ι a C) (i : ι),
        OutwardPhaseModels (n+1) K M τ (capVerticalSwap n ⁻¹' F.domain) →
        OutwardPhaseModels (n+1) K M τ
          (planarProductDomain (F.middleProductBase i)) →
        (∀ z ∈ capVerticalSwap n ⁻¹' F.domain, -H ≤ planarHeight z) →
        (∀ z ∈ planarProductDomain (F.middleProductBase i), -H ≤ planarHeight z) →
        ∀ x ∈ frontier (capVerticalSwap n ⁻¹' F.domain), ‖x‖ ≤ R →
        ∀ r, s ≤ r → r ≤ t →
        (∀ z : Ambient ((n+1)+1), capVerticalSwap n z ∈ ball x (Λ*r) →
          let y := z.ofLp (Fin.last (n+1))
          F.width ≤ y - F.lo ∧ F.width ≤ F.hi - y ∧
            dropLast (dropLast z) ∈ F.footprint y i) →
        ∀ G : Set (Ambient ((n+1)+1)), MeasurableSet G → G ⊆ frozenMiddleWindow F x r →
          capPlanarEntranceMeasure F.isOpen_domain G ≤ ENNReal.ofReal P *
            (capPlanarEntranceMeasure ((F.isOpen_middleProductBase i).preimage
              (continuous_dropLast (n+1))) G)^θ := by
  obtain ⟨Λ, P, θ, hΛ, hP, hθ, hθ', hCompare⟩ :=
    uniform_frozenMiddleWindow_power_uniform_index (n := n) (a := a) (C := C) hK hM hτ hτK
  refine ⟨Λ, hΛ, ?_⟩
  intro H R s t hH hR hs hst
  obtain ⟨lo, hlo, hLo⟩ := uniform_phase_planar_ball_mass_lower (n := n)
    (R := R) hK hM hτ hτK hH (half_pos hs)
  obtain ⟨hi, hHi⟩ := uniform_planar_ball_mass_upper (n := n) hH.le hR
    (half_pos (hs.trans_le hst))
  let B : ℝ := (hi : ℝ) * P * ((lo : ℝ)⁻¹)^θ
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hi.coe_nonneg hP)
    (Real.rpow_nonneg (inv_nonneg.mpr lo.coe_nonneg) _)
  refine ⟨B, θ, hB, hθ, hθ', ?_⟩
  intro ι F i hF hProduct hflo hplo x hx hxR r hsr hrt hret G hG hsub
  let j := capVerticalSwap n
  let D := j ⁻¹' F.domain
  let V := planarProductDomain (F.middleProductBase i)
  let p := F.isOpen_middleProductBase i
  let hD := F.isOpen_domain.preimage (continuous_capVerticalSwap n)
  let hV := isOpen_planarProductDomain p
  let W := frozenMiddleWindow F x r
  let μ := capPlanarEntranceMeasure F.isOpen_domain
  let ν := capPlanarEntranceMeasure (p.preimage (continuous_dropLast (n+1)))
  have hr : 0 < r := hs.trans_le hsr
  have hLarge := frozenMiddleWindow_common_ball F i x (Λ*r) hret
  have hxV := frontier_of_window_agreement (mul_pos (zero_lt_one.trans hΛ) hr) hx hLarge
  have hSmall : D ∩ ball x (r/2) = V ∩ ball x (r/2) := by
    have hh : ball x (r/2) ⊆ ball x (Λ*r) :=
      ball_subset_ball (by nlinarith [mul_lt_mul_of_pos_right hΛ hr])
    calc
      _ = (D ∩ ball x (Λ*r)) ∩ ball x (r/2) := by rw [inter_assoc, inter_eq_right.mpr hh]
      _ = _ := by rw [hLarge, inter_assoc, inter_eq_right.mpr hh]
  have hμW : μ W = planarEntranceMeasure hD (ball x (r/2)) :=
    capFlux_frozen_window_eq_ball F x r hD rfl
      (planarEntranceMeasure_ae_frontier hD hF.upper hflo)
  have hνW : ν W = planarEntranceMeasure hV (ball x (r/2)) :=
    capFlux_frozen_window_eq_ball F x r hV hSmall
      (planarEntranceMeasure_ae_frontier hV hProduct.upper hplo)
  have hbounds {U : Set (Ambient ((n+1)+1))} (hU : IsOpen U)
      (hS : OutwardPhaseModels (n+1) K M τ U)
      (hFloor : ∀ z ∈ U, -H ≤ planarHeight z) (hX : x ∈ frontier U) :
      (lo : ENNReal) ≤ planarEntranceMeasure hU (ball x (r/2)) ∧
        planarEntranceMeasure hU (ball x (r/2)) ≤ hi :=
    ⟨(hLo hU hS hFloor x hX hxR).trans (measure_mono (ball_subset_ball (by linarith))),
      (measure_mono (ball_subset_ball (by linarith))).trans (hHi hU hS.upper hFloor x hxR)⟩
  have hμ := hbounds hD hF hflo hx
  have hν := hbounds hV hProduct hplo hxV
  rw [← hμW] at hμ
  rw [← hνW] at hν
  have hμFin : μ W < ∞ := hμ.2.trans_lt ENNReal.coe_lt_top
  have hνFin : ν W < ∞ := hν.2.trans_lt ENNReal.coe_lt_top
  have hlo' : 0 < (lo : ENNReal) := by exact_mod_cast hlo
  have hp := measureReal_le_of_normalizeOn_power hG hsub
    (hlo'.trans_le hμ.1) hμFin (hlo'.trans_le hν.1) hνFin
    (hCompare F i hF hProduct x hx r hr hret).1
  have hμreal : μ.real W ≤ (hi : ℝ) := by
    simpa only [measureReal_def, ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top hμ.2
  have hνreal : (lo : ℝ) ≤ ν.real W := by
    simpa only [measureReal_def, ENNReal.coe_toReal] using ENNReal.toReal_mono hνFin.ne hν.1
  have hiν : (ν.real W)⁻¹ ≤ (lo : ℝ)⁻¹ :=
    inv_anti₀ (by exact_mod_cast hlo) hνreal
  have hCoef : μ.real W * P * (ν.real W)⁻¹^θ ≤ B := by
    dsimp [B]
    gcongr
  have hreal : μ.real G ≤ B * (ν.real G)^θ :=
    hp.trans (mul_le_mul_of_nonneg_right hCoef (Real.rpow_nonneg ENNReal.toReal_nonneg _))
  have hμG := measure_ne_top_of_subset hsub hμFin.ne
  have hνG := measure_ne_top_of_subset hsub hνFin.ne
  have hOf := ENNReal.ofReal_le_ofReal hreal
  rw [ofReal_measureReal hμG, ENNReal.ofReal_mul hB,
    ← ENNReal.ofReal_rpow_of_nonneg (show 0 ≤ ν.real G from ENNReal.toReal_nonneg) hθ.le,
    ofReal_measureReal hνG] at hOf
  exact hOf

/-- The actual, unnormalized frozen flux is uniformly dominated by a
positive power of the isolated cutoff product flux on a retained window.
The normalizing denominators are bounded using actual planar entrance
mass and outward phase geometry. -/
theorem uniform_frozenMiddleWindow_flux_power_after_window {ι : Type*} {a C K M τ : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    : ∃ Λ : ℝ, 1 < Λ ∧ ∀ {H R s t : ℝ}, 0 < H → 0 ≤ R → 0 < s → s ≤ t →
      ∃ P θ : ℝ, 0 ≤ P ∧ 0 < θ ∧ θ < 1 ∧
      ∀ (F : FrozenCapArray n ι a C) (i : ι),
        OutwardPhaseModels (n+1) K M τ (capVerticalSwap n ⁻¹' F.domain) →
        OutwardPhaseModels (n+1) K M τ
          (planarProductDomain (F.middleProductBase i)) →
        (∀ z ∈ capVerticalSwap n ⁻¹' F.domain, -H ≤ planarHeight z) →
        (∀ z ∈ planarProductDomain (F.middleProductBase i), -H ≤ planarHeight z) →
        ∀ x ∈ frontier (capVerticalSwap n ⁻¹' F.domain), ‖x‖ ≤ R →
        ∀ r, s ≤ r → r ≤ t →
        (∀ z : Ambient ((n+1)+1), capVerticalSwap n z ∈ ball x (Λ*r) →
          let y := z.ofLp (Fin.last (n+1))
          F.width ≤ y - F.lo ∧ F.width ≤ F.hi - y ∧
            dropLast (dropLast z) ∈ F.footprint y i) →
        ∀ G : Set (Ambient ((n+1)+1)), MeasurableSet G → G ⊆ frozenMiddleWindow F x r →
          capPlanarEntranceMeasure F.isOpen_domain G ≤ ENNReal.ofReal P *
            (capPlanarEntranceMeasure ((F.isOpen_middleProductBase i).preimage
              (continuous_dropLast (n+1))) G)^θ := by
  obtain ⟨Λ,hΛ,h⟩ := uniform_frozenMiddleWindow_flux_power_after_window_uniform_index
    (n := n) (a := a) (C := C) hK hM hτ hτK
  refine ⟨Λ,hΛ,?_⟩
  intro H R s t hH hR hs hst
  obtain ⟨P,θ,hP,hθ,hθ',hDom⟩ := h hH hR hs hst
  exact ⟨P,θ,hP,hθ,hθ',hDom (ι := ι)⟩

theorem uniform_frozenMiddleWindow_flux_power {ι : Type*} {a C K M τ H R s t : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hH : 0 < H) (hR : 0 ≤ R) (hs : 0 < s) (hst : s ≤ t) :
    ∃ Λ P θ : ℝ, 1 < Λ ∧ 0 ≤ P ∧ 0 < θ ∧ θ < 1 ∧
      ∀ (F : FrozenCapArray n ι a C) (i : ι),
        OutwardPhaseModels (n+1) K M τ (capVerticalSwap n ⁻¹' F.domain) →
        OutwardPhaseModels (n+1) K M τ
          (planarProductDomain (F.middleProductBase i)) →
        (∀ z ∈ capVerticalSwap n ⁻¹' F.domain, -H ≤ planarHeight z) →
        (∀ z ∈ planarProductDomain (F.middleProductBase i), -H ≤ planarHeight z) →
        ∀ x ∈ frontier (capVerticalSwap n ⁻¹' F.domain), ‖x‖ ≤ R →
        ∀ r, s ≤ r → r ≤ t →
        (∀ z : Ambient ((n+1)+1), capVerticalSwap n z ∈ ball x (Λ*r) →
          let y := z.ofLp (Fin.last (n+1))
          F.width ≤ y - F.lo ∧ F.width ≤ F.hi - y ∧
            dropLast (dropLast z) ∈ F.footprint y i) →
        ∀ G : Set (Ambient ((n+1)+1)), MeasurableSet G → G ⊆ frozenMiddleWindow F x r →
          capPlanarEntranceMeasure F.isOpen_domain G ≤ ENNReal.ofReal P *
            (capPlanarEntranceMeasure ((F.isOpen_middleProductBase i).preimage
              (continuous_dropLast (n+1))) G)^θ := by
  obtain ⟨Λ, hΛ, h⟩ := uniform_frozenMiddleWindow_flux_power_after_window
    (n := n) (ι := ι) (a := a) (C := C) hK hM hτ hτK
  obtain ⟨P, θ, hP, hθ, hθ', hDom⟩ := h hH hR hs hst
  exact ⟨Λ, P, θ, hΛ, hP, hθ, hθ', hDom⟩


/-- The retained-cover enlargement is fixed before the microcell index and window types. -/
theorem uniform_physical_frozen_cap_small_lists_after_window_uniform_index
    {a C K M τ : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    : ∃ Λ : ℝ, 1 < Λ ∧
      ∀ {ι : Type u} {J : Type v} [Fintype J] {H R s t : ℝ}, 0 < H → 0 ≤ R → 0 < s → s ≤ t →
      ∀ (F : ℕ → FrozenCapArray n ι a C) (i : J → ι)
        (_hF : ∀ m, OutwardPhaseModels (n+1) K M τ (capVerticalSwap n ⁻¹' (F m).domain))
        (_hP : ∀ m j, OutwardPhaseModels (n+1) K M τ
          (planarProductDomain ((F m).middleProductBase (i j))))
        (_hFloor : ∀ m z, z ∈ capVerticalSwap n ⁻¹' (F m).domain → -H ≤ planarHeight z)
        (_hProdFloor : ∀ m j z, z ∈ planarProductDomain ((F m).middleProductBase (i j)) →
          -H ≤ planarHeight z)
        (x : ℕ → J → Ambient ((n+1)+1)) (r : ℕ → J → ℝ)
        (_hx : ∀ m j, x m j ∈ frontier (capVerticalSwap n ⁻¹' (F m).domain))
        (_hxR : ∀ m j, ‖x m j‖ ≤ R)
        (_hr : ∀ m j, s ≤ r m j ∧ r m j ≤ t)
        (_hwindow : ∀ m j z, capVerticalSwap n z ∈ ball (x m j) (Λ*r m j) →
          let y := z.ofLp (Fin.last (n+1))
          (F m).width ≤ y - (F m).lo ∧ (F m).width ≤ (F m).hi - y ∧
            dropLast (dropLast z) ∈ (F m).footprint y (i j))
        (B E : ℕ → Set (Ambient ((n+1)+1)))
        (_hCover : ∀ m, B m \ E m ⊆ ⋃ j, frozenMiddleWindow (F m) (x m j) (r m j))
        (σ : ℕ → ℝ) (k : ℕ → ℕ)
        (_hCutoff : ∀ j (e : ENNReal), 0 < e → ∀ᶠ m in atTop,
          ∀ S : Finset (Grid ((n+1)+1)), S.card ≤ k m →
            capPlanarEntranceMeasure (((F m).isOpen_middleProductBase (i j)).preimage
              (continuous_dropLast (n+1)))
              (cellEvent (σ m) S ∩ frozenMiddleWindow (F m) (x m j) (r m j)) < e)
        {δ ε : ENNReal} (_hδ : δ < ε)
        (_hDiscard : ∀ᶠ m in atTop, capPlanarEntranceMeasure (F m).isOpen_domain (E m) ≤ δ),
      ∀ᶠ m in atTop, ∀ S : Finset (Grid ((n+1)+1)), S.card ≤ k m →
        capPlanarEntranceMeasure (F m).isOpen_domain (B m ∩ cellEvent (σ m) S) < ε := by
  classical
  obtain ⟨Λ, hΛ, hComp⟩ :=
    uniform_frozenMiddleWindow_flux_power_after_window_uniform_index (n := n) (a := a) (C := C)
      hK hM hτ hτK
  refine ⟨Λ, hΛ, ?_⟩
  intro ι J _ H R s t hH hR hs hst
  obtain ⟨P, θ, _, hθ, _, hDom⟩ := hComp hH hR hs hst
  intro F i hF hP hFloor hProdFloor x r hx hxR hr hwindow B E hCover σ k hCutoff δ ε hδ hDiscard
  let D := (Fintype.card J : ENNReal) * ENNReal.ofReal P
  have hD : D ≠ ∞ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have hlim := ((tendsto_const_nhds (x := δ)).add
    (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos hD hθ)).eventually_lt_const
    (show δ + 0 < ε by simpa only [add_zero] using hδ)
  have hex : ∃ e : ENNReal, 0 < e ∧ δ + D * e^θ < ε := by
    exact ((eventually_mem_nhdsWithin (s := Ioi (0:ENNReal))).and
      (hlim.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨e, he, he'⟩ := hex
  have hsmall : ∀ᶠ m in atTop, ∀ j ∈ (Finset.univ : Finset J),
      ∀ S : Finset (Grid ((n+1)+1)), S.card ≤ k m →
        capPlanarEntranceMeasure (((F m).isOpen_middleProductBase (i j)).preimage
          (continuous_dropLast (n+1)))
          (cellEvent (σ m) S ∩ frozenMiddleWindow (F m) (x m j) (r m j)) < e :=
    (eventually_all_finset Finset.univ).2 (fun j _ ↦ hCutoff j e he)
  filter_upwards [hsmall, hDiscard] with m hsmall hd S hS
  let W (j : J) := frozenMiddleWindow (F m) (x m j) (r m j)
  let V (j : J) := cellEvent (σ m) S ∩ W j
  let μ := capPlanarEntranceMeasure (F m).isOpen_domain
  have hsub : B m ∩ cellEvent (σ m) S ⊆ E m ∪ ⋃ j, V j := by
    intro z hz
    by_cases he : z ∈ E m
    · exact Or.inl he
    · obtain ⟨j, hj⟩ := mem_iUnion.mp (hCover m ⟨hz.1, he⟩)
      exact Or.inr (mem_iUnion.mpr ⟨j, hz.2, hj⟩)
  have hbound (j : J) : μ (V j) ≤ ENNReal.ofReal P * e^θ := by
    have hp := hDom (F m) (i j) (hF m) (hP m j) (hFloor m) (hProdFloor m j)
      (x m j) (hx m j) (hxR m j) (r m j) (hr m j).1 (hr m j).2 (hwindow m j)
      (V j) ((measurable_cellEvent _ _).inter (measurableSet_frozenMiddleWindow _ _ _))
      inter_subset_right
    exact hp.trans (mul_le_mul_right (ENNReal.rpow_le_rpow
      (hsmall j (Finset.mem_univ j) S hS).le hθ.le) _)
  calc
    μ (B m ∩ cellEvent (σ m) S) ≤ μ (E m ∪ ⋃ j, V j) := measure_mono hsub
    _ ≤ μ (E m) + ∑ j, μ (V j) := (measure_union_le _ _).trans
      (add_le_add le_rfl (by simpa only [tsum_fintype] using (measure_iUnion_le V (μ := μ))))
    _ ≤ δ + ∑ _j : J, ENNReal.ofReal P * e^θ := add_le_add hd (Finset.sum_le_sum (fun j _ ↦ hbound j))
    _ = δ + D * e^θ := by simp [D, nsmul_eq_mul, mul_assoc]
    _ < ε := he'

/-- A fixed finite retained cover of the physical cap transfers actual
cutoff product concentration to its frozen planar entrance flux. The
uniform comparison on each patch follows from its bilateral models,
its full-amplitude single-cell window and the physical mass bounds. -/
theorem uniform_physical_frozen_cap_small_lists_after_window {ι : Type*}
    {a C K M τ : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    : ∃ Λ : ℝ, 1 < Λ ∧
      ∀ {J : Type*} [Fintype J] {H R s t : ℝ}, 0 < H → 0 ≤ R → 0 < s → s ≤ t →
      ∀ (F : ℕ → FrozenCapArray n ι a C) (i : J → ι)
        (_hF : ∀ m, OutwardPhaseModels (n+1) K M τ (capVerticalSwap n ⁻¹' (F m).domain))
        (_hP : ∀ m j, OutwardPhaseModels (n+1) K M τ
          (planarProductDomain ((F m).middleProductBase (i j))))
        (_hFloor : ∀ m z, z ∈ capVerticalSwap n ⁻¹' (F m).domain → -H ≤ planarHeight z)
        (_hProdFloor : ∀ m j z, z ∈ planarProductDomain ((F m).middleProductBase (i j)) →
          -H ≤ planarHeight z)
        (x : ℕ → J → Ambient ((n+1)+1)) (r : ℕ → J → ℝ)
        (_hx : ∀ m j, x m j ∈ frontier (capVerticalSwap n ⁻¹' (F m).domain))
        (_hxR : ∀ m j, ‖x m j‖ ≤ R)
        (_hr : ∀ m j, s ≤ r m j ∧ r m j ≤ t)
        (_hwindow : ∀ m j z, capVerticalSwap n z ∈ ball (x m j) (Λ*r m j) →
          let y := z.ofLp (Fin.last (n+1))
          (F m).width ≤ y - (F m).lo ∧ (F m).width ≤ (F m).hi - y ∧
            dropLast (dropLast z) ∈ (F m).footprint y (i j))
        (B E : ℕ → Set (Ambient ((n+1)+1)))
        (_hCover : ∀ m, B m \ E m ⊆ ⋃ j, frozenMiddleWindow (F m) (x m j) (r m j))
        (σ : ℕ → ℝ) (k : ℕ → ℕ)
        (_hCutoff : ∀ j (e : ENNReal), 0 < e → ∀ᶠ m in atTop,
          ∀ S : Finset (Grid ((n+1)+1)), S.card ≤ k m →
            capPlanarEntranceMeasure (((F m).isOpen_middleProductBase (i j)).preimage
              (continuous_dropLast (n+1)))
              (cellEvent (σ m) S ∩ frozenMiddleWindow (F m) (x m j) (r m j)) < e)
        {δ ε : ENNReal} (_hδ : δ < ε)
        (_hDiscard : ∀ᶠ m in atTop, capPlanarEntranceMeasure (F m).isOpen_domain (E m) ≤ δ),
      ∀ᶠ m in atTop, ∀ S : Finset (Grid ((n+1)+1)), S.card ≤ k m →
        capPlanarEntranceMeasure (F m).isOpen_domain (B m ∩ cellEvent (σ m) S) < ε := by
  obtain ⟨Λ,hΛ,h⟩ := uniform_physical_frozen_cap_small_lists_after_window_uniform_index
    (n := n) (a := a) (C := C) hK hM hτ hτK
  exact ⟨Λ,hΛ,h (ι := ι)⟩

theorem uniform_physical_frozen_cap_small_lists {ι J : Type*} [Fintype J]
    {a C K M τ H R s t : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hH : 0 < H) (hR : 0 ≤ R) (hs : 0 < s) (hst : s ≤ t) :
    ∃ Λ : ℝ, 1 < Λ ∧
      ∀ (F : ℕ → FrozenCapArray n ι a C) (i : J → ι)
        (_hF : ∀ m, OutwardPhaseModels (n+1) K M τ (capVerticalSwap n ⁻¹' (F m).domain))
        (_hP : ∀ m j, OutwardPhaseModels (n+1) K M τ
          (planarProductDomain ((F m).middleProductBase (i j))))
        (_hFloor : ∀ m z, z ∈ capVerticalSwap n ⁻¹' (F m).domain → -H ≤ planarHeight z)
        (_hProdFloor : ∀ m j z, z ∈ planarProductDomain ((F m).middleProductBase (i j)) →
          -H ≤ planarHeight z)
        (x : ℕ → J → Ambient ((n+1)+1)) (r : ℕ → J → ℝ)
        (_hx : ∀ m j, x m j ∈ frontier (capVerticalSwap n ⁻¹' (F m).domain))
        (_hxR : ∀ m j, ‖x m j‖ ≤ R)
        (_hr : ∀ m j, s ≤ r m j ∧ r m j ≤ t)
        (_hwindow : ∀ m j z, capVerticalSwap n z ∈ ball (x m j) (Λ*r m j) →
          let y := z.ofLp (Fin.last (n+1))
          (F m).width ≤ y - (F m).lo ∧ (F m).width ≤ (F m).hi - y ∧
            dropLast (dropLast z) ∈ (F m).footprint y (i j))
        (B E : ℕ → Set (Ambient ((n+1)+1)))
        (_hCover : ∀ m, B m \ E m ⊆ ⋃ j, frozenMiddleWindow (F m) (x m j) (r m j))
        (σ : ℕ → ℝ) (k : ℕ → ℕ)
        (_hCutoff : ∀ j (e : ENNReal), 0 < e → ∀ᶠ m in atTop,
          ∀ S : Finset (Grid ((n+1)+1)), S.card ≤ k m →
            capPlanarEntranceMeasure (((F m).isOpen_middleProductBase (i j)).preimage
              (continuous_dropLast (n+1)))
              (cellEvent (σ m) S ∩ frozenMiddleWindow (F m) (x m j) (r m j)) < e)
        {δ ε : ENNReal} (_hδ : δ < ε)
        (_hDiscard : ∀ᶠ m in atTop, capPlanarEntranceMeasure (F m).isOpen_domain (E m) ≤ δ),
      ∀ᶠ m in atTop, ∀ S : Finset (Grid ((n+1)+1)), S.card ≤ k m →
        capPlanarEntranceMeasure (F m).isOpen_domain (B m ∩ cellEvent (σ m) S) < ε := by
  obtain ⟨Λ, hΛ, h⟩ := uniform_physical_frozen_cap_small_lists_after_window
    (n := n) (ι := ι) (a := a) (C := C) hK hM hτ hτK
  exact ⟨Λ, hΛ, h (J := J) hH hR hs hst⟩


/-- Each first-letter piece within one coarse width of a marked anchor lies
in the adjacent cells of the anchor. This transfers the actual normalized
physical grid estimate to the pushed-forward root address law. -/
theorem physical_grid_address_list_bound {ι : Type*} [MeasurableSpace ι]
    [Countable ι] [MeasurableSingletonClass ι] {N : ℕ}
    (μ : Measure (Ambient N)) (B : Set (Ambient N))
    (code : Ambient N → ℕ → ι) (hcode : Measurable code)
    (site : ι → Ambient N) {s : ℝ} (hs : 0 < s)
    (hSite : ∀ᵐ x ∂normalizeOn μ B, dist x (site (code x 0)) ≤ s)
    {k : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hGrid : ∀ T : Finset (Grid N), T.card ≤ k*3^N →
      μ (B ∩ cellEvent s T) / μ B ≤ ENNReal.ofReal ε) :
    ∀ S : Finset ι, S.card ≤ k →
      ((normalizeOn μ B).map code).real {w | w 0 ∈ S} ≤ ε := by
  classical
  intro S hS
  let T := S.biUnion (fun j ↦ adjacent (cell s (site j).ofLp))
  have hT : T.card ≤ k*3^N :=
    (Finset.card_biUnion_le_card_mul S _ _ (fun j _ ↦ (adjacent_count _).le)).trans
      (Nat.mul_le_mul_right _ hS)
  have hmeas : MeasurableSet {w : ℕ → ι | w 0 ∈ S} :=
    (Finset.finite_toSet S).measurableSet.preimage (measurable_pi_apply 0)
  have hsub : (code ⁻¹' {w | w 0 ∈ S}) ≤ᵐ[normalizeOn μ B] cellEvent s T := by
    filter_upwards [hSite] with x hx hX
    have hcoord (i : Fin N) : |x i - (site (code x 0)) i| ≤ s :=
      (show |x i - (site (code x 0)) i| ≤ dist x (site (code x 0)) by
        simpa only [Real.dist_eq] using PiLp.dist_apply_le x (site (code x 0)) i).trans hx
    exact Finset.mem_biUnion.mpr ⟨_, hX, cell_adjacent hs hcoord⟩
  rw [map_measureReal_apply hcode hmeas, measureReal_def]
  have hbound : normalizeOn μ B (cellEvent s T) ≤ ENNReal.ofReal ε := by
    rw [normalizeOn, smul_apply, Measure.restrict_apply (measurable_cellEvent _ _)]
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm, inter_comm] using hGrid T hT
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((measure_mono_ae hsub).trans hbound)).trans_eq (ENNReal.toReal_ofReal hε)

/-- Physical, normalized grid concentration gives the octadic entropy
gain for the actual address law. The upper age tail and uniformly
conditioned comparison stay in the existing address-rate theorem. -/
theorem eventually_physical_grid_rate_gt {ι : Type*} [MeasurableSpace ι]
    [Countable ι] [MeasurableSingletonClass ι] {N : ℕ}
    (ν : ℕ → Measure (Ambient N)) (B : ℕ → Set (Ambient N))
    (code : ℕ → Ambient N → ℕ → ι) (hcode : ∀ m, Measurable (code m))
    (site : ℕ → ι → Ambient N)
    (root μ : ℕ → ProbabilityMeasure (ℕ → ι))
    (hroot : ∀ m, (root m : Measure (ℕ → ι)) = (normalizeOn (ν m) (B m)).map (code m))
    (age : ℕ → ι → ℕ) (side : ℕ → ι → ℝ)
    (hstat : ∀ m, MeasurePreserving (addressShift 1) (μ m : Measure (ℕ → ι)) (μ m : Measure (ℕ → ι)))
    (hent : ∀ m, Summable fun i : ι => Real.negMulLog ((μ m : Measure (ℕ → ι)).real {w | w 0 = i}))
    {L d C a A ρ ε target : ℝ} (hL : 1 < L) (hd : 0 < d) (hC : 0 ≤ C) (ha : 0 < a)
    (hA : 0 ≤ A) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hε : 0 ≤ ε)
    (hpow : ∀ m, AddressPowerComparison (μ m : Measure (ℕ → ι)) (root m : Measure (ℕ → ι)) C a)
    (hside : ∀ m i, side m i = L⁻¹ * (8 : ℝ) ^ (-(m : ℝ) - (age m i : ℝ)))
    (htail : ∀ m j : ℕ, (root m : Measure (ℕ → ι)).real {w | j < age m (w 0)} ≤ A * ρ ^ j)
    (hSite : ∀ᶠ m in atTop, ∀ᵐ x ∂normalizeOn (ν m) (B m),
      dist x (site m (code m x 0)) ≤ octadicCoarseSide L m)
    (hGrid : ∀ᶠ m in atTop, ∀ T : Finset (Grid N), T.card ≤ octadicListLength L d m * 3^N →
      ν m (B m ∩ cellEvent (octadicCoarseSide L m) T) / ν m (B m) ≤ ENNReal.ofReal ε)
    (hfactor : 0 ≤ 1-C * ε ^ a) (htarget : target < (1-C * ε ^ a) * d) :
    ∀ᶠ m in atTop, target <
      (∫ w, addressInfiniteConditionalInformation (μ m : Measure (ℕ → ι)) w ∂(μ m : Measure (ℕ → ι))) /
      (∫ w, addressLogContraction (side m) w ∂(μ m : Measure (ℕ → ι))) := by
  apply eventually_address_rate_ratio_gt_of_octadic_inputs root μ age side hstat hent hL hd hC ha
    hA hρ₀ hρ₁ hpow hside htail _ hfactor htarget
  filter_upwards [hSite, hGrid] with m hsites hgrid S hS
  rw [hroot m]
  have hs : 0 < octadicCoarseSide L m := mul_pos (inv_pos.mpr (zero_lt_one.trans hL))
    (Real.rpow_pos_of_pos (by norm_num) _)
  exact physical_grid_address_list_bound (ν m) (B m) (code m) (hcode m) (site m)
    hs hsites hε hgrid S hS


/-- Bilateral phase models give one affine-tube exponent and constant for
the whole family of actual outward planar fluxes. -/
theorem uniform_phase_planar_affine_tube_decay {K M τ : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2)) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
      ∀ {D : Set (Ambient ((n+1)+1))} (hD : IsOpen D)
        (_hShape : OutwardPhaseModels (n+1) K M τ D)
        (V : Submodule ℝ (Ambient ((n+1)+1))) (_hCodim : 2 ≤ Module.finrank ℝ Vᗮ)
        (o x : Ambient ((n+1)+1)) (R : ℝ) (_hR : 0 < R)
        (u : ℝ) (_hu : 0 < u) (_hu₁ : u < 1),
      (planarEntranceMeasure hD).real (entryTube {z | z-o ∈ V} (u*R) ∩ ball x R) ≤
        C * u^γ * (planarEntranceMeasure hD).real (ball x (2*R)) := by
  let a : ℝ := 1/(16*K)
  have hK' : 0 < K := zero_lt_one.trans_le hK
  have ha : 0 < a := by dsimp [a]; positivity
  have ha₁ : a ≤ 1/4 := by
    dsimp [a]
    apply (div_le_iff₀ (by positivity : 0 < 16*K)).2
    linarith
  obtain ⟨B, hB, hDoub⟩ :=
    planarEntranceMeasure_doubling_of_bilateral_phase_models (n+1) hK hM hτ hτK
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (4/(a/8)) (show (1:ℝ) < 2 by norm_num)
  let P : ℝ := B^N
  let κ : ℝ := P/(1+P)
  have hP : 0 < P := pow_pos hB _
  have hκ : 0 < κ := div_pos hP (by linarith)
  have hκ₁ : κ < 1 := (div_lt_one (by linarith : 0 < 1+P)).mpr (by linarith)
  let γ := Real.log κ / Real.log ((a/4)/2)
  have hγ : 0 < γ := div_pos_of_neg_of_neg (Real.log_neg hκ hκ₁)
    (Real.log_neg (by positivity) (by linarith))
  have hM' : 1 ≤ M := by
    have h := mul_le_mul (show 1 ≤ K+3 by linarith) (show 1 ≤ 32*K by linarith)
      zero_le_one (by positivity : 0 ≤ K+3)
    exact (by simpa only [one_mul] using h.trans hM)
  have hτ' : τ ≤ 1/(4*K) := hτK.trans
    (one_div_le_one_div_of_le (by positivity) (by nlinarith))
  refine ⟨κ⁻¹, γ, inv_pos.mpr hκ, hγ, ?_⟩
  intro D hD hShape V hCodim o x R hR u hu hu₁
  obtain ⟨floor, hFloor⟩ := hShape.lower
  let μ := planarEntranceMeasure hD
  let _ := (planarEntranceMeasure_distributionalFlux (H := -floor) hD hShape.upper
    (by simpa only [neg_neg] using hFloor)).1
  have hFin (x : Ambient ((n+1)+1)) (s : ℝ) : μ (ball x s) ≠ ∞ := measure_ball_lt_top.ne
  have hSupp : μ (frontier D)ᶜ = 0 :=
    mem_ae_iff.mp (planarEntranceMeasure_ae_frontier hD hShape.upper hFloor)
  have hCork := twoSidedPhaseBalls_of_local_comparison hD hK hM' hτ hτ' hShape.localModels
  have hIter (y : Ambient ((n+1)+1)) (hy : y ∈ frontier D) (s : ℝ) (hs : 0 < s) (j : ℕ) :
      μ (ball y ((2:ℝ)^j*s)) ≤ (ENNReal.ofReal B)^j * μ (ball y s) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', pow_succ', mul_assoc (2:ℝ), mul_assoc]
      exact ((hDoub hD hShape.connected hShape.upper (H := -floor)
        (by simpa only [neg_neg] using hFloor) hShape.localModels y hy
        ((2:ℝ)^j*s) (by positivity)).2).trans (mul_le_mul_right ih _)
  have hstep (s : ℝ) (hs : 0 < s) (R' : ℝ) :
      μ.real (entryTube {z | z-o ∈ V} ((a/4)*s) ∩ ball x R') ≤
        κ * μ.real (entryTube {z | z-o ∈ V} (2*s) ∩ ball x (R'+s)) := by
    refine entryTube_step hSupp (show a/4 ≤ 1 by linarith) (show 0 < a/8 by positivity)
      hP.le hs x (hFin _ _) ?_ ?_
    · intro z hz
      obtain ⟨p, q, hp, hq⟩ := hCork z hz (s/4) (by positivity)
      have he : (1/(4*K))*(s/4) = a*s := by dsimp [a]; ring
      rw [he] at hp hq
      have hq' := hq.trans (inter_subset_inter_left _
        (compl_subset_compl.mpr (subset_closure : D ⊆ closure D)))
      have has : a*s ≤ s/4 := by linarith [mul_le_mul_of_nonneg_right ha₁ hs.le]
      simpa only [mul_div_assoc, div_mul_eq_mul_div] using
        affine_submodule_edge_hole V hCodim o (mul_pos ha hs) has hp hq'
    · intro y hy
      have hsmall := mul_pos (show 0 < a/8 by positivity) hs
      have hratio : 4*s ≤ (2:ℝ)^N*((a/8)*s) := by
        have HH := (div_lt_iff₀ (show 0 < a/8 by positivity)).mp hN
        have HH' := mul_le_mul_of_nonneg_right HH.le hs.le
        simpa only [mul_assoc] using HH'
      rw [show P = B^N from rfl, ENNReal.ofReal_pow hB.le]
      exact (measure_mono (ball_subset_ball hratio)).trans (hIter y hy _ hsmall N)
  exact entryTube_power_of_step x (hFin x) (show 0 < a/4 by positivity)
    (show a/4 ≤ 1 by linarith) hκ hκ₁ hstep R hR u hu hu₁


/-- For actual outward fluxes of uniformly thin double-pyramid roots, a
single wall width makes the discarded seam uniformly small in absolute
flux. The complementary patch has the closed-ball clearance needed for
continuation into the repeated root. -/
theorem uniform_phase_doublePyramid_root_seam_small {K M τ H : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hH : 0 ≤ H) (o : Ambient ((n+1)+1)) {ell b b' : ℝ}
    (hell : 0 < ell) (hb' : 0 ≤ b') (hbb : b' < b)
    {ε : ENNReal} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ {D : Set (Ambient ((n+1)+1))} (hD : IsOpen D)
        (_hShape : OutwardPhaseModels (n+1) K M τ D)
        (_hLower : ∀ z ∈ D, -H ≤ planarHeight z)
        (_hThin : doublePyramidRoot D o ell b ⊆ closedThinPyramid o ell b'),
        planarEntranceMeasure hD
          (rootDoublePyramid o ell b \ retainedWallPatch D o ell b' δ) < ε) ∧
      ∀ {D : Set (Ambient ((n+1)+1))} (x : Ambient ((n+1)+1)),
        x ∈ retainedWallPatch D o ell b' δ →
        closedBall x (((b-b')/(1+b))*δ/2) ⊆ rootDoublePyramid o ell b := by
  classical
  obtain ⟨C, γ, hC, hγ, hTube⟩ := uniform_phase_planar_affine_tube_decay (n := n) hK hM hτ hτK
  let R := ((n+1 : ℕ) + 2 : ℝ) * ((1+b')*ell)
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨U, hUpper⟩ := uniform_planar_ball_mass_upper (n := n)
    (R := ‖o‖) hH (norm_nonneg _) (show 0 < 2*R by positivity)
  let I := Fin (n+1) × Bool
  let A : ℝ := (Fintype.card I : ℝ) * (C * (U : ℝ))
  obtain ⟨e, he, he'⟩ := exists_between hε
  have hie : 0 < e.toReal := ENNReal.toReal_pos he.ne' (ne_top_of_lt he')
  have hlim : Tendsto (fun u : ℝ ↦ A * u^γ) (𝓝[>] 0) (𝓝 0) := by
    have hh := ((Real.continuous_rpow_const hγ.le).continuousAt (x := (0:ℝ))).tendsto
    rw [Real.zero_rpow hγ.ne'] at hh
    simpa only [mul_zero] using (hh.const_mul A).mono_left nhdsWithin_le_nhds
  have hU1 : ∀ᶠ u : ℝ in 𝓝[>] 0, u < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  have hu := ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ))).and
    (hU1.and (hlim.eventually_lt_const hie))).exists
  obtain ⟨u, hu, hu₁, huA⟩ := hu
  change 0 < u at hu
  let δ := u*R/(1+b')
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have huR : (1+b')*δ = u*R := by
    dsimp [δ]
    field_simp
  have hcontrast : 0 < b := hb'.trans_lt hbb
  have hRadius : 0 < (b-b')/(1+b)*δ := by positivity
  refine ⟨δ, hδ, ?_, ?_⟩
  · intro D hD hShape hLower hThin
    let μ := planarEntranceMeasure hD
    let B := rootDoublePyramid o ell b
    let E := B \ retainedWallPatch D o ell b' δ
    let F := doublePyramidRoot D o ell b
    let W (i : I) := entryTube (pyramidWallEdge o ell i.1 i.2) (u*R) ∩ ball o R
    have hBnd : F ⊆ ball o R :=
      hThin.trans (closedThinPyramid_subset_ball (Nat.zero_lt_succ n) hell hb')
    have hsub : E ∩ frontier D ⊆ ⋃ i, W i := by
      intro z hz
      have hzF : z ∈ F := ⟨hz.2, hz.1.1⟩
      have hzThin := hThin hzF
      have hbad : ∃ i : Fin (n+1), pyramidWallGap o ell i z < δ := by
        by_contra! h
        exact hz.1.2 ⟨⟨hz.2, hzThin⟩, h⟩
      obtain ⟨i, hi⟩ := hbad
      obtain ⟨j, hj⟩ := thin_pyramid_wall_tube hb' hzThin i hi
      exact mem_iUnion.mpr ⟨(i,j), by rwa [← huR], hBnd hzF⟩
    have hE : μ E = μ (E ∩ frontier D) :=
      measure_congr ((planarEntranceMeasure_ae_frontier hD hShape.upper hLower).mono
        (fun _ hx ↦ ⟨fun hy ↦ ⟨hy, hx⟩, And.left⟩))
    let _ := (planarEntranceMeasure_distributionalFlux hD hShape.upper hLower).1
    have hBig : μ ((⋃ i, W i)) ≠ ∞ :=
      measure_ne_top_of_subset (iUnion_subset fun _ ↦ inter_subset_right) measure_ball_lt_top.ne
    have hETop : μ E ≠ ∞ := hE ▸ measure_ne_top_of_subset hsub hBig
    have hOrg : μ.real (ball o (2*R)) ≤ (U : ℝ) := by
      simpa only [measureReal_def, ENNReal.coe_toReal] using
        ENNReal.toReal_mono ENNReal.coe_ne_top (hUpper hD hShape.upper hLower o le_rfl)
    have hEach (i : I) : μ.real (W i) ≤ C * u^γ * (U : ℝ) := by
      have HH := hTube hD hShape (pyramidWallDirection i.1) (pyramidWallDirection_codim i.1)
        (pyramidWallOrigin o ell i.1 i.2) o R hR u hu hu₁
      exact HH.trans (mul_le_mul_of_nonneg_left hOrg (by positivity))
    have hReal : μ.real E ≤ A * u^γ := by
      rw [show μ.real E = μ.real (E ∩ frontier D) from congrArg ENNReal.toReal hE]
      calc
        _ ≤ μ.real (⋃ i, W i) := measureReal_mono hsub hBig
        _ ≤ ∑ i, μ.real (W i) := measureReal_iUnion_fintype_le _
        _ ≤ ∑ _i : I, C * u^γ * (U : ℝ) := Finset.sum_le_sum (fun i _ ↦ hEach i)
        _ = _ := by simp [A, nsmul_eq_mul]; ring
    calc
      μ E = ENNReal.ofReal (μ.real E) := (ofReal_measureReal hETop).symm
      _ ≤ ENNReal.ofReal (A*u^γ) := ENNReal.ofReal_le_ofReal hReal
      _ < ε := ((ENNReal.ofReal_lt_ofReal_iff hie).mpr huA).trans
        ((ENNReal.ofReal_toReal (ne_top_of_lt he')).trans_lt he')
  · intro D x hx
    exact (closedBall_subset_ball (half_lt_self hRadius)).trans
      (ball_subset_rootDoublePyramid_of_clearance hb' hbb hx.1.2 hx.2)


private theorem dist_capVerticalSwap (x y : Ambient ((n+1)+1)) :
    dist (capVerticalSwap n x) (capVerticalSwap n y) = dist x y := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  exact Fintype.sum_equiv (Equiv.swap (Fin.last (n+1)) (Fin.last n).castSucc) _ _
    (fun _ ↦ rfl)

/-- One measurable seam and one positive displacement threshold work
for every physically assembled frozen cap with the prescribed thin root.
The statement uses the true pushed-forward planar flux. -/
theorem uniform_capDoublePyramid_root_seam_small {ι : Type*} {a C K M τ H : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hH : 0 ≤ H) (o : Ambient ((n+1)+1)) {ell b b' : ℝ}
    (hell : 0 < ell) (hb' : 0 ≤ b') (hbb : b' < b)
    {ε : ENNReal} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ (F : FrozenCapArray n ι a C),
        OutwardPhaseModels (n+1) K M τ (capVerticalSwap n ⁻¹' F.domain) →
        (∀ z ∈ capVerticalSwap n ⁻¹' F.domain, -H ≤ planarHeight z) →
        doublePyramidRoot (capVerticalSwap n ⁻¹' F.domain) o ell b ⊆ closedThinPyramid o ell b' →
        let B := capVerticalSwap n ⁻¹' rootDoublePyramid o ell b
        ∃ E : Set (Ambient ((n+1)+1)), MeasurableSet E ∧
          capPlanarEntranceMeasure F.isOpen_domain E < ε ∧
          ∀ x ∈ B, x ∉ E → closedBall x ρ ⊆ B := by
  obtain ⟨δ, hδ, hmass, hclear⟩ :=
    uniform_phase_doublePyramid_root_seam_small (n := n) hK hM hτ hτK hH o hell hb' hbb hε
  let ρ := ((b-b')/(1+b))*δ/2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity [sub_pos.mpr hbb, hb'.trans_lt hbb]
  refine ⟨ρ, hρ, ?_⟩
  intro F hShape hLower hThin
  let j := capVerticalSwap n
  let D := j ⁻¹' F.domain
  let hD := F.isOpen_domain.preimage (continuous_capVerticalSwap n)
  let P := rootDoublePyramid o ell b
  let A := retainedWallPatch D o ell b' δ
  let E := j ⁻¹' (P \ A)
  have hMeas : MeasurableSet E := ((isOpen_rootDoublePyramid o ell b).measurableSet.diff
    (isCompact_retainedWallPatch (Nat.zero_lt_succ n) D o hell hb' δ).isClosed.measurableSet).preimage
    (continuous_capVerticalSwap n).measurable
  refine ⟨E, hMeas, ?_, ?_⟩
  · have hj := (continuous_capVerticalSwap n).measurable
    have hJJ : j ∘ j = id := funext (capVerticalSwap_involutive n)
    change ((planarEntranceMeasure hD).map j) E < ε
    rw [Measure.map_apply hj hMeas, show j ⁻¹' E = P \ A by
      dsimp only [E]; rw [← preimage_comp, hJJ, preimage_id]]
    exact hmass hD hShape hLower hThin
  · intro x hx hxE y hy
    have hxA : j x ∈ A := by
      by_contra hp
      exact hxE ⟨hx, hp⟩
    have hy' : j y ∈ closedBall (j x) ρ := by
      change dist (capVerticalSwap n y) (capVerticalSwap n x) ≤ ρ
      rw [dist_capVerticalSwap]
      exact hy
    exact hclear (j x) hxA hy'


private theorem capFlux_swap_preimage_apply {F : Set (Ambient ((n+1)+1))}
    (hF : IsOpen F) {P : Set (Ambient ((n+1)+1))} (hP : MeasurableSet P) :
    capPlanarEntranceMeasure hF (capVerticalSwap n ⁻¹' P) =
      planarEntranceMeasure (hF.preimage (continuous_capVerticalSwap n)) P := by
  let j := capVerticalSwap n
  have hj := (continuous_capVerticalSwap n).measurable
  have hJJ : j ∘ j = id := funext (capVerticalSwap_involutive n)
  rw [capPlanarEntranceMeasure, Measure.map_apply hj (hP.preimage hj),
    ← preimage_comp, hJJ, preimage_id]

/-- The frozen root lower mass depends only on the phase, floor, and anchor-ball bounds. -/
theorem uniform_capDoublePyramid_root_mass_bounds_uniform_index {a C K M τ H R r : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hH : 0 < H) (hr : 0 < r)
    : ∃ lo : ℝ≥0, 0 < lo ∧
      ∀ (o : Ambient ((n+1)+1)) {ell b b' : ℝ}, 0 < ell → 0 ≤ b' →
      ∃ hi : ℝ≥0,
      ∀ {ι : Type u} (F : FrozenCapArray n ι a C),
        OutwardPhaseModels (n+1) K M τ (capVerticalSwap n ⁻¹' F.domain) →
        (∀ z ∈ capVerticalSwap n ⁻¹' F.domain, -H ≤ planarHeight z) →
        doublePyramidRoot (capVerticalSwap n ⁻¹' F.domain) o ell b ⊆ closedThinPyramid o ell b' →
        (∃ x ∈ frontier (capVerticalSwap n ⁻¹' F.domain),
          ‖x‖ ≤ R ∧ ball x r ⊆ rootDoublePyramid o ell b) →
        let B := capVerticalSwap n ⁻¹' rootDoublePyramid o ell b
        (lo : ENNReal) ≤ capPlanarEntranceMeasure F.isOpen_domain B ∧
          capPlanarEntranceMeasure F.isOpen_domain B ≤ hi := by
  obtain ⟨lo, hlo, hLo⟩ := uniform_phase_planar_ball_mass_lower (n := n) (R := R)
    hK hM hτ hτK hH hr
  refine ⟨lo,hlo,?_⟩
  intro o ell b b' hℓ hb'
  let R' := ((n+1 : ℕ) + 2 : ℝ) * ((1+b')*ell)
  have hR' : 0 < R' := by dsimp [R']; positivity
  obtain ⟨hi, hHi⟩ := uniform_planar_ball_mass_upper (n := n) (R := ‖o‖) hH.le (norm_nonneg _) hR'
  refine ⟨hi,?_⟩
  intro ι F hShape hLower hThin hAnchor
  let hD := F.isOpen_domain.preimage (continuous_capVerticalSwap n)
  let μ := planarEntranceMeasure hD
  let P := rootDoublePyramid o ell b
  have hEq : capPlanarEntranceMeasure F.isOpen_domain
      (capVerticalSwap n ⁻¹' rootDoublePyramid o ell b) = μ P :=
    capFlux_swap_preimage_apply F.isOpen_domain (isOpen_rootDoublePyramid o ell b).measurableSet
  dsimp only
  rw [hEq]
  obtain ⟨x, hx, hxNorm, hxBall⟩ := hAnchor
  refine ⟨(hLo hD hShape hLower x hx hxNorm).trans (measure_mono hxBall), ?_⟩
  have hp : μ P = μ (doublePyramidRoot (capVerticalSwap n ⁻¹' F.domain) o ell b) :=
    measure_congr ((planarEntranceMeasure_ae_frontier hD hShape.upper hLower).mono
      (fun _ hz ↦ ⟨fun hx' ↦ ⟨hz, hx'⟩, And.right⟩))
  rw [hp]
  exact (measure_mono (hThin.trans (closedThinPyramid_subset_ball (Nat.zero_lt_succ n)
    hℓ hb'))).trans (hHi hD hShape.upper hLower o le_rfl)

/-- Absolute upper and positive lower bounds for the real frozen root
mass. A retained center with a fixed inner ball is the geometric datum
needed for the lower bound. The entire thin root gives the upper bound. -/
theorem uniform_capDoublePyramid_root_mass_bounds {ι : Type*} {a C K M τ H R r : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hH : 0 < H) (hr : 0 < r)
    (o : Ambient ((n+1)+1)) {ell b b' : ℝ} (hell : 0 < ell) (hb' : 0 ≤ b') :
    ∃ lo hi : ℝ≥0, 0 < lo ∧
      ∀ (F : FrozenCapArray n ι a C),
        OutwardPhaseModels (n+1) K M τ (capVerticalSwap n ⁻¹' F.domain) →
        (∀ z ∈ capVerticalSwap n ⁻¹' F.domain, -H ≤ planarHeight z) →
        doublePyramidRoot (capVerticalSwap n ⁻¹' F.domain) o ell b ⊆ closedThinPyramid o ell b' →
        (∃ x ∈ frontier (capVerticalSwap n ⁻¹' F.domain),
          ‖x‖ ≤ R ∧ ball x r ⊆ rootDoublePyramid o ell b) →
        let B := capVerticalSwap n ⁻¹' rootDoublePyramid o ell b
        (lo : ENNReal) ≤ capPlanarEntranceMeasure F.isOpen_domain B ∧
          capPlanarEntranceMeasure F.isOpen_domain B ≤ hi := by
  obtain ⟨lo,hlo,hRoot⟩ := uniform_capDoublePyramid_root_mass_bounds_uniform_index
    (n := n) (a := a) (C := C) (R := R) hK hM hτ hτK hH hr
  obtain ⟨hi,h⟩ := hRoot o (b := b) hell hb'
  exact ⟨lo,hi,hlo,h (ι := ι)⟩


/-- The repeated-root lower mass is fixed before the microcell index type and aperture geometry. -/
theorem uniform_capDoublePyramid_repeated_root_lists_off_exception_uniform_index
    {a C K M τ H R r : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hH : 0 < H) (hr : 0 < r)
    : ∃ c : ℝ≥0, 0 < c ∧
      ∀ {ι : Type u} (o : Ambient ((n+1)+1)) {ell b b' : ℝ},
      0 < ell → 0 ≤ b' → b' < b →
      ∀ (F : ℕ → FrozenCapArray n ι a C) (U : ℕ → Set (Ambient ((n+1)+1)))
        (hU : ∀ j, IsOpen (U j)) (_hsub : ∀ j, (F j).domain ⊆ U j)
        (_hShape : ∀ j, OutwardPhaseModels (n+1) K M τ (capVerticalSwap n ⁻¹' (F j).domain))
        (_hLower : ∀ j z, z ∈ U j → -H ≤ z.ofLp (Fin.last n).castSucc)
        (_hThin : ∀ j, doublePyramidRoot (capVerticalSwap n ⁻¹' (F j).domain) o ell b ⊆
          closedThinPyramid o ell b')
        (_hAnchor : ∀ j, ∃ x ∈ frontier (capVerticalSwap n ⁻¹' (F j).domain),
          ‖x‖ ≤ R ∧ ball x r ⊆ rootDoublePyramid o ell b),
      let B := capVerticalSwap n ⁻¹' rootDoublePyramid o ell b
      ∀ (_hfoot : ∀ j, U j \ (F j).domain ⊆ B)
        (s : ℕ → ℝ) (_hs : ∀ j, 0 < s j) (_hsLim : Tendsto s atTop (𝓝 0))
        (k : ℕ → ℕ) (e : ℕ → ENNReal) (_he : Tendsto e atTop (𝓝 0))
        (E₀ : ℕ → Set (Ambient ((n+1)+1))) (_hE₀ : ∀ j, MeasurableSet (E₀ j))
        (_hmove : ∀ᶠ j in atTop, ∀ᵐ x ∂capPlanarEntranceMeasure (F j).isOpen_domain,
          x ∉ E₀ j → harmonicMeasure (U j) x {y | s j < dist y x} ≤ e j)
        {m ε σ δ : ENNReal} (_hσ : σ < δ) (_hδ : δ < ((c/2 : ℝ≥0) : ENNReal))
        (_hε : m + δ < ε * ((c/2 : ℝ≥0) : ENNReal))
        (_hMass₀ : ∀ᶠ j in atTop, capPlanarEntranceMeasure (F j).isOpen_domain (E₀ j) ≤ σ)
        (_hOld : ∀ᶠ j in atTop, ∀ T : Finset (Grid ((n+1)+1)), T.card ≤ k j * 3^((n+1)+1) →
          capPlanarEntranceMeasure (F j).isOpen_domain (B ∩ cellEvent (s j) T) ≤ m),
      ∀ᶠ j in atTop, ∀ S : Finset (Grid ((n+1)+1)), S.card ≤ k j →
        capPlanarEntranceMeasure (hU j) (B ∩ cellEvent (s j) S) /
          capPlanarEntranceMeasure (hU j) B < ε := by
  classical
  obtain ⟨c, hc, hRoot⟩ := uniform_capDoublePyramid_root_mass_bounds_uniform_index
    (n := n) (a := a) (C := C) (R := R) hK hM hτ hτK hH hr
  refine ⟨c, hc, ?_⟩
  intro ι o ell b b' hℓ hb' hbb F U hU hsub hShape hLower hThin hAnchor B hfoot s hs hsLim k e he E₀ hE₀ hmove m ε σ δ hσ hδ hε hMass₀ hOld
  obtain ⟨Cmax,hMass⟩ := hRoot o (b := b) hℓ hb'
  let swap := capVerticalSwap n
  have hFloor (j : ℕ) (z : Ambient ((n+1)+1)) (hz : z ∈ swap ⁻¹' (F j).domain) :
      -H ≤ planarHeight z := by
    have h := hLower j (swap z) (hsub j hz)
    change -H ≤ z.ofLp (Fin.last (n+1))
    change -H ≤ z.ofLp (Equiv.swap (Fin.last (n+1)) (Fin.last n).castSucc (Fin.last n).castSucc)
      at h
    rwa [Equiv.swap_apply_right] at h
  have hmass (j : ℕ) := hMass (F j) (hShape j) (hFloor j) (hThin j) (hAnchor j)
  obtain ⟨ρ, hρ, hSeam⟩ := uniform_capDoublePyramid_root_seam_small
    (n := n) (ι := ι) (a := a) (C := C) hK hM hτ hτK hH.le o hℓ hb' hbb (tsub_pos_of_lt hσ)
  choose E hE hSmall hclear using fun j ↦ hSeam (F j) (hShape j) (hFloor j) (hThin j)
  let E' (j : ℕ) := if s j ≤ ρ then E j ∪ E₀ j else B
  have hB : MeasurableSet B := (isOpen_rootDoublePyramid o ell b).measurableSet.preimage
    (continuous_capVerticalSwap n).measurable
  have hE' (j : ℕ) : MeasurableSet (E' j) := by
    dsimp only [E']
    split
    · exact (hE j).union (hE₀ j)
    · exact hB
  have hclear' (j : ℕ) (x : Ambient ((n+1)+1)) (hx : x ∈ B) (hxE : x ∉ E' j) :
      closedBall x (s j) ⊆ B := by
    by_cases hh : s j ≤ ρ
    · exact (closedBall_subset_closedBall hh).trans (hclear j x hx (fun h ↦ hxE (by simp [E',hh,h])))
    · exact False.elim (hxE (by simpa [E', hh] using hx))
  have hSeam' : ∀ᶠ j in atTop, capPlanarEntranceMeasure (F j).isOpen_domain (E' j) ≤ δ := by
    filter_upwards [hsLim.eventually_lt_const hρ, hMass₀] with j hj hj₀
    simp only [E', ite_eq_left hj.le]
    exact (measure_union_le _ _).trans
      ((add_le_add (hSmall j).le hj₀).trans_eq (tsub_add_cancel_of_le hσ.le))
  have hErr : Tendsto (fun j ↦ e j * capPlanarEntranceMeasure (F j).isOpen_domain B) atTop (𝓝 0) := by
    have hh := ENNReal.Tendsto.mul_const he (Or.inr (show (Cmax : ENNReal) ≠ ∞ from ENNReal.coe_ne_top))
    simp only [zero_mul] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun _ ↦ bot_le) (fun j ↦ mul_le_mul_right (hmass j).2 _)
  exact cap_planar_repeated_root_lists_eventually F U hU hsub (fun _ ↦ -H) hLower
    (fun _ ↦ B) E' (fun _ ↦ hB) hE' hfoot s hs k hclear' hSeam' hOld e
    (hmove.mono fun j hj ↦ hj.mono fun x hx hxB hxE ↦ hx (fun h ↦ hxE (by
      by_cases hh : s j ≤ ρ
      · simp only [E', ite_eq_left hh]
        exact Or.inr h
      · simpa [E',hh] using hxB))) hErr hc
    (fun j ↦ (hmass j).1) hδ hε

/-- Transfer list concentration while charging a measured exceptional region of the pure sweep. -/
theorem uniform_capDoublePyramid_repeated_root_lists_off_exception {ι : Type*}
    {a C K M τ H R r : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hH : 0 < H) (hr : 0 < r)
    (o : Ambient ((n+1)+1)) {ell b b' : ℝ}
    (hell : 0 < ell) (hb' : 0 ≤ b') (hbb : b' < b) :
    ∃ c : ℝ≥0, 0 < c ∧
      ∀ (F : ℕ → FrozenCapArray n ι a C) (U : ℕ → Set (Ambient ((n+1)+1)))
        (hU : ∀ j, IsOpen (U j)) (_hsub : ∀ j, (F j).domain ⊆ U j)
        (_hShape : ∀ j, OutwardPhaseModels (n+1) K M τ (capVerticalSwap n ⁻¹' (F j).domain))
        (_hLower : ∀ j z, z ∈ U j → -H ≤ z.ofLp (Fin.last n).castSucc)
        (_hThin : ∀ j, doublePyramidRoot (capVerticalSwap n ⁻¹' (F j).domain) o ell b ⊆
          closedThinPyramid o ell b')
        (_hAnchor : ∀ j, ∃ x ∈ frontier (capVerticalSwap n ⁻¹' (F j).domain),
          ‖x‖ ≤ R ∧ ball x r ⊆ rootDoublePyramid o ell b),
      let B := capVerticalSwap n ⁻¹' rootDoublePyramid o ell b
      ∀ (_hfoot : ∀ j, U j \ (F j).domain ⊆ B)
        (s : ℕ → ℝ) (_hs : ∀ j, 0 < s j) (_hsLim : Tendsto s atTop (𝓝 0))
        (k : ℕ → ℕ) (e : ℕ → ENNReal) (_he : Tendsto e atTop (𝓝 0))
        (E₀ : ℕ → Set (Ambient ((n+1)+1))) (hE₀ : ∀ j, MeasurableSet (E₀ j))
        (_hmove : ∀ᶠ j in atTop, ∀ᵐ x ∂capPlanarEntranceMeasure (F j).isOpen_domain,
          x ∉ E₀ j → harmonicMeasure (U j) x {y | s j < dist y x} ≤ e j)
        {m ε σ δ : ENNReal} (_hσ : σ < δ) (_hδ : δ < ((c/2 : ℝ≥0) : ENNReal))
        (_hε : m + δ < ε * ((c/2 : ℝ≥0) : ENNReal))
        (_hMass₀ : ∀ᶠ j in atTop, capPlanarEntranceMeasure (F j).isOpen_domain (E₀ j) ≤ σ)
        (_hOld : ∀ᶠ j in atTop, ∀ T : Finset (Grid ((n+1)+1)), T.card ≤ k j * 3^((n+1)+1) →
          capPlanarEntranceMeasure (F j).isOpen_domain (B ∩ cellEvent (s j) T) ≤ m),
      ∀ᶠ j in atTop, ∀ S : Finset (Grid ((n+1)+1)), S.card ≤ k j →
        capPlanarEntranceMeasure (hU j) (B ∩ cellEvent (s j) S) /
          capPlanarEntranceMeasure (hU j) B < ε := by
  obtain ⟨c,hc,hTransfer⟩ := uniform_capDoublePyramid_repeated_root_lists_off_exception_uniform_index
    (n := n) (a := a) (C := C) (R := R) hK hM hτ hτK hH hr
  exact ⟨c,hc,hTransfer (ι := ι) o hell hb' hbb⟩


/-- A positive physical root patch, the thin-pyramid seam estimate and
a vanishing continuation displacement error yield the required normalized
repeated-root grid bound. The frozen small-list tolerance is fixed below
the target times half of the uniform lower root mass. -/
theorem uniform_capDoublePyramid_repeated_root_lists {ι : Type*}
    {a C K M τ H R r : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hH : 0 < H) (hr : 0 < r)
    (o : Ambient ((n+1)+1)) {ell b b' : ℝ}
    (hell : 0 < ell) (hb' : 0 ≤ b') (hbb : b' < b) :
    ∃ c : ℝ≥0, 0 < c ∧
      ∀ (F : ℕ → FrozenCapArray n ι a C) (U : ℕ → Set (Ambient ((n+1)+1)))
        (hU : ∀ j, IsOpen (U j)) (_hsub : ∀ j, (F j).domain ⊆ U j)
        (_hShape : ∀ j, OutwardPhaseModels (n+1) K M τ (capVerticalSwap n ⁻¹' (F j).domain))
        (_hLower : ∀ j z, z ∈ U j → -H ≤ z.ofLp (Fin.last n).castSucc)
        (_hThin : ∀ j, doublePyramidRoot (capVerticalSwap n ⁻¹' (F j).domain) o ell b ⊆
          closedThinPyramid o ell b')
        (_hAnchor : ∀ j, ∃ x ∈ frontier (capVerticalSwap n ⁻¹' (F j).domain),
          ‖x‖ ≤ R ∧ ball x r ⊆ rootDoublePyramid o ell b),
      let B := capVerticalSwap n ⁻¹' rootDoublePyramid o ell b
      ∀ (_hfoot : ∀ j, U j \ (F j).domain ⊆ B)
        (s : ℕ → ℝ) (_hs : ∀ j, 0 < s j) (_hsLim : Tendsto s atTop (𝓝 0))
        (k : ℕ → ℕ) (e : ℕ → ENNReal) (_he : Tendsto e atTop (𝓝 0))
        (_hmove : ∀ᶠ j in atTop, ∀ᵐ x ∂capPlanarEntranceMeasure (F j).isOpen_domain,
          harmonicMeasure (U j) x {y | s j < dist y x} ≤ e j)
        {m ε : ENNReal} (_hε : m < ε * ((c/2 : ℝ≥0) : ENNReal))
        (_hOld : ∀ᶠ j in atTop, ∀ T : Finset (Grid ((n+1)+1)), T.card ≤ k j * 3^((n+1)+1) →
          capPlanarEntranceMeasure (F j).isOpen_domain (B ∩ cellEvent (s j) T) ≤ m),
      ∀ᶠ j in atTop, ∀ S : Finset (Grid ((n+1)+1)), S.card ≤ k j →
        capPlanarEntranceMeasure (hU j) (B ∩ cellEvent (s j) S) /
          capPlanarEntranceMeasure (hU j) B < ε := by
  obtain ⟨c,hc,hTransfer⟩ := uniform_capDoublePyramid_repeated_root_lists_off_exception
    (n := n) (ι := ι) (a := a) (C := C) (R := R) hK hM hτ hτK hH hr o hell hb' hbb
  refine ⟨c,hc,?_⟩
  intro F U hU hsub hShape hLower hThin hAnchor B hfoot s hs hsLim k e he hmove m ε hε hOld
  let c' : ℝ≥0 := c/2
  have hc' : 0 < (c' : ENNReal) := by exact_mod_cast (show 0 < c' by dsimp [c']; positivity)
  have hδex : ∃ δ : ENNReal, 0 < δ ∧ δ < (c' : ENNReal) ∧ m + δ < ε * (c' : ENNReal) := by
    have ht := ((tendsto_const_nhds (x := m)).add
      (tendsto_id : Tendsto id (𝓝 (0 : ENNReal)) (𝓝 0))).eventually_lt_const
      (show m + 0 < ε * (c' : ENNReal) by simpa only [add_zero] using hε)
    have hsmall : ∀ᶠ d : ENNReal in 𝓝 0, d < (c' : ENNReal) := Iio_mem_nhds hc'
    have hs := hsmall.and ht
    exact ((eventually_mem_nhdsWithin (s := Ioi (0:ENNReal))).and
      (hs.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨δ, hδ, hδc, hδε⟩ := hδex
  exact hTransfer F U hU hsub hShape hLower hThin hAnchor hfoot s hs hsLim k e he
    (fun _ ↦ ∅) (fun _ ↦ MeasurableSet.empty) (hmove.mono fun _ h ↦ h.mono fun _ hx _ ↦ hx)
    hδ hδc hδε (Eventually.of_forall fun _ ↦ by simp) hOld

end

end ABG5
