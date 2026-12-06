module

public import ABG5.OctadicResetDisplacement

/-! Half-open grid cells meeting the physical terminal supports. -/

@[expose] public section

namespace ABG5

open Harmonic MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

/-- A set whose oscillation is at most one mesh width in every coordinate
meets at most two half-open cells in each coordinate. The lower coordinate
extrema can lie outside the set. -/
theorem exists_cellEvent_cover_card_le_two_pow {d : ℕ} (P : Set (Ambient d)) {s : ℝ}
    (hs : 0 < s) (hdiam : ∀ x ∈ P, ∀ y ∈ P, ∀ i : Fin d, |x i-y i| ≤ s) :
    ∃ T : Finset (Grid d), T.card ≤ 2^d ∧ P ⊆ cellEvent s T := by
  classical
  by_cases hP : P.Nonempty
  · obtain ⟨p, hp⟩ := hP
    let C (i : Fin d) := (fun x : Ambient d ↦ x i) '' P
    let lo (i : Fin d) := sInf (C i)
    let g (i : Fin d) := ⌊lo i/s⌋
    let T := Fintype.piFinset (fun i ↦ ({g i, g i+1} : Finset ℤ))
    have hbelow (i : Fin d) : BddBelow (C i) := by
      refine ⟨p i-s, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have hh := (abs_le.mp (hdiam p hp x hx i)).2
      change p i-s ≤ x i
      linarith
    have hcard (i : Fin d) : ({g i, g i+1} : Finset ℤ).card = 2 := by
      simp [Finset.card_insert_of_notMem (show g i ∉ ({g i+1} : Finset ℤ) by simp)]
    refine ⟨T, ?_, ?_⟩
    · rw [show T.card = 2^d by simp [T, Fintype.card_piFinset, hcard]]
    · intro x hx
      exact Fintype.mem_piFinset.mpr (fun i ↦ by
        have hlo : lo i ≤ x i := csInf_le (hbelow i) ⟨x, hx, rfl⟩
        have hhi : x i-s ≤ lo i := by
          refine le_csInf ⟨p i, p, hp, rfl⟩ ?_
          rintro _ ⟨y, hy, rfl⟩
          have hh := (abs_le.mp (hdiam x hx y hy i)).2
          change x i-s ≤ y i
          linarith
        have hL : g i ≤ ⌊x i/s⌋ :=
          Int.floor_le_floor ((div_le_div_iff_of_pos_right hs).mpr hlo)
        have hR : ⌊x i/s⌋ ≤ g i+1 := by
          have hh : x i/s ≤ (lo i+s)/s :=
            (div_le_div_iff_of_pos_right hs).mpr (by linarith)
          rw [add_div, div_self hs.ne'] at hh
          simpa only [g, Int.floor_add_one] using Int.floor_le_floor hh
        change ⌊x i/s⌋ ∈ ({g i, g i+1} : Finset ℤ)
        rw [Finset.mem_insert, Finset.mem_singleton]
        omega)
  · exact ⟨∅, by simp, fun x hx ↦ (hP ⟨x,hx⟩).elim⟩

/-- The Euclidean diameter of a closed terminal double pyramid is at most
the horizontal base diameter plus two maximum normal displacements. -/
theorem closed_resetDoublePyramid_dist_le {d : ℕ} {Q : Set (Ambient d)}
    (pose : Ambient (d+1) ≃ᵢ Ambient (d+1)) {b s D : ℝ}
    (hb : 0 ≤ b)
    (hwall : ∀ u, dropLast u ∈ Q → resetWall Q u ≤ s)
    (hdiam : ∀ x ∈ Q, ∀ y ∈ Q, dist x y ≤ D)
    {x y : Ambient (d+1)}
    (hx : x ∈ closure (pose '' resetDoublePyramid Q b))
    (hy : y ∈ closure (pose '' resetDoublePyramid Q b)) :
    dist x y ≤ D+2*b*s := by
  let P := pose '' resetDoublePyramid Q b
  have hpoint {u : Ambient (d+1)} (hu : u ∈ resetDoublePyramid Q b) :
      dropLast u ∈ Q ∧ dist (resetFrameFoot u) u ≤ b*s := by
    have ht : |u (Fin.last d)| < b*resetWall Q u := hu
    have hQ : dropLast u ∈ Q := by
      by_contra h
      have hw : resetWall Q u = 0 := infDist_zero_of_mem h
      rw [hw,mul_zero] at ht
      exact (abs_nonneg _).not_gt ht
    refine ⟨hQ, ?_⟩
    change dist (down u (u (Fin.last d))) u ≤ b*s
    rw [resetFrame_normal_dist]
    exact ht.le.trans (mul_le_mul_of_nonneg_left (hwall u hQ) hb)
  have hdist {u v : Ambient (d+1)} (hu : u ∈ P) (hv : v ∈ P) :
      dist u v ≤ D+2*b*s := by
    obtain ⟨u,hu,rfl⟩ := hu
    obtain ⟨v,hv,rfl⟩ := hv
    obtain ⟨huQ,hu'⟩ := hpoint hu
    obtain ⟨hvQ,hv'⟩ := hpoint hv
    have hmid := hdiam _ huQ _ hvQ
    rw [← resetFrameFoot_dist_eq_horizontal] at hmid
    rw [pose.dist_eq]
    linarith [dist_triangle u (resetFrameFoot u) v,
      dist_triangle (resetFrameFoot u) (resetFrameFoot v) v, dist_comm u (resetFrameFoot u)]
  have hclosed₁ (z : Ambient (d+1)) : IsClosed {w | dist z w ≤ D+2*b*s} :=
    isClosed_le (continuous_const.dist continuous_id) continuous_const
  have hclosed₂ (z : Ambient (d+1)) : IsClosed {w | dist w z ≤ D+2*b*s} :=
    isClosed_le (continuous_id.dist continuous_const) continuous_const
  exact closure_minimal (fun z hz ↦ closure_minimal (fun w hw ↦ hdist hz hw) (hclosed₁ z) hy)
    (hclosed₂ y) hx

/-- Any fixed multiple of the finest terminal width is eventually at most
the octadic coarse width. -/
theorem eventually_terminalWidth_le_octadicCoarseSide {L : ℝ} (hL : 0 < L) (D : ℝ) :
    ∀ᶠ m in atTop, D*(L⁻¹*resetOctadicSide m) ≤ octadicCoarseSide L m := by
  have hf : Tendsto (fun m : ℕ ↦ ⌊Real.sqrt (m : ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hp := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 8 by norm_num)).comp hf
  filter_upwards [tendsto_atTop.mp hp D] with m hm
  rw [octadicCoarseSide_eq_resetSide, mul_comm D]
  exact mul_le_mul_of_nonneg_left hm (mul_nonneg (inv_nonneg.mpr hL.le) (resetOctadicSide_pos m).le)

/-- The code of a root point selects its actual closed first-level support.
Cover a list of such supports using at most two half-open cells in each
coordinate per letter, including points on support or grid walls. -/
theorem physical_grid_address_list_bound_of_closed_supports
    {I : Type*} [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I] {d : ℕ}
    (μ : Measure (Ambient (d+1))) (B : Set (Ambient (d+1)))
    (code : Ambient (d+1) → ℕ → I) (hcode : Measurable code)
    (Q : I → Set (Ambient d)) (pose : I → Ambient (d+1) ≃ᵢ Ambient (d+1))
    (side baseDiameter : I → ℝ) {b s : ℝ} (hb : 0 ≤ b) (hs : 0 < s)
    (hwall : ∀ i u, dropLast u ∈ Q i → resetWall (Q i) u ≤ side i)
    (hdiam : ∀ i, ∀ x ∈ Q i, ∀ y ∈ Q i, dist x y ≤ baseDiameter i)
    (hsize : ∀ i, baseDiameter i + 2*b*side i ≤ s)
    (hcode_support : ∀ᵐ x ∂normalizeOn μ B,
      x ∈ closure (pose (code x 0) '' resetDoublePyramid (Q (code x 0)) b))
    {k : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hGrid : ∀ T : Finset (Grid (d+1)), T.card ≤ k*2^(d+1) →
      μ (B ∩ cellEvent s T) / μ B ≤ ENNReal.ofReal ε) :
    ∀ S : Finset I, S.card ≤ k →
      ((normalizeOn μ B).map code).real {w | w 0 ∈ S} ≤ ε := by
  classical
  have hcover (i : I) : ∃ T : Finset (Grid (d+1)), T.card ≤ 2^(d+1) ∧
      closure (pose i '' resetDoublePyramid (Q i) b) ⊆ cellEvent s T :=
    exists_cellEvent_cover_card_le_two_pow _ hs (fun x hx y hy j ↦
      (show |x j-y j| ≤ dist x y by simpa only [Real.dist_eq] using PiLp.dist_apply_le x y j).trans
        ((closed_resetDoublePyramid_dist_le (pose i) hb (hwall i) (hdiam i) hx hy).trans (hsize i)))
  choose T hcard hsub using hcover
  intro S hS
  let U := S.biUnion T
  have hU : U.card ≤ k*2^(d+1) :=
    (Finset.card_biUnion_le_card_mul S T _ (fun i _ ↦ hcard i)).trans (Nat.mul_le_mul_right _ hS)
  have hmeas : MeasurableSet {w : ℕ → I | w 0 ∈ S} :=
    (Finset.finite_toSet S).measurableSet.preimage (measurable_pi_apply 0)
  have hdom : (code ⁻¹' {w | w 0 ∈ S}) ≤ᵐ[normalizeOn μ B] cellEvent s U := by
    filter_upwards [hcode_support] with x hx hxS
    exact Finset.mem_biUnion.mpr ⟨code x 0, hxS, hsub _ hx⟩
  rw [map_measureReal_apply hcode hmeas, measureReal_def]
  have hbound : normalizeOn μ B (cellEvent s U) ≤ ENNReal.ofReal ε := by
    rw [normalizeOn, smul_apply, Measure.restrict_apply (measurable_cellEvent _ _)]
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm, inter_comm] using hGrid U hU
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((measure_mono_ae hdom).trans hbound)).trans_eq (ENNReal.toReal_ofReal hε)

end

end ABG5
