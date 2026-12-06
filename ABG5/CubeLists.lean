module

public import ABG5.CylinderConcentration
public import ABG5.ExitGrid

@[expose] public section
namespace ABG5
open Set Harmonic MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology

private theorem floor_distance {s x y : ℝ} (hs : 0 < s)
    (h : ⌊x/s⌋ = ⌊y/s⌋) : dist x y < s := by
  have hx := Int.floor_le (x/s)
  have hy := Int.floor_le (y/s)
  have hx' := Int.lt_floor_add_one (x/s)
  have hy' := Int.lt_floor_add_one (y/s)
  rw [h] at hx hx'
  rw [Real.dist_eq, abs_lt]
  constructor
  · have hh : y/s-x/s < 1 := by linarith
    rw [← sub_div,div_lt_one hs] at hh
    linarith
  · have hh : x/s-y/s < 1 := by linarith
    rwa [← sub_div,div_lt_one hs] at hh

/-- Equality of half-open Euclidean cube codes bounds the diameter in
the Euclidean norm, including when points lie on grid faces. -/
theorem cube_diameter {n : ℕ} {s : ℝ} (hs : 0 < s) (x y : Ambient n)
    (h : cell s x.ofLp = cell s y.ofLp) : dist x y < (n+1 : ℝ)*s := by
  have hi (i : Fin n) : dist (x i) (y i) < s := floor_distance hs (congrFun h i)
  have hsq : dist x y ^ 2 ≤ (n:ℝ)*s^2 := by
    rw [EuclideanSpace.dist_sq_eq]
    calc
      _ ≤ ∑ _i : Fin n, s^2 := Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ dist_nonneg (hi i).le _
      _ = _ := by simp
  have hg : (n : ℝ)*s^2 < ((n+1 : ℝ)*s)^2 := by
    have hfac : (n : ℝ) < (n+1 : ℝ)^2 := by nlinarith [sq_nonneg (n:ℝ)]
    simpa [mul_pow] using mul_lt_mul_of_pos_right hfac (sq_pos_of_pos hs)
  nlinarith [dist_nonneg (x:=x) (y:=y), mul_pos (show 0 < (n+1:ℝ) by positivity) hs]

/-- The actual Cartesian comparison law with G26's ordinary grid labels
and its explicit Euclidean diameter. -/
theorem actual_product_cube_lists {n : ℕ} {D : Set (Ambient n)}
    (hD : IsOpen D) (p : Ambient (n+1)) (hp : dropLast p ∈ D)
    {d : ℝ≥0} (hd : ∀ᵐ x ∂harmonicMeasure D (dropLast p),
      Tendsto (localDimensionQuotient (harmonicMeasure D (dropLast p)) x) (𝓝[>] 0) (𝓝 (d:ℝ)))
    (a b : ℝ) {q : ℝ≥0} (hq : (q:ℝ) < (d:ℝ)+1) (s : ℕ → ℝ)
    (hs : ∀ j, 0 < s j) (hlim : Tendsto s atTop (𝓝 0)) (k : ℕ → ℕ)
    (hk : Tendsto (fun j => (k j : ENNReal)*(ENNReal.ofReal ((n+2 : ℝ)*s j))^(q:ℝ)) atTop (𝓝 0))
    {ε : ENNReal} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ S : Finset (Grid (n+1)), S.card ≤ k j →
      harmonicMeasure (dropLast ⁻¹' D) p
        (cellEvent (s j) S ∩ {x | x.ofLp (Fin.last n) ∈ Ioo a b}) < ε := by
  let join : Ambient n × ℝ → Ambient (n+1) := fun z => WithLp.toLp 2 (Fin.snoc z.1.ofLp z.2)
  have dec (x : Ambient (n+1)) : join (splitPoint x) = x := by
    apply WithLp.ofLp_injective 2
    funext i
    exact Fin.lastCases (by simp [join,splitPoint]) (fun i => by simp [join,splitPoint,dropLast]) i
  let code := fun j (z : Ambient n × ℝ) => cell (s j) (join z).ofLp
  have hc : ∀ j x y, code j x = code j y → dist y x < (n+2 : ℝ)*s j := by
    intro j x y h
    have hcoord (i : Fin (n+1)) : dist ((join y) i) ((join x) i) < s j :=
      floor_distance (hs j) (congrFun h.symm i)
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · apply lt_trans (cube_diameter (hs j) y.1 x.1 ?_)
      · exact mul_lt_mul_of_pos_right (by linarith) (hs j)
      · funext i
        simpa [code,join,cell] using congrFun h.symm i.castSucc
    · have hh := hcoord (Fin.last n)
      simp [join] at hh
      exact hh.trans_le (le_mul_of_one_le_left (hs j).le (by have : 0 ≤ (n:ℝ) := Nat.cast_nonneg _; linarith))
  have hj : Measurable join := by
    apply (PiLp.continuous_toLp 2 _).measurable.comp
    apply Measurable.of_eval
    intro i
    exact Fin.lastCases (by simpa using (measurable_snd : Measurable (Prod.snd : Ambient n × ℝ → ℝ)))
      (fun l => by
        simp only [Fin.snoc_castSucc]
        exact (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) l).measurable.comp
          (measurable_fst : Measurable (Prod.fst : Ambient n × ℝ → Ambient n))) i
  have hr : Tendsto (fun j => (n+2 : ℝ)*s j) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using hlim.const_mul (n+2:ℝ), .of_forall fun j => ?_⟩
    exact mul_pos (by positivity) (hs j)
  have hl := actual_product_small_lists_open hD p hp hd a b hq _ hr code k hc
    (fun j S => (measurable_cellEvent (s j) S).preimage hj) hk hε
  filter_upwards [hl] with j h S hS
  have hh := h S hS
  simp only [code,dec] at hh
  change harmonicMeasure _ _ {v | cell (s j) v.ofLp ∈ S ∧ (splitPoint v).2 ∈ Ioo a b} < ε
  exact hh

end ABG5
