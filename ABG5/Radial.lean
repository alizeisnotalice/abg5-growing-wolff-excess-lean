module

public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace ABG5
open Set MeasureTheory
open scoped symmDiff BigOperators

/-- The elementary bound on the Jacobian of the angular substitution in the
central portion of the radial Gaussian integral. -/
theorem angular_jacobian {x : ℝ} (hx : 0 ≤ x) (hh : x ≤ 1/2) :
    1 / Real.sqrt (1-x) ≤ 1+x := by
  have h : 0 < 1-x := by linarith
  have hroot := Real.sqrt_pos.mpr h
  apply (div_le_iff₀ hroot).mpr
  have hs := Real.sq_sqrt h.le
  have hmid : 0 ≤ x*(1-x-x^2) := by
    apply mul_nonneg hx
    nlinarith [mul_nonneg hx (sub_nonneg.mpr hh)]
  have hsq : 1 ≤ ((1+x)*Real.sqrt (1-x))^2 := by
    rw [mul_pow, hs]
    nlinarith
  have hnn := mul_nonneg (show 0 ≤ 1+x by linarith) hroot.le
  nlinarith

/-- Explicit angular tail bound, using just the quadratic Taylor lower bound
for the exponential and the elementary upper bound on pi. -/
theorem angular_tail {z : ℝ} (hz : 1 ≤ z) :
    Real.sqrt (2*Real.pi*z) * Real.exp (-z) ≤ 6/z := by
  have hz₀ : 0 < z := by linarith
  have hπ : Real.pi < 4 := Real.pi_lt_four
  have hroot : Real.sqrt (2*Real.pi*z) ≤ 3*z := by
    have hs := Real.sq_sqrt (show 0 ≤ 2*Real.pi*z by positivity)
    have hp : 2*Real.pi*z ≤ 8*z := by nlinarith [mul_nonneg (sub_nonneg.mpr hπ.le) hz₀.le]
    have hsq : 2*Real.pi*z ≤ (3*z)^2 := by nlinarith [mul_nonneg hz₀.le (sub_nonneg.mpr hz)]
    nlinarith [Real.sqrt_nonneg (2*Real.pi*z)]
  rw [Real.exp_neg, ← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos z)).mpr
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hz₀).mpr
  have he := Real.quadratic_le_exp_of_nonneg hz₀.le
  have ht := mul_le_mul_of_nonneg_right hroot hz₀.le
  nlinarith

theorem angular_factor {z J : ℝ} (hz : 1 ≤ z)
    (hJ : J ≤ 1 + 1/(4*z) + Real.sqrt (2*Real.pi*z)*Real.exp (-z)) :
    J ≤ Real.exp (7/z) := by
  have hz₀ : 0 < z := by linarith
  have ht := angular_tail hz
  have hdiv : 1/(4*z) + 6/z ≤ 7/z := by
    field_simp
    linarith
  linarith [Real.add_one_le_exp (7/z)]

/-- Telescope one-step likelihood bounds. The endpoint factor occurs once,
even when the number of dyadic observations increases without bound. -/
theorem skeleton_likelihood (h rate weight : ℕ → ℝ)
    (hh : ∀ j, 0 < h j) (hw : ∀ j, 0 ≤ weight j)
    (hstep : ∀ j, weight j ≤ h (j+1)/h j * Real.exp (rate j)) (n : ℕ) :
    ∏ j ∈ Finset.range n, weight j ≤
      h n / h 0 * Real.exp (∑ j ∈ Finset.range n, rate j) := by
  induction n with
  | zero => simp [(hh 0).ne']
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ, Real.exp_add]
    calc
      _ ≤ (h n / h 0 * Real.exp (∑ j ∈ Finset.range n, rate j)) *
          (h (n+1)/h n * Real.exp (rate n)) :=
        mul_le_mul ih (hstep n) (hw n) (by positivity [hh n, hh 0])
      _ = _ := by field_simp [(hh n).ne', (hh 0).ne']

/-- Domination on a generating algebra passes to all Borel events for finite
measures. Taking ν = K times the comparison law gives the cylinder argument. -/
theorem dominated_of_generating_ring {Ω : Type*} [m : MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {A : Set (Set Ω)} (hr : IsSetRing A) (hΩ : univ ∈ A)
    (hg : m = MeasurableSpace.generateFrom A) (hd : ∀ s ∈ A, μ s ≤ ν s) :
    μ ≤ ν := by
  apply Measure.le_iff.mpr
  intro s hs
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hcov : ∃ D : Set (Set Ω), D.Countable ∧ D ⊆ A ∧ (μ+ν) (⋃₀ D)ᶜ = 0 :=
    ⟨{univ}, Set.countable_singleton _, by simpa using hΩ, by simp⟩
  obtain ⟨t, ht, herr⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (μ := μ+ν) hr hcov hg hs (show 0 < (ε:ENNReal) by exact_mod_cast hε)
  have hst : s ⊆ t ∪ (t ∆ s) := by intro x hx; by_cases h : x ∈ t <;> simp_all [symmDiff_def]
  have hts : t ⊆ s ∪ (t ∆ s) := by intro x hx; by_cases h : x ∈ s <;> simp_all [symmDiff_def]
  have h₁ := (measure_mono (μ := μ) hst).trans (measure_union_le _ _)
  have h₂ := (measure_mono (μ := ν) hts).trans (measure_union_le _ _)
  calc
    μ s ≤ (ν s + ν (t ∆ s)) + μ (t ∆ s) := h₁.trans
      (add_le_add_left ((hd t ht).trans h₂) _)
    _ = ν s + (μ+ν) (t ∆ s) := by rw [add_apply]; ac_rfl
    _ ≤ _ := add_le_add_right herr.le _

end ABG5
