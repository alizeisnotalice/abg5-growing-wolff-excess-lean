module

public import ABG5.OctadicPhysicalRaise

/-! Completing the terminal code across exceptional null sets. -/

@[expose] public section

namespace ABG5

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

private theorem terminalBlockSide_drop_age {l : ℝ} (hl : 0 ≤ l) (m j : ℕ) :
    terminalBlockSide l (m+j) ≤ terminalBlockSide l m := by
  unfold terminalBlockSide
  apply mul_le_mul_of_nonneg_left _ hl
  change (8:ℝ)⁻¹^(m+j) ≤ (8:ℝ)⁻¹^m
  rw [pow_add]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

/-- Change the code on a null set to an actual age-zero label. The law
and full-depth support statement are preserved, and every short-site
event now satisfies the supplied cover pointwise. -/
theorem exists_swept_code_pointwise_recording_cover {n : ℕ} {I : Type*}
    [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
    {μ : ℕ → Measure (Harmonic.Ambient (n+1+1))} {B : Set (Harmonic.Ambient (n+1+1))}
    {L C a b : ℝ} (hL : 0 ≤ L) (S : OctadicSweptCoding I μ B L C a b)
    (zeroLabel : ℕ → I) (hZero : ∀ m, S.age m (zeroLabel m) = 0)
    (recorded : ℕ → ℕ → Set (Harmonic.Ambient (n+1+1)))
    (hMeas : ∀ m j, MeasurableSet (recorded m j))
    (hCover : ∀ m j, ∀ᵐ x ∂normalizeOn (μ m) B,
      terminalBlockSide L⁻¹ (m+S.age m (S.code m x 0)) < terminalBlockSide L⁻¹ (m+j) → x ∈ recorded m j) :
    ∃ S' : OctadicSweptCoding I μ B L C a b,
      S'.root = S.root ∧ S'.stationary = S.stationary ∧ S'.age = S.age ∧ S'.side = S.side ∧
      (∀ m, S'.code m =ᵐ[normalizeOn (μ m) B] S.code m) ∧
      ∀ m j x, terminalBlockSide L⁻¹ (m+S'.age m (S'.code m x 0)) < terminalBlockSide L⁻¹ (m+j) →
        x ∈ recorded m j := by
  classical
  let short (m j : ℕ) := {x : Harmonic.Ambient (n+1+1) |
    terminalBlockSide L⁻¹ (m+S.age m (S.code m x 0)) < terminalBlockSide L⁻¹ (m+j)}
  let good (m : ℕ) := ⋂ j, (short m j)ᶜ ∪ recorded m j
  have hShort (m j : ℕ) : MeasurableSet (short m j) := by
    apply measurableSet_lt _ measurable_const
    exact (measurable_of_countable (fun i ↦ terminalBlockSide L⁻¹ (m+S.age m i))).comp
      ((measurable_pi_apply 0).comp (S.measurable_code m))
  have hGood (m : ℕ) : MeasurableSet (good m) :=
    MeasurableSet.iInter fun j ↦ (hShort m j).compl.union (hMeas m j)
  have hAe (m : ℕ) : ∀ᵐ x ∂normalizeOn (μ m) B, x ∈ good m := by
    filter_upwards [ae_all_iff.mpr (hCover m)] with x hx
    apply mem_iInter.mpr
    intro j
    by_cases hj : x ∈ short m j
    · exact Or.inr (hx j hj)
    · exact Or.inl hj
  let repair (m : ℕ) := (good m).piecewise (S.code m) (fun _ _ ↦ zeroLabel m)
  have hEq (m : ℕ) : repair m =ᵐ[normalizeOn (μ m) B] S.code m :=
    (hAe m).mono fun x hx ↦ by simp [repair,hx]
  let S' : OctadicSweptCoding I μ B L C a b :=
    { S with
      code := repair
      measurable_code := fun m ↦ (S.measurable_code m).piecewise (hGood m) measurable_const
      root_eq := fun m ↦ (S.root_eq m).trans (Measure.map_congr (hEq m).symm)
      coded_support := fun m ↦ by
        filter_upwards [hEq m, S.coded_support m] with x hx hs
        simpa only [hx] using hs }
  refine ⟨S',rfl,rfl,rfl,rfl,hEq,?_⟩
  intro m j x h
  change terminalBlockSide L⁻¹ (m+S.age m (repair m x 0)) < terminalBlockSide L⁻¹ (m+j) at h
  by_cases hx : x ∈ good m
  · have hh := mem_iInter.mp hx j
    rw [show repair m x = S.code m x by simp [repair,hx]] at h
    exact hh.resolve_left (fun hn ↦ hn h)
  · rw [show repair m x = (fun _ ↦ zeroLabel m) by simp [repair,hx],
      hZero,Nat.add_zero] at h
    exact (h.not_ge (terminalBlockSide_drop_age (inv_nonneg.mpr hL) m j)).elim

end

end ABG5
