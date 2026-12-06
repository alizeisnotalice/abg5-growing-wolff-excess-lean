module

public import ABG5.HighSeedRootAgeDecay

/-! Stationary first-letter entropy from measured collective ages. -/

@[expose] public section

namespace ABG5.HighSeedReference

open Harmonic MeasureTheory Metric Set Filter
open scoped ENNReal NNReal

noncomputable section

variable {I : Type*} [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]

/-- A geometric collective age tail and an exponential count of the
physical labels give finite stationary first-letter entropy. -/
theorem stationary_entropy_of_octal_age_count
    (root ν : Measure (ℕ → I)) [IsProbabilityMeasure root] [IsProbabilityMeasure ν]
    (age : I → ℕ) (hstat : MeasurePreserving (addressShift 1) ν ν)
    {C a A γ B R : ℝ} (hC : 0 < C) (ha : 0 < a) (hA : 0 < A) (hγ : 0 < γ) (hR : 0 ≤ R)
    (hPower : AddressPowerComparison ν root C a)
    (hTail : ∀ j, root.real {w | j < age (w 0)} ≤ A*(8:ℝ)^(-γ*(j:ℝ)))
    (hCount : ∀ j, {i | age i ≤ j}.Finite ∧ (({i | age i ≤ j}).ncard : ℝ) ≤ B*R^j) :
    Summable (fun i => Real.negMulLog (ν.real {w | w 0 = i})) := by
  classical
  let ρ := (8:ℝ)^(-(γ*a))
  have hρ : 0 < ρ := Real.rpow_pos_of_pos (by norm_num) _
  have hρ₁ : ρ < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr (mul_pos hγ ha))
  let Q := max 1 ((C*A^a)/ρ)
  have hQ : C*A^a ≤ Q*ρ := (div_le_iff₀ hρ).mp (le_max_right _ _)
  have hCollective (j : ℕ) : ν.real {w | j ≤ age (w 0)} ≤ Q*ρ^j := by
    cases j with
    | zero => simpa only [pow_zero,mul_one] using (measureReal_le_one.trans (le_max_left _ _) :
        ν.real {w | 0 ≤ age (w 0)} ≤ Q)
    | succ k =>
      let E : Set (ℕ → I) := {w | k < age (w 0)}
      have hE : MeasurableSet E := (measurable_pi_apply (X := fun _ : ℕ => I) 0)
        ((Set.to_countable {i : I | k < age i}).measurableSet)
      have he : {w : ℕ → I | k+1 ≤ age (w 0)} = E := by
        ext w
        exact Nat.succ_le_iff
      rw [he]
      have hDom := (addressLaw_powerBounds _ _ hPower).2 E hE
      calc
        _ ≤ C*(root.real E)^a := hDom
        _ ≤ C*(A*(8:ℝ)^(-γ*(k:ℝ)))^a :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow measureReal_nonneg (hTail k) ha.le) hC.le
        _ = (C*A^a)*ρ^k := by
          rw [Real.mul_rpow hA.le (Real.rpow_nonneg (by norm_num) _),
            ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 8),← mul_assoc]
          dsimp [ρ]
          rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 8)]
          congr 2
          ring
        _ ≤ Q*ρ^(k+1) := by
          rw [pow_succ]
          calc
            _ ≤ (Q*ρ)*ρ^k := mul_le_mul_of_nonneg_right hQ (pow_nonneg hρ.le k)
            _ = _ := by ring
  let s (j : ℕ) := (hCount j).1.toFinset
  have hCard (j : ℕ) : ((s j).card : ℝ) ≤ B*R^j := by
    simpa only [s, Set.ncard_eq_toFinset_card _ (hCount j).1] using (hCount j).2
  have hZero (j : ℕ) (i : I) (hi : age i ≤ j) (hn : i ∉ s j) :
      ν.real {w | w 0 = i} = 0 := by
    exact (hn ((hCount j).1.mem_toFinset.mpr hi)).elim
  have hEnt := continuous_addressBlockEntropy_of_firstLetter_bins (X := Unit)
    (fun _ => ν) (fun _ => inferInstance) (fun _ => hstat) (fun _ => age)
    s (fun _ => s) hρ.le hρ₁ hR
    (fun _ j i hi => hZero j i hi.le) (fun _ => hZero)
    (fun _ => hCollective) (fun _ => hCard)
    1 (fun _ => continuous_const)
  exact summable_addressMarginalEntropy_of_block_one ν (hEnt.1 ())

/-- The old root cutoff level and the octadic physical pitch describe
the same ordered family of sides. -/
theorem initial_octadic_clock (m q j : ℕ) :
    terminalBlockSide ((8:ℝ)^q)⁻¹ (m+j) = resetOctadicSide (m+q+j) := by
  simp only [terminalBlockSide,resetOctadicSide,pow_add,inv_pow]
  ring

/-- Properly marked physical apertures have an exponential bound on
the number of labels through a given relative age. -/
theorem initial_terminal_age_count {C : Type*} {chart : C → TiltedTerminalChart 2}
    {A b : ℝ} {minLevel : ℕ} (hb : 0 < b)
    (hIn : ∀ s : TiltedTerminalSite chart (sweepUnitBase 2) (IsometryEquiv.refl _) A minLevel,
      s.support b ⊆ initialRootAperture)
    (hDis : Pairwise fun s t : TiltedTerminalSite chart (sweepUnitBase 2) (IsometryEquiv.refl _) A minLevel =>
      Disjoint (s.support b) (t.support b)) :
    ∃ B : ℝ, ∀ j,
      let S := TiltedTerminalSite chart (sweepUnitBase 2) (IsometryEquiv.refl _) A minLevel
      let E := {i : S | i.1.2.1-minLevel ≤ j}
      E.Finite ∧ (E.ncard:ℝ) ≤ B*(8^3:ℝ)^j := by
  let κ := min (1:ℝ) b/4
  refine ⟨(5:ℝ)^3 / (resetOctadicSide minLevel*κ)^3,?_⟩
  intro j S E
  let u := resetOctadicSide (minLevel+j)
  let H := {i : S | u ≤ i.width}
  have hFit : E ⊆ H := by
    intro i hi
    have hLe : i.1.2.1 ≤ minLevel+j := by
      have hj : i.1.2.1-minLevel ≤ j := hi
      omega
    have hPow : Antitone resetOctadicSide := by
      intro s t ht
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
      change (8:ℝ)⁻¹^(s+k) ≤ (8:ℝ)⁻¹^s
      rw [pow_add]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    exact hPow hLe
  obtain ⟨hFin,hCard⟩ := TiltedTerminalSite.uniform_width_count (chart := chart)
    (Q := sweepUnitBase 2) (parent := IsometryEquiv.refl _) (A := A) (minLevel := minLevel)
    (by decide : 0 < 2) hb (by norm_num : (0:ℝ) < 5) (resetOctadicSide_pos (minLevel+j))
    (0 : Ambient 3) (fun i => (hIn i).trans initialRootAperture_bounded) hDis
  refine ⟨hFin.subset hFit,?_⟩
  have hNum : (E.ncard:ℝ) ≤ (H.ncard:ℝ) := by
    exact_mod_cast Set.ncard_le_ncard hFit hFin
  have hBound := hNum.trans hCard
  change (E.ncard:ℝ) ≤ (5:ℝ)^3 / (u*κ)^3 at hBound
  have hu : u*κ = (resetOctadicSide minLevel*κ)*((8:ℝ)⁻¹)^j := by
    simp only [u,resetOctadicSide,pow_add]
    ring
  have hv : (((8:ℝ)⁻¹)^j)^3 = ((8^3:ℝ)^j)⁻¹ := by
    rw [← inv_pow,← pow_mul, Nat.mul_comm j 3,pow_mul,inv_pow]
  rwa [hu,mul_pow,hv,div_mul_eq_div_div,div_inv_eq_mul] at hBound

end

end ABG5.HighSeedReference
