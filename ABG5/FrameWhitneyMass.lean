module

public import ABG5.ActualFlatFrameTail

@[expose] public section

namespace ABG5

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Sum the Whitney-site tails in the larger raw cubes and use the
raw cube tail for the smaller ones. No bound on the number of raw
cubes enters the estimate. -/
theorem frameWhitney_union_mass_le {E : Type*} [MeasurableSpace E] {I : Type*} [Countable I]
    (μ : Measure E) (root : Set E) (cube tail : I → Set E) (side : I → ℝ)
    (hCube : ∀ i, cube i ⊆ root) (hMeas : ∀ i, MeasurableSet (cube i))
    (hDis : Pairwise (fun i j => Disjoint (cube i) (cube j)))
    (hTail : ∀ i, tail i ⊆ cube i) {u t γ C : ℝ}
    (hu : 0 < u) (ht : 0 < t) (hγ : 0 ≤ γ) (hC : 0 ≤ C)
    (hLocal : ∀ i, t < side i → μ (tail i) ≤ ENNReal.ofReal (C*(u/side i)^γ) * μ (cube i)) :
    μ (⋃ i, tail i) ≤
      μ (⋃ i : {i // side i ≤ t}, cube i.val) + ENNReal.ofReal (C*(u/t)^γ)*μ root := by
  let Small := ⋃ i : {i // side i ≤ t}, cube i.val
  let Large := ⋃ i : {i // t < side i}, tail i.val
  have hCover : (⋃ i, tail i) ⊆ Small ∪ Large := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    rcases le_or_gt (side i) t with h | h
    · exact Or.inl (mem_iUnion.mpr ⟨⟨i,h⟩, hTail i hi⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨i,h⟩, hi⟩)
  have hMass : μ Large ≤ ENNReal.ofReal (C*(u/t)^γ)*μ root := by
    calc
      _ ≤ ∑' i : {i // t < side i}, μ (tail i.val) := measure_iUnion_le _
      _ ≤ ∑' i : {i // t < side i}, ENNReal.ofReal (C*(u/t)^γ)*μ (cube i.val) := by
        apply tsum_le_tsum
        intro i
        apply (hLocal i i.property).trans
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (div_nonneg hu.le (ht.trans i.property).le)
            (div_le_div_of_nonneg_left hu.le ht i.property.le) hγ) hC)) _
      _ = ENNReal.ofReal (C*(u/t)^γ) * μ (⋃ i : {i // t < side i}, cube i.val) := by
        rw [ENNReal.tsum_mul_left, measure_iUnion (fun _ _ h => hDis (fun he => h (Subtype.ext he)))
          (fun i => hMeas i.val)]
      _ ≤ _ := mul_le_mul_right (measure_mono
        (iUnion_subset fun (i : {i // t < side i}) => hCube i.val)) _
  exact ((measure_mono hCover).trans (measure_union_le _ _)).trans (add_le_add_right hMass _)

end

end ABG5
