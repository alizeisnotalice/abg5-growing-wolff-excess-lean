module

public import ABG5.TiltedTerminalCoverage

/-!
# Metric address cells from open word apertures

The planar measure is supported on the frontier, but the metric cells
can be the open apertures themselves. This lets a positive geometric
gap give an ambient inner ball while preserving the cylinder masses.
-/

@[expose] public section

namespace ABG5

open Filter Harmonic MeasureTheory Metric Set
open scoped ENNReal Topology BigOperators

noncomputable section

namespace ResetMotion

variable {d : ℕ} {X I : Type*} [TopologicalSpace X] (G : ResetMotion d X I)

/-- The open aperture cells give the same address partition on the
almost-everywhere covered boundary and have an ambient diameter bound. -/
def nestedWordApertureCells (t : X) {R : Set (Ambient d)} (hR : IsOpen R) {D : ℝ}
    (hD : 0 ≤ D) (hDiameter : ∀ x ∈ R, ∀ y ∈ R, dist x y ≤ D)
    (hChild : ∀ i, 0 < G.ratio t i → G.wordMap t [i] '' R ⊆ R)
    (hSiblings : ∀ i j, i ≠ j → 0 < G.ratio t i → 0 < G.ratio t j →
      Disjoint (G.wordMap t [i] '' R) (G.wordMap t [j] '' R))
    {μ : Measure (Ambient d)}
    (hCover : ∀ n, ∀ᵐ z ∂μ, ∃ w : Fin n → I, z ∈ G.wordBoundaryCell t R (List.ofFn w)) :
    NestedAddressCells I (Ambient d) μ where
  cell n w := G.wordAperture t R (List.ofFn w)
  measurable_cell n w := (G.isOpen_wordAperture t hR (List.ofFn w)).measurableSet
  disjoint_cells n := by
    intro v w hvw
    change Disjoint (G.wordAperture t R (List.ofFn v)) (G.wordAperture t R (List.ofFn w))
    by_cases hv : 0 < G.siteWidth t (List.ofFn v)
    · by_cases hw : 0 < G.siteWidth t (List.ofFn w)
      · have hPre : ¬ StrictResetPrefix (List.ofFn v) (List.ofFn w) := by
          rintro ⟨u, hu, he⟩
          have hLen := congrArg List.length he
          simp only [List.length_append, List.length_ofFn] at hLen
          exact hu (List.length_eq_zero_iff.1 (by omega))
        have hDesc : ¬ ∃ u, List.ofFn v = List.ofFn w ++ u := by
          rintro ⟨u, he⟩
          have hLen := congrArg List.length he
          simp only [List.length_append, List.length_ofFn] at hLen
          have hu : u = [] := List.length_eq_zero_iff.1 (by omega)
          exact hvw (List.ofFn_injective (by simpa only [hu, List.append_nil] using he))
        simpa only [wordAperture, hv, hw, ite_true] using
          G.disjoint_wordApertures_of_unrelated t R hChild hSiblings (List.ofFn v)
            (List.ofFn w) hv hw hPre hDesc
      · simp [wordAperture, hw]
    · simp [wordAperture, hv]
  nested := by
    intro m n h w
    apply NestedAddressCells.nested_of_parent (fun k (u : Fin k → I) =>
      G.wordAperture t R (List.ofFn u)) _ h w
    intro k u
    rw [List.ofFn_succ', List.concat_eq_append]
    exact G.wordAperture_append_subset t R hChild _ _
  ae_cover n := (hCover n).mono fun _ ⟨w, hw⟩ => ⟨w, hw.2⟩
  diameterBound n := G.contraction ^ n * D
  diameterBound_tendsto := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one G.contraction_nonneg G.contraction_lt_one).mul_const D
  dist_le_diameterBound := by
    intro m w x y hx hy
    have hw : 0 < G.siteWidth t (List.ofFn w) := by
      by_contra hn
      simp [wordAperture, hn] at hx
    rw [wordAperture, ite_eq_left hw] at hx hy
    obtain ⟨x₀, hxp, rfl⟩ := hx
    obtain ⟨y₀, hyp, rfl⟩ := hy
    rw [G.wordMap_dist]
    exact (mul_le_mul_of_nonneg_left (hDiameter x₀ hxp y₀ hyp) hw.le).trans
      (mul_le_mul_of_nonneg_right (by simpa only [List.length_ofFn] using
        (G.siteWidth_bounds t (List.ofFn w)).2) hD)

theorem wordAperture_dist_le (t : X) {R : Set (Ambient d)} {D : ℝ}
    (hDiameter : ∀ x ∈ R, ∀ y ∈ R, dist x y ≤ D) (w : List I)
    {x y : Ambient d} (hx : x ∈ G.wordAperture t R w) (hy : y ∈ G.wordAperture t R w) :
    dist x y ≤ D * G.siteWidth t w := by
  have hw : 0 < G.siteWidth t w := by
    by_contra h
    simp [wordAperture, h] at hx
  rw [wordAperture, ite_eq_left hw] at hx hy
  obtain ⟨z₁,h₁,rfl⟩ := hx
  obtain ⟨z₂,h₂,rfl⟩ := hy
  rw [G.wordMap_dist, mul_comm D]
  exact mul_le_mul_of_nonneg_left (hDiameter _ h₁ _ h₂) hw.le

/-- A positive actual word has its exact log scale even if the label set
also contains dormant letters. -/
theorem siteWidth_eq_exp_addressLogScale (t : X) (m : ℕ) (u : ℕ → I)
    (h : 0 < G.siteWidth t (List.ofFn (addressPrefix m u))) :
    G.siteWidth t (List.ofFn (addressPrefix m u)) =
      Real.exp (-addressLogScale (G.ratio t) m u) := by
  have hProd : ∀ k, G.siteWidth t (List.ofFn (addressPrefix k u)) =
      ∏ j ∈ Finset.range k, G.ratio t (u j) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.ofFn_succ', List.concat_eq_append, G.siteWidth_append, Finset.prod_range_succ]
      simp only [addressPrefix, Fin.val_castSucc, Fin.val_last, G.siteWidth_cons,
        G.siteWidth_nil, mul_one] at ih ⊢
      exact congrArg (fun r : ℝ => r * G.ratio t (u k)) ih
  rw [hProd] at h ⊢
  have hLog : addressLogScale (G.ratio t) m u = -Real.log (∏ j ∈ Finset.range m, G.ratio t (u j)) := by
    rw [Real.log_prod (Finset.prod_ne_zero_iff.mp h.ne'), ← Finset.sum_neg_distrib]
    simp only [addressLogScale, birkhoffSum, addressLogContraction, ← addressShift_eq_iterate,
      addressShift, Nat.add_zero]
  rw [hLog, neg_neg, Real.exp_log h]

variable [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I]

omit [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I] in
/-- The metric encoder on open apertures equals almost everywhere the
rooted encoder on frontier cells. Thus replacing the cells to obtain an
ambient inner ball keeps the same marked root law and first letters. -/
theorem nestedWordApertureCells_encode_eq_frontier
    (t : X) {R : Set (Ambient d)} (hR : IsOpen R) {D : ℝ}
    (hD : 0 ≤ D) (hDiameter : ∀ x ∈ R, ∀ y ∈ R, dist x y ≤ D)
    (hChild : ∀ i, 0 < G.ratio t i → G.wordMap t [i] '' R ⊆ R)
    (hSiblings : ∀ i j, i ≠ j → 0 < G.ratio t i → 0 < G.ratio t j →
      Disjoint (G.wordMap t [i] '' R) (G.wordMap t [j] '' R))
    {μ : Measure (Ambient d)}
    (hCover : ∀ n, ∀ᵐ z ∂μ, ∃ w : Fin n → I, z ∈ G.wordBoundaryCell t R (List.ofFn w))
    (a₀ : I) :
    (G.nestedWordApertureCells t hR hD hDiameter hChild hSiblings hCover).encode a₀
      =ᵐ[μ] (G.nestedWordBoundaryCells t hR hD hDiameter hChild hSiblings hCover).encode a₀ := by
  let C := G.nestedWordApertureCells t hR hD hDiameter hChild hSiblings hCover
  let F := G.nestedWordBoundaryCells t hR hD hDiameter hChild hSiblings hCover
  change C.encode a₀ =ᵐ[μ] F.encode a₀
  filter_upwards [C.ae_covered, F.ae_covered] with z hC hF
  obtain ⟨v,hv⟩ := hF 0
  have hf : z ∈ frontier (G.fluid t) := hv.1
  funext j
  let w := addressPrefix (j+1) (C.encode a₀ z)
  have hzC : z ∈ C.cell (j+1) w :=
    (C.encode_mem_cylinder_iff_mem_cell hC a₀ w).1 rfl
  have hzF : z ∈ F.cell (j+1) w := ⟨hf,hzC⟩
  have he : addressPrefix (j+1) (F.encode a₀ z) = w :=
    (F.encode_mem_cylinder_iff_mem_cell hF a₀ w).2 hzF
  exact (congrFun he (Fin.last j)).symm

omit [Countable I] [MeasurableSingletonClass I] in
/-- The two choices of physical cells give one and the same root
probability measure on the marked address space. -/
theorem nestedWordApertureCells_addressLaw_eq_frontier
    (t : X) {R : Set (Ambient d)} (hR : IsOpen R) {D : ℝ}
    (hD : 0 ≤ D) (hDiameter : ∀ x ∈ R, ∀ y ∈ R, dist x y ≤ D)
    (hChild : ∀ i, 0 < G.ratio t i → G.wordMap t [i] '' R ⊆ R)
    (hSiblings : ∀ i j, i ≠ j → 0 < G.ratio t i → 0 < G.ratio t j →
      Disjoint (G.wordMap t [i] '' R) (G.wordMap t [j] '' R))
    {μ : Measure (Ambient d)}
    (hCover : ∀ n, ∀ᵐ z ∂μ, ∃ w : Fin n → I, z ∈ G.wordBoundaryCell t R (List.ofFn w))
    (a₀ : I) :
    (G.nestedWordApertureCells t hR hD hDiameter hChild hSiblings hCover).addressLaw a₀ =
      (G.nestedWordBoundaryCells t hR hD hDiameter hChild hSiblings hCover).addressLaw a₀ :=
  Measure.map_congr (G.nestedWordApertureCells_encode_eq_frontier
    t hR hD hDiameter hChild hSiblings hCover a₀)

/-- The relative strip bound yields the metric ball trap for actual open
word apertures. The absolute inner radius comes from the distance to
the complement of an aperture, and the outer radius from its similarity. -/
def addressBallTrap_of_open_word_gaps {μ : Measure (Ambient d)} [IsProbabilityMeasure μ]
    (t : X) {R : Set (Ambient d)} {D : ℝ} (hD : 0 ≤ D)
    (hDiameter : ∀ x ∈ R, ∀ y ∈ R, dist x y ≤ D)
    (cells : NestedAddressCells I (Ambient d) μ)
    (hCell : ∀ m (w : Fin m → I), cells.cell m w = G.wordAperture t R (List.ofFn w))
    (a₀ : I) (z₀ : Ambient d) (gap : ℕ → Ambient d → ℝ)
    (hGapMeas : ∀ m, Measurable (gap m)) (hGap : ∀ m z, 0 < gap m z ∧ gap m z ≤ 1)
    (hClear : ∀ m (w : Fin m → I) z, z ∈ cells.cell m w →
      G.siteWidth t (List.ofFn w) * gap m z ≤ infDist z (cells.cell m w)ᶜ)
    {C γ : ℝ} (hC : 1 ≤ C) (hγ : 0 < γ)
    (hStrip : ∀ m (w : Fin m → I) (a : ℝ), 0 ≤ a →
      μ ({z | gap m z < Real.exp (-a)} ∩ cells.cell m w) ≤
        ENNReal.ofReal (C * Real.exp (-γ*a)) * μ (cells.cell m w)) :
    AddressBallTrap (cells.toAddressMetricCoding a₀ z₀) (G.ratio t) := by
  have hWidth (u : ℕ → I) (m : ℕ) (hu : cells.decode z₀ u ∈ cells.cell m (addressPrefix m u)) :
      G.siteWidth t (List.ofFn (addressPrefix m u)) = Real.exp (-addressLogScale (G.ratio t) m u) := by
    apply G.siteWidth_eq_exp_addressLogScale
    rw [hCell] at hu
    by_contra hh
    simp [wordAperture, hh] at hu
  refine cells.toAddressBallTrap_of_relative_gaps a₀ z₀ (G.ratio t) gap hGapMeas hGap hD hC hγ hStrip ?_ ?_
  · filter_upwards [cells.ae_decode_mem_cell a₀ z₀] with u hu
    apply Eventually.of_forall
    intro m y hy
    rw [← hWidth u m (hu m), dist_comm y (cells.decode z₀ u)]
    have h' := hClear m (addressPrefix m u) (cells.decode z₀ u) (hu m)
    have hy' : y ∈ (cells.cell m (addressPrefix m u))ᶜ := hy
    exact h'.trans (Metric.infDist_le_dist_of_mem (x := cells.decode z₀ u) hy')
  · filter_upwards [cells.ae_decode_mem_cell a₀ z₀] with u hu
    apply Eventually.of_forall
    intro m x hx y hy
    rw [← hWidth u m (hu m)]
    exact G.wordAperture_dist_le t hDiameter (List.ofFn (addressPrefix m u))
      (by simpa only [hCell] using hx) (by simpa only [hCell] using hy)

end ResetMotion

end
end ABG5
