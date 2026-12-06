module

public import ABG5.ProductDimension
public import ABG5.SectorSection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section
namespace ABG5
open Harmonic MeasureTheory Metric Set
open scoped ENNReal NNReal

/-- Lift a full carrier through a Lipschitz chart with one bounded real
parameter. Only the projected null class is required. -/
theorem upperHausdorffDimension_le_of_interval_lift {X Y : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y}
    {W : Set Y} (hW : MeasurableSet W) {project : Y → X} (hp : Measurable project)
    (hproj : (ν.restrict W).map project ≪ μ) {a b : ℝ}
    {chart : X × ℝ → Y} {C : Set (X × ℝ)} {K : ℝ≥0} (hchart : LipschitzOnWith K chart C)
    (hcover : ∀ y ∈ W, ∃ t ∈ Ioo a b, (project y, t) ∈ C ∧ chart (project y, t) = y) :
    upperHausdorffDimension (ν.restrict W) ≤ upperHausdorffDimension μ + 1 := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  have h1 : (1 : ℝ≥0∞) ≤ c :=
    le_of_lt ((le_add_self : 1 ≤ upperHausdorffDimension μ + 1).trans_lt hc)
  have hsub : upperHausdorffDimension μ < c - 1 := by
    rw [← ENNReal.add_lt_add_iff_right ENNReal.one_ne_top, tsub_add_cancel_of_le h1]
    exact hc
  obtain ⟨d, hd, hdc⟩ := exists_between hsub
  have hdTop : d ≠ ⊤ := ne_top_of_lt hdc
  have hd' : upperHausdorffDimension μ < (d.toNNReal : ℝ≥0∞) := by
    rwa [ENNReal.coe_toNNReal hdTop]
  obtain ⟨A, hA, hfull, hdim⟩ := exists_full_carrier_prod_interval_of_dim_lt μ a b hd'
  have hnull := hproj hfull
  rw [Measure.map_apply hp hA.compl] at hnull
  have hApre : ∀ᵐ y ∂ν.restrict W, y ∈ project ⁻¹' A :=
    mem_ae_iff.mpr (show ν.restrict W ((project ⁻¹' A)ᶜ) = 0 by
      rwa [← preimage_compl])
  let B := W ∩ project ⁻¹' A
  have hB : MeasurableSet B := hW.inter (hp hA)
  have hBfull : ν.restrict W Bᶜ = 0 := by
    apply mem_ae_iff.mp
    exact (ae_restrict_mem hW).and hApre
  have himage : B ⊆ chart '' ((A ×ˢ Ioo a b) ∩ C) := by
    intro y hy
    obtain ⟨t, ht, htC, hyt⟩ := hcover y hy.1
    exact ⟨(project y, t), ⟨⟨hy.2, ht⟩, htC⟩, hyt⟩
  calc
    upperHausdorffDimension (ν.restrict W) ≤ dimH B :=
      upperHausdorffDimension_le_dimH hB hBfull
    _ ≤ dimH (chart '' ((A ×ˢ Ioo a b) ∩ C)) := dimH_mono himage
    _ ≤ dimH ((A ×ˢ Ioo a b) ∩ C) :=
      (hchart.mono inter_subset_right).dimH_image_le
    _ ≤ dimH (A ×ˢ Ioo a b) := dimH_mono inter_subset_left
    _ ≤ ((d.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) := hdim
    _ ≤ c := by
      rw [ENNReal.coe_add, ENNReal.coe_toNNReal hdTop, ENNReal.coe_one]
      have hdAdd := ENNReal.add_lt_add_right ENNReal.one_ne_top hdc
      rw [tsub_add_cancel_of_le h1] at hdAdd
      exact hdAdd.le

/-- The polar chart for the meridional projection in the positive
radial half-plane. -/
noncomputable def sectorChart {Z : Type*} (R : ℝ) (u : (ℝ × Z) × ℝ) :
    (ℝ × Z) × ℝ :=
  (((u.1.1 + R) * Real.cos u.2 - R, u.1.2), (u.1.1 + R) * Real.sin u.2)

theorem sectorChart_meridional {Z : Type*} {R : ℝ} (v : (ℝ × Z) × ℝ)
    (hv : 0 < v.1.1 + R) :
    sectorChart R (meridional R v, Real.arctan (v.2 / (v.1.1 + R))) = v := by
  let x := v.1.1 + R
  have hx : 0 < x := hv
  have hs : 0 < Real.sqrt (1 + (v.2 / x)^2) := Real.sqrt_pos.2 (by positivity)
  have hscale : Real.sqrt (x^2 + v.2^2) = x * Real.sqrt (1 + (v.2 / x)^2) := by
    calc
      _ = Real.sqrt (x^2 * (1 + (v.2 / x)^2)) := by
        congr 1
        field_simp [hx.ne']
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]
  dsimp [sectorChart, meridional]
  rw [Real.cos_arctan, Real.sin_arctan]
  change (((Real.sqrt (x^2 + v.2^2) - R + R) * (1 / Real.sqrt (1 + (v.2 / x)^2)) - R,
    v.1.2), (Real.sqrt (x^2 + v.2^2) - R + R) *
    (v.2 / x / Real.sqrt (1 + (v.2 / x)^2))) = v
  rw [sub_add_cancel, hscale]
  refine Prod.ext (Prod.ext ?_ rfl) ?_
  · field_simp [hs.ne']
    dsimp [x]
    ring
  · field_simp [hs.ne', hx.ne']

private theorem radial_product_dist_le {Z : Type*} [PseudoMetricSpace Z] {R : ℝ}
    (B : ℝ≥0) {g : ℝ → ℝ} (hg : LipschitzWith 1 g) (hgb : ∀ t, |g t| ≤ 1)
    (u v : (ℝ × Z) × ℝ) (hb : |v.1.1 + R| ≤ B) :
    |(u.1.1 + R) * g u.2 - (v.1.1 + R) * g v.2| ≤ (1 + (B : ℝ)) * dist u v := by
  have hx : |u.1.1 - v.1.1| ≤ dist u v := by
    rw [← Real.dist_eq, Prod.dist_eq (x := u) (y := v),
      Prod.dist_eq (x := u.1) (y := v.1)]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have ht : |g u.2 - g v.2| ≤ dist u v := by
    rw [← Real.dist_eq, Prod.dist_eq (x := u) (y := v)]
    exact (by simpa using hg.dist_le_mul u.2 v.2 : dist (g u.2) (g v.2) ≤
      dist u.2 v.2).trans (le_max_right _ _)
  calc
    _ = |(u.1.1 - v.1.1) * g u.2 + (v.1.1 + R) * (g u.2 - g v.2)| := by ring_nf
    _ ≤ |u.1.1 - v.1.1| * |g u.2| + |v.1.1 + R| * |g u.2 - g v.2| := by
      simpa only [abs_mul] using abs_add_le ((u.1.1 - v.1.1) * g u.2)
        ((v.1.1 + R) * (g u.2 - g v.2))
    _ ≤ dist u v * 1 + (B : ℝ) * dist u v :=
      add_le_add (mul_le_mul hx (hgb _) (abs_nonneg _) (by norm_num))
        (mul_le_mul hb ht (abs_nonneg _) B.2)
    _ = _ := by ring

theorem sectorChart_lipschitzOn {Z : Type*} [PseudoMetricSpace Z] (R : ℝ) (B : ℝ≥0) :
    LipschitzOnWith (1 + B) (sectorChart (Z := Z) R) {u | |u.1.1 + R| ≤ B} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro u _ v hv
  have hb : |v.1.1 + R| ≤ B := hv
  have hcos := radial_product_dist_le B Real.lipschitzWith_cos Real.abs_cos_le_one u v hb
  have hsin := radial_product_dist_le B Real.lipschitzWith_sin Real.abs_sin_le_one u v hb
  have hz : dist u.1.2 v.1.2 ≤ dist u v := by
    rw [Prod.dist_eq (x := u) (y := v), Prod.dist_eq (x := u.1) (y := v.1)]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hz' : dist u.1.2 v.1.2 ≤ (1 + (B : ℝ)) * dist u v := by
    have hK : (1 : ℝ) ≤ 1 + (B : ℝ) := le_add_of_nonneg_right B.coe_nonneg
    exact hz.trans (le_mul_of_one_le_left dist_nonneg hK)
  simpa only [sectorChart, Prod.dist_eq, max_le_iff, NNReal.coe_add, NNReal.coe_one, Real.dist_eq,
    sub_sub_sub_cancel_right] using And.intro (And.intro hcos hz') hsin

/-- The lateral score bound from a meridional exit law. Deriving the projected
absolute continuity from radial Brownian motion is a separate path-law step. -/
theorem lateral_dimension_le {Z : Type*}
    [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    {μ : Measure (ℝ × Z)} [IsFiniteMeasure μ] {ν : Measure ((ℝ × Z) × ℝ)}
    {W : Set ((ℝ × Z) × ℝ)} (hW : MeasurableSet W) {R : ℝ} {B : ℝ≥0}
    (hpos : ∀ v ∈ W, 0 < v.1.1 + R)
    (hrad : ∀ v ∈ W, Real.sqrt ((v.1.1 + R)^2 + v.2^2) ≤ B)
    (hproj : (ν.restrict W).map (meridional R) ≪ μ) :
    upperHausdorffDimension (ν.restrict W) ≤ upperHausdorffDimension μ + 1 := by
  apply upperHausdorffDimension_le_of_interval_lift hW
    (continuous_meridional R).measurable hproj (a := -(Real.pi / 2)) (b := Real.pi / 2)
    (sectorChart_lipschitzOn R B)
  intro v hv
  refine ⟨Real.arctan (v.2 / (v.1.1 + R)), ⟨Real.neg_pi_div_two_lt_arctan _,
    Real.arctan_lt_pi_div_two _⟩, ?_, sectorChart_meridional v (hpos v hv)⟩
  change |Real.sqrt ((v.1.1 + R)^2 + v.2^2) - R + R| ≤ B
  rw [sub_add_cancel, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact hrad v hv

/-- The same lateral bound in the Euclidean coordinates of the original
Brownian measure. The projection applies the meridional map and returns
to the old ambient space. -/
theorem euclidean_lateral_dimension_le {n : ℕ}
    (base : Ambient (n + 1) ≃L[ℝ] ℝ × Ambient n)
    {μ : Measure (Ambient (n + 1))} [IsFiniteMeasure μ]
    {ν : Measure (Ambient ((n + 1) + 1))} {W : Set (Ambient ((n + 1) + 1))}
    (hW : MeasurableSet W) {R : ℝ} {B : ℝ≥0}
    (hpos : ∀ v ∈ W, 0 < (sectorCoordinates base v).1.1 + R)
    (hrad : ∀ v ∈ W, Real.sqrt
      (((sectorCoordinates base v).1.1 + R)^2 + (sectorCoordinates base v).2^2) ≤ B)
    (hproj : (ν.restrict W).map (base.symm ∘ meridional R ∘ sectorCoordinates base) ≪ μ) :
    upperHausdorffDimension (ν.restrict W) ≤ upperHausdorffDimension μ + 1 := by
  let e := sectorCoordinates base
  let encode : Ambient (n + 1) × ℝ → (ℝ × Ambient n) × ℝ := fun u => (base u.1, u.2)
  let P : Set ((ℝ × Ambient n) × ℝ) := {u | |u.1.1 + R| ≤ B}
  have he : LipschitzWith _ encode :=
    (base.toContinuousLinearMap.lipschitzWith.comp LipschitzWith.prod_fst).prodMk
    LipschitzWith.prod_snd
  have hc := (sectorChart_lipschitzOn (Z := Ambient n) R B).comp he.lipschitzOnWith
    (show MapsTo encode (encode ⁻¹' P) P from fun _ h => h)
  have hPr : Measurable (base.symm ∘ meridional R ∘ e) :=
    (base.symm.continuous.comp ((continuous_meridional R).comp e.continuous)).measurable
  refine upperHausdorffDimension_le_of_interval_lift hW hPr hproj
    (a := -(Real.pi / 2)) (b := Real.pi / 2)
    (e.symm.toContinuousLinearMap.lipschitzWith.comp_lipschitzOnWith hc) ?_
  intro v hv
  let θ := Real.arctan ((e v).2 / ((e v).1.1 + R))
  refine ⟨θ, ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩, ?_, ?_⟩
  · change |(base (base.symm (meridional R (e v)))).1 + R| ≤ B
    rw [base.apply_symm_apply]
    change |Real.sqrt (((e v).1.1 + R)^2 + (e v).2^2) - R + R| ≤ B
    rw [sub_add_cancel, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hrad v hv
  · change e.symm (sectorChart R (base (base.symm (meridional R (e v))), θ)) = v
    rw [base.apply_symm_apply, sectorChart_meridional (e v) (hpos v hv), e.symm_apply_apply]

end ABG5
