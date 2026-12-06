module

public import ABG5.AddressDimension
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.MetricSpace.Cauchy

@[expose] public section

namespace ABG5

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

/-- Nested physical support cells with a common diameter bound and full
measure at every depth. Empty cells are permitted. -/
structure NestedAddressCells (ι X : Type*) [MetricSpace X] [MeasurableSpace X] (μ : Measure X) where
  cell : (n : ℕ) → (Fin n → ι) → Set X
  measurable_cell : ∀ n w, MeasurableSet (cell n w)
  disjoint_cells : ∀ n, Pairwise (Disjoint on cell n)
  nested : ∀ {m n : ℕ} (h : m ≤ n) (w : Fin n → ι),
    cell n w ⊆ cell m (fun i => w (Fin.castLE h i))
  ae_cover : ∀ n, ∀ᵐ y ∂μ, ∃ w, y ∈ cell n w
  diameterBound : ℕ → ℝ
  diameterBound_tendsto : Tendsto diameterBound atTop (𝓝 0)
  dist_le_diameterBound : ∀ n w {x y}, x ∈ cell n w → y ∈ cell n w → dist x y ≤ diameterBound n

namespace NestedAddressCells

variable {ι X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X} (C : NestedAddressCells ι X μ)

omit [MetricSpace X] [MeasurableSpace X] in
/-- Containment in the immediate parent implies containment in every
ancestor, in the form required by `NestedAddressCells`. -/
theorem nested_of_parent (cell : (n : ℕ) → (Fin n → ι) → Set X)
    (hparent : ∀ n (w : Fin (n+1) → ι), cell (n+1) w ⊆ cell n (fun i => w i.castSucc))
    {m n : ℕ} (h : m ≤ n) (w : Fin n → ι) :
    cell n w ⊆ cell m (fun i => w (Fin.castLE h i)) := by
  induction n, h using Nat.le_induction with
  | base => simpa only [Fin.castLE_refl, id_eq] using Subset.rfl (s := cell m w)
  | succ n hmn ih =>
    exact (hparent n w).trans (ih (fun i => w i.castSucc))

/-- Points with a support cell at every depth. -/
def covered : Set X := {y | ∀ n, ∃ w, y ∈ C.cell n w}

theorem ae_covered : ∀ᵐ y ∂μ, y ∈ C.covered := ae_all_iff.mpr C.ae_cover

variable [Countable ι]

theorem measurableSet_covered : MeasurableSet C.covered := by
  have he : C.covered = ⋂ n : ℕ, ⋃ w : Fin n → ι, C.cell n w := by
    ext y
    simp [covered]
  rw [he]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion (C.measurable_cell n)

/-- If a measurable exceptional set occupies at most the same fraction of
every cell of a level, it occupies at most that fraction of the whole measure. -/
theorem measure_le_of_cellwise_bound (n : ℕ) (E : Set X) (hE : MeasurableSet E) (A : ℝ≥0∞)
    (hbound : ∀ w, μ (E ∩ C.cell n w) ≤ A * μ (C.cell n w)) : μ E ≤ A * μ univ := by
  have hu : (⋃ w : Fin n → ι, C.cell n w) =ᵐ[μ] (univ : Set X) := by
    filter_upwards [C.ae_cover n] with y hy
    simpa only [mem_iUnion, mem_univ, iff_true] using hy
  have hU : (⋃ w : Fin n → ι, E ∩ C.cell n w) =ᵐ[μ] E := by
    filter_upwards [C.ae_cover n] with y hy
    obtain ⟨w, hw⟩ := hy
    rw [mem_iUnion]
    exact ⟨fun ⟨_, hz⟩ => hz.1, fun hz => ⟨w, hz, hw⟩⟩
  have hd : Pairwise (Disjoint on fun w : Fin n → ι => E ∩ C.cell n w) := by
    intro w v h
    exact (C.disjoint_cells n h).mono inter_subset_right inter_subset_right
  calc
    μ E = ∑' w : Fin n → ι, μ (E ∩ C.cell n w) := by
      rw [← measure_congr hU, measure_iUnion hd fun w => hE.inter (C.measurable_cell n w)]
    _ ≤ ∑' w : Fin n → ι, A * μ (C.cell n w) := tsum_le_tsum hbound
    _ = A * μ univ := by
      rw [ENNReal.tsum_mul_left, ← measure_iUnion (C.disjoint_cells n) (C.measurable_cell n), measure_congr hu]

/-- The unique word of the covered point at depth `n`; the supplied letter
specifies a constant word on the null complement. -/
noncomputable def wordAt (a₀ : ι) (n : ℕ) (y : X) : Fin n → ι := by
  classical
  exact if h : y ∈ C.covered then (h n).choose else fun _ => a₀

omit [Countable ι] in
private theorem wordAt_mem {y : X} (hy : y ∈ C.covered) (a₀ : ι) (n : ℕ) :
    y ∈ C.cell n (C.wordAt a₀ n y) := by
  simpa only [wordAt, dite_eq_left hy] using (hy n).choose_spec

omit [Countable ι] in
private theorem word_eq_of_mem {n : ℕ} {w v : Fin n → ι} {y : X}
    (hw : y ∈ C.cell n w) (hv : y ∈ C.cell n v) : w = v := by
  by_contra hne
  exact (Set.disjoint_left.mp (C.disjoint_cells n hne)) hw hv

omit [Countable ι] in
private theorem wordAt_eq_iff_mem {y : X} (hy : y ∈ C.covered) (a₀ : ι) {n : ℕ} (w : Fin n → ι) :
    C.wordAt a₀ n y = w ↔ y ∈ C.cell n w := by
  refine ⟨fun h => h ▸ C.wordAt_mem hy a₀ n, fun h => C.word_eq_of_mem (C.wordAt_mem hy a₀ n) h⟩

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

omit [MeasurableSingletonClass ι] in
private theorem measurable_wordAt (a₀ : ι) (n : ℕ) : Measurable (C.wordAt a₀ n) := by
  classical
  refine measurable_to_countable' fun w => ?_
  have he : C.wordAt a₀ n ⁻¹' {w} =
      (C.covered ∩ C.cell n w) ∪ (if (fun _ : Fin n => a₀) = w then C.coveredᶜ else ∅) := by
    ext y
    by_cases hy : y ∈ C.covered
    · rw [mem_preimage, mem_singleton_iff, C.wordAt_eq_iff_mem hy a₀]
      by_cases h : (fun _ : Fin n => a₀) = w <;> simp [hy, h]
    · by_cases h : (fun _ : Fin n => a₀) = w <;> simp [wordAt, hy, h]
  rw [he]
  refine (C.measurableSet_covered.inter (C.measurable_cell n w)).union ?_
  split
  · exact C.measurableSet_covered.compl
  · exact MeasurableSet.empty

/-- Encode a covered point using the compatible finite words of its cells. -/
noncomputable def encode (a₀ : ι) (y : X) : ℕ → ι :=
  fun j => C.wordAt a₀ (j+1) y (Fin.last j)

omit [MeasurableSingletonClass ι] in
theorem measurable_encode (a₀ : ι) : Measurable (C.encode a₀) :=
  measurable_pi_iff.mpr fun j => (measurable_pi_apply (Fin.last j)).comp (C.measurable_wordAt a₀ (j+1))

omit [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem encode_prefix_eq_wordAt {y : X} (hy : y ∈ C.covered) (a₀ : ι) (n : ℕ) :
    addressPrefix n (C.encode a₀ y) = C.wordAt a₀ n y := by
  funext i
  have hi : i.val + 1 ≤ n := i.isLt
  have hcompat : C.wordAt a₀ (i.val+1) y = fun j => C.wordAt a₀ n y (Fin.castLE hi j) :=
    C.word_eq_of_mem (C.wordAt_mem hy a₀ _) (C.nested hi _ (C.wordAt_mem hy a₀ n))
  have he : Fin.castLE hi (Fin.last i.val) = i := Fin.ext rfl
  simpa only [addressPrefix, encode, he] using congrFun hcompat (Fin.last i.val)

omit [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem encode_mem_cylinder_iff_mem_cell {y : X} (hy : y ∈ C.covered) (a₀ : ι)
    {n : ℕ} (w : Fin n → ι) : C.encode a₀ y ∈ addressCylinder w ↔ y ∈ C.cell n w := by
  change addressPrefix n (C.encode a₀ y) = w ↔ _
  rw [C.encode_prefix_eq_wordAt hy a₀ n, C.wordAt_eq_iff_mem hy a₀ w]

/-- The address law is the pushforward of the physical measure. -/
noncomputable def addressLaw (a₀ : ι) : Measure (ℕ → ι) := μ.map (C.encode a₀)

omit [Countable ι] [MeasurableSingletonClass ι] in
/-- The default letter changes only the encoding of the null complement of
the covered set, so it has no effect on the address law. -/
theorem addressLaw_eq_of_default (a₀ a₁ : ι) : C.addressLaw a₀ = C.addressLaw a₁ := by
  apply Measure.map_congr
  filter_upwards [C.ae_covered] with y hy
  funext j
  exact congrFun (C.word_eq_of_mem (C.wordAt_mem hy a₀ (j+1)) (C.wordAt_mem hy a₁ (j+1))) (Fin.last j)

omit [MeasurableSingletonClass ι] in
theorem addressLaw_isProbabilityMeasure [IsProbabilityMeasure μ] (a₀ : ι) :
    IsProbabilityMeasure (C.addressLaw a₀) :=
  (Measure.isProbabilityMeasure_map_iff (C.measurable_encode a₀).aemeasurable).mpr inferInstance

omit [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- The physical cell is the inverse image of its cylinder up to a null set. -/
theorem ae_encode_preimage_cylinder (a₀ : ι) (n : ℕ) (w : Fin n → ι) :
    C.encode a₀ ⁻¹' addressCylinder w =ᵐ[μ] C.cell n w := by
  filter_upwards [C.ae_covered] with y hy
  exact C.encode_mem_cylinder_iff_mem_cell hy a₀ w

theorem addressLaw_cylinder_eq_cell (a₀ : ι) (n : ℕ) (w : Fin n → ι) :
    C.addressLaw a₀ (addressCylinder w) = μ (C.cell n w) := by
  rw [addressLaw, Measure.map_apply (C.measurable_encode a₀)
    (addressFiltration.le n _ (measurableSet_addressCylinder w))]
  exact measure_congr (C.ae_encode_preimage_cylinder a₀ n w)

/-- A path is valid when none of its prefix cells is empty. -/
def valid : Set (ℕ → ι) := {x | ∀ n, (C.cell n (addressPrefix n x)).Nonempty}

theorem measurableSet_valid : MeasurableSet C.valid := by
  have he : C.valid = ⋂ n : ℕ, addressPrefix n ⁻¹' {w | (C.cell n w).Nonempty} := by
    ext x
    simp [valid]
  rw [he]
  exact MeasurableSet.iInter fun n => measurable_addressPrefix n (Set.to_countable _).measurableSet

omit [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem encode_valid_of_covered {y : X} (hy : y ∈ C.covered) (a₀ : ι) :
    C.encode a₀ y ∈ C.valid := by
  intro n
  rw [C.encode_prefix_eq_wordAt hy a₀ n]
  exact ⟨y, C.wordAt_mem hy a₀ n⟩

theorem ae_valid (a₀ : ι) : ∀ᵐ x ∂C.addressLaw a₀, x ∈ C.valid := by
  exact (ae_map_iff (μ := μ) (p := fun x => x ∈ C.valid)
    (C.measurable_encode a₀).aemeasurable C.measurableSet_valid).mpr
      (C.ae_covered.mono fun _ hy => C.encode_valid_of_covered hy a₀)

private noncomputable def sampleCell (x₀ : X) (n : ℕ) (w : Fin n → ι) : X := by
  classical
  exact if h : (C.cell n w).Nonempty then h.choose else x₀

/-- Choose a point from each successive cell of a valid path. On an invalid
path the approximants are all the supplied default point. -/
@[no_expose]
noncomputable def decodeApprox (x₀ : X) (n : ℕ) (x : ℕ → ι) : X := by
  classical
  exact C.valid.piecewise (C.sampleCell x₀ n ∘ addressPrefix n) (fun _ => x₀) x

theorem measurable_decodeApprox (x₀ : X) (n : ℕ) : Measurable (C.decodeApprox x₀ n) := by
  classical
  exact ((measurable_of_countable (C.sampleCell x₀ n)).comp (measurable_addressPrefix n)).piecewise
    C.measurableSet_valid measurable_const

omit [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private theorem decodeApprox_mem {x : ℕ → ι} (hx : x ∈ C.valid) (x₀ : X) (n : ℕ) :
    C.decodeApprox x₀ n x ∈ C.cell n (addressPrefix n x) := by
  classical
  rw [decodeApprox, Set.piecewise, ite_eq_left hx, comp_apply, sampleCell, dite_eq_left (hx n)]
  exact (hx n).choose_spec

omit [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private theorem decodeApprox_mem_ancestor {x : ℕ → ι} (hx : x ∈ C.valid) (x₀ : X)
    {m n : ℕ} (h : m ≤ n) : C.decodeApprox x₀ n x ∈ C.cell m (addressPrefix m x) :=
  C.nested h _ (C.decodeApprox_mem hx x₀ n)

omit [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private theorem cauchy_decodeApprox (x₀ : X) (x : ℕ → ι) : CauchySeq (fun n => C.decodeApprox x₀ n x) := by
  classical
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  by_cases hx : x ∈ C.valid
  · obtain ⟨N, hN⟩ := (C.diameterBound_tendsto.eventually_lt_const hε).exists
    exact ⟨N, fun m hm n hn => (C.dist_le_diameterBound N _
      (C.decodeApprox_mem_ancestor hx x₀ hm) (C.decodeApprox_mem_ancestor hx x₀ hn)).trans_lt hN⟩
  · exact ⟨0, fun m _ n _ => by simpa [decodeApprox, hx] using hε⟩

variable [CompleteSpace X] [BorelSpace X]

/-- Decode every path as the limit of its cell approximants. -/
@[no_expose]
noncomputable def decode (x₀ : X) (x : ℕ → ι) : X :=
  (cauchySeq_tendsto_of_complete (C.cauchy_decodeApprox x₀ x)).choose

omit [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [BorelSpace X] in
theorem tendsto_decodeApprox (x₀ : X) (x : ℕ → ι) :
    Tendsto (fun n => C.decodeApprox x₀ n x) atTop (𝓝 (C.decode x₀ x)) :=
  (cauchySeq_tendsto_of_complete (C.cauchy_decodeApprox x₀ x)).choose_spec

theorem measurable_decode (x₀ : X) : Measurable (C.decode x₀) :=
  measurable_of_tendsto_metrizable (C.measurable_decodeApprox x₀)
    (tendsto_pi_nhds.mpr (C.tendsto_decodeApprox x₀))

omit [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [BorelSpace X] in
theorem decode_mem_closure_cell {x : ℕ → ι} (hx : x ∈ C.valid) (x₀ : X) (n : ℕ) :
    C.decode x₀ x ∈ closure (C.cell n (addressPrefix n x)) :=
  mem_closure_of_tendsto (C.tendsto_decodeApprox x₀ x)
    ((eventually_ge_atTop n).mono fun _ hm => C.decodeApprox_mem_ancestor hx x₀ hm)

omit [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [BorelSpace X] in
theorem decode_eq_default_of_invalid {x : ℕ → ι} (hx : x ∉ C.valid) (x₀ : X) :
    C.decode x₀ x = x₀ := by
  classical
  exact tendsto_nhds_unique (C.tendsto_decodeApprox x₀ x)
    (tendsto_const_nhds.congr fun _ => by simp [decodeApprox, hx])

omit [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [BorelSpace X] in
/-- The decoder recovers every physical point covered at all levels. -/
theorem decode_encode_of_covered {y : X} (hy : y ∈ C.covered) (a₀ : ι) (x₀ : X) :
    C.decode x₀ (C.encode a₀ y) = y := by
  apply tendsto_nhds_unique (C.tendsto_decodeApprox x₀ (C.encode a₀ y))
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (C.diameterBound_tendsto.eventually_lt_const hε)
  refine ⟨N, fun n hn => (C.dist_le_diameterBound n _
    (C.decodeApprox_mem (C.encode_valid_of_covered hy a₀) x₀ n) ?_).trans_lt (hN n hn)⟩
  rw [C.encode_prefix_eq_wordAt hy a₀ n]
  exact C.wordAt_mem hy a₀ n

omit [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [BorelSpace X] in
theorem ae_decode_encode (a₀ : ι) (x₀ : X) : C.decode x₀ ∘ C.encode a₀ =ᵐ[μ] id :=
  C.ae_covered.mono fun _ hy => C.decode_encode_of_covered hy a₀ x₀

theorem map_decode_addressLaw (a₀ : ι) (x₀ : X) : (C.addressLaw a₀).map (C.decode x₀) = μ := by
  rw [addressLaw, Measure.map_map (C.measurable_decode x₀) (C.measurable_encode a₀),
    Measure.map_congr (C.ae_decode_encode a₀ x₀), Measure.map_id]

/-- Decoding also pulls each physical cell back to the corresponding
address cylinder, almost everywhere for the actual address law. -/
theorem ae_decode_preimage_cell (a₀ : ι) (x₀ : X) (n : ℕ) (w : Fin n → ι) :
    C.decode x₀ ⁻¹' C.cell n w =ᵐ[C.addressLaw a₀] addressCylinder w := by
  have hCell : MeasurableSet (C.decode x₀ ⁻¹' C.cell n w) := C.measurable_decode x₀ (C.measurable_cell n w)
  have hCyl : MeasurableSet (addressCylinder w) := addressFiltration.le n _ (measurableSet_addressCylinder w)
  exact (ae_map_iff (μ := μ) (p := fun x => C.decode x₀ x ∈ C.cell n w ↔ x ∈ addressCylinder w)
    (C.measurable_encode a₀).aemeasurable (hCell.iff hCyl)).mpr (by
      filter_upwards [C.ae_covered] with y hy
      rw [C.decode_encode_of_covered hy a₀ x₀]
      exact (C.encode_mem_cylinder_iff_mem_cell hy a₀ w).symm)

/-- For almost every address, the limiting point belongs to every actual
prefix cell, even when the cells are open. -/
theorem ae_decode_mem_cell (a₀ : ι) (x₀ : X) :
    ∀ᵐ x ∂C.addressLaw a₀, ∀ n, C.decode x₀ x ∈ C.cell n (addressPrefix n x) := by
  filter_upwards [ae_all_iff.mpr fun n : ℕ => ae_all_iff.mpr fun w : Fin n → ι =>
    C.ae_decode_preimage_cell a₀ x₀ n w] with x hx
  exact fun n => (hx n (addressPrefix n x)).mpr rfl

/-- Encoding and decoding are inverse almost everywhere in the other direction
as well. -/
theorem ae_encode_decode (a₀ : ι) (x₀ : X) :
    C.encode a₀ ∘ C.decode x₀ =ᵐ[C.addressLaw a₀] id := by
  have h (j : ℕ) : ∀ᵐ x ∂C.addressLaw a₀, C.encode a₀ (C.decode x₀ x) j = x j := by
    have hf := (measurable_pi_apply j).comp ((C.measurable_encode a₀).comp (C.measurable_decode x₀))
    exact (ae_map_iff (μ := μ) (p := fun x => C.encode a₀ (C.decode x₀ x) j = x j)
      (C.measurable_encode a₀).aemeasurable (measurableSet_eq_fun hf (measurable_pi_apply j))).mpr (by
        filter_upwards [C.ae_covered] with y hy
        rw [C.decode_encode_of_covered hy a₀ x₀])
  filter_upwards [ae_all_iff.mpr h] with x hx
  exact funext hx

/-- The actual address law and decoder provide a metric coding with exactly
the given physical cells and cylinder masses. -/
noncomputable def toAddressMetricCoding (a₀ : ι) (x₀ : X) : AddressMetricCoding (C.addressLaw a₀) μ where
  point := C.decode x₀
  measurable_point := C.measurable_decode x₀
  map_point := C.map_decode_addressLaw a₀ x₀
  cell := C.cell
  cell_mass := fun n w => (C.addressLaw_cylinder_eq_cell a₀ n w).symm

include C in

/-- A probability on the covered cells provides the default letter and point
as well as the probability address law. -/
theorem exists_probability_addressMetricCoding [IsProbabilityMeasure μ] :
    ∃ root : Measure (ℕ → ι), IsProbabilityMeasure root ∧ Nonempty (AddressMetricCoding root μ) := by
  obtain ⟨y, hy⟩ := (C.ae_covered).exists
  obtain ⟨w, _⟩ := hy 1
  exact ⟨C.addressLaw (w 0), C.addressLaw_isProbabilityMeasure (w 0), ⟨C.toAddressMetricCoding (w 0) y⟩⟩

/-- Convert relative gaps and levelwise strip estimates into the two ball
containments with a summable logarithmic width error. The gap is measured on
the physical space and transported through the actual address decoder. -/
noncomputable def toAddressBallTrap_of_relative_gaps [IsProbabilityMeasure μ]
    (a₀ : ι) (x₀ : X) (side : ι → ℝ) (gap : ℕ → X → ℝ)
    (hgap_meas : ∀ n, Measurable (gap n)) (hgap : ∀ n y, 0 < gap n y ∧ gap n y ≤ 1)
    {A M γ : ℝ} (hA : 0 ≤ A) (hM : 1 ≤ M) (hγ : 0 < γ)
    (hstrip : ∀ n (w : Fin n → ι) (t : ℝ), 0 ≤ t →
      μ ({y | gap n y < Real.exp (-t)} ∩ C.cell n w) ≤
        ENNReal.ofReal (M * Real.exp (-γ * t)) * μ (C.cell n w))
    (hmargin : ∀ᵐ x ∂C.addressLaw a₀, ∀ᶠ n in atTop,
      ∀ y ∉ C.cell n (addressPrefix n x),
        Real.exp (-addressLogScale side n x) * gap n (C.decode x₀ x) ≤ dist y (C.decode x₀ x))
    (hdiam : ∀ᵐ x ∂C.addressLaw a₀, ∀ᶠ n in atTop,
      ∀ y ∈ C.cell n (addressPrefix n x), ∀ z ∈ C.cell n (addressPrefix n x),
        dist y z ≤ A * Real.exp (-addressLogScale side n x)) :
    AddressBallTrap (C.toAddressMetricCoding a₀ x₀) side := by
  let c := Real.log (A+1)
  let W (n : ℕ) (x : ℕ → ι) := c - Real.log (gap n (C.decode x₀ x))
  have hpA : 0 < A + 1 := by positivity
  have hAc : 1 ≤ A+1 := by linarith
  have hW (n : ℕ) (x : ℕ → ι) : 0 ≤ W n x := by
    apply sub_nonneg.mpr
    exact (Real.log_nonpos (hgap n _).1.le (hgap n _).2).trans (Real.log_nonneg hAc)
  let E (n : ℕ) (t : ℝ) : Set X := {y | gap n y < Real.exp (-t)}
  have hE (n : ℕ) (t : ℝ) : MeasurableSet (E n t) := measurableSet_lt (hgap_meas n) measurable_const
  have hEbound (n : ℕ) (t : ℝ) : μ (E n t) ≤ ENNReal.ofReal (M * Real.exp (-γ*t)) := by
    by_cases ht : 0 ≤ t
    · have hh := C.measure_le_of_cellwise_bound n (E n t) (hE n t)
        (ENNReal.ofReal (M * Real.exp (-γ*t))) (fun w => hstrip n w t ht)
      simpa only [measure_univ, mul_one] using hh
    · have hexp : 1 ≤ Real.exp (-γ*t) := by
        rw [← Real.exp_zero, Real.exp_le_exp]
        exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hγ.le) (le_of_lt (lt_of_not_ge ht))
      calc
        μ (E n t) ≤ 1 := prob_le_one
        _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by
          simpa only [one_mul] using mul_le_mul hM hexp zero_le_one (zero_le_one.trans hM))
  refine ⟨W, hW, ?_, ?_, ?_⟩
  · intro ε hε
    let R := Real.exp (-(γ*ε))
    have hR : ENNReal.ofReal R < 1 := by
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
      exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hγ hε))
    have hn (n : ℕ) : (C.addressLaw a₀) {x | ε * (n : ℝ) < W n x} ≤
        ENNReal.ofReal (M * Real.exp (γ*c)) * (ENNReal.ofReal R) ^ n := by
      let t := ε * (n : ℝ) - c
      have hs : {x | ε * (n : ℝ) < W n x} = C.decode x₀ ⁻¹' E n t := by
        ext x
        change ε * (n : ℝ) < c - Real.log (gap n (C.decode x₀ x)) ↔
          gap n (C.decode x₀ x) < Real.exp (-t)
        rw [← Real.log_lt_iff_lt_exp (hgap n _).1]
        dsimp [t]
        constructor <;> intro h <;> linarith
      rw [hs, ← Measure.map_apply (C.measurable_decode x₀) (hE n t), C.map_decode_addressLaw]
      refine (hEbound n t).trans_eq ?_
      have he : -γ*t = γ*c + (n : ℝ) * (-(γ*ε)) := by
        dsimp [t]
        ring
      rw [show R = Real.exp (-(γ*ε)) from rfl, ← ENNReal.ofReal_pow (Real.exp_nonneg _),
        ← ENNReal.ofReal_mul (mul_nonneg (zero_le_one.trans hM) (Real.exp_nonneg _)),
        ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add, he]
    refine (tsum_le_tsum hn).trans_lt ?_
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (tsum_geometric_lt_top.mpr hR)
  · filter_upwards [hmargin] with x hx
    filter_upwards [hx] with n hn
    apply Eventually.of_forall
    intro y hy
    have hi : Real.exp (-(addressLogScale side n x + W n x)) ≤
        Real.exp (-addressLogScale side n x) * gap n (C.decode x₀ x) := by
      dsimp [W, c]
      rw [show -(addressLogScale side n x + (Real.log (A+1) - Real.log (gap n (C.decode x₀ x)))) =
          -addressLogScale side n x + Real.log (gap n (C.decode x₀ x)) - Real.log (A+1) by ring,
          Real.exp_sub, Real.exp_add, Real.exp_log hpA, Real.exp_log (hgap n _).1]
      exact div_le_self (mul_nonneg (Real.exp_nonneg _) (hgap n _).1.le) hAc
    by_contra hnot
    exact (Metric.mem_ball.mp hy).not_ge (hi.trans (hn y hnot))
  · filter_upwards [hdiam, C.ae_decode_mem_cell a₀ x₀] with x hx hxmem
    filter_upwards [hx] with n hn
    apply Eventually.of_forall
    intro y hy
    apply Metric.mem_ball.mpr
    refine (hn y hy (C.decode x₀ x) (hxmem n)).trans_lt ?_
    have hgt : A < (A+1) / gap n (C.decode x₀ x) :=
      (lt_add_one A).trans_le (le_div_self hpA.le (hgap n _).1 (hgap n _).2)
    dsimp [toAddressMetricCoding, W, c]
    rw [show -(addressLogScale side n x - (Real.log (A+1) - Real.log (gap n (C.decode x₀ x)))) =
        -addressLogScale side n x + Real.log (A+1) - Real.log (gap n (C.decode x₀ x)) by ring,
        Real.exp_sub, Real.exp_add, Real.exp_log hpA, Real.exp_log (hgap n _).1, mul_div_assoc]
    simpa only [mul_comm A] using mul_lt_mul_of_pos_left hgt (Real.exp_pos (-addressLogScale side n x))

end NestedAddressCells

end ABG5
