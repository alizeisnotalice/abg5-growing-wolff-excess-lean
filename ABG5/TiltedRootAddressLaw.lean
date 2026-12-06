module

public import ABG5.TiltedTerminalCoverage

/-!
# Root address laws from physical aperture coverage

A null trim allows the normalized entrance law to be formed on the
root observation set. An encoded first letter is active and its
actual open aperture contains the encoded boundary point.
-/

@[expose] public section

namespace ABG5

open Harmonic MeasureTheory Set Metric
open scoped ENNReal

noncomputable section

/-- The open cylinder over a root base, expressed in the same physical
chart as its open double pyramid. -/
def resetWallCylinder {d : ℕ} (Q : Set (Ambient d))
    (pose : Ambient (d+1) ≃ᵢ Ambient (d+1)) : Set (Ambient (d+1)) :=
  pose '' (dropLast ⁻¹' Q)

theorem resetDoublePyramid_subset_resetWallCylinder {d : ℕ}
    (Q : Set (Ambient d)) (pose : Ambient (d+1) ≃ᵢ Ambient (d+1)) (b : ℝ) :
    pose '' resetDoublePyramid Q b ⊆ resetWallCylinder Q pose := by
  rintro z ⟨x, hx, rfl⟩
  refine ⟨x, ?_, rfl⟩
  change dropLast x ∈ Q
  by_contra h
  have hw : resetWall Q x = 0 := infDist_zero_of_mem h
  change |x (Fin.last d)| < b * resetWall Q x at hx
  exact (abs_nonneg _).not_gt (by simpa only [hw, mul_zero] using hx)

/-- Trimming a projected root cylinder to its open parent aperture
discards no frontier under the strict separation of wall apertures. -/
theorem frontier_inter_resetWallCylinder_subset_pyramid {d : ℕ}
    {D : Set (Ambient (d+1))} {Q : Set (Ambient d)}
    (pose : Ambient (d+1) ≃ᵢ Ambient (d+1)) (hQ : IsOpen Q) (hQ' : Qᶜ.Nonempty)
    {η b : ℝ} (hηb : η < b)
    (hThin : ∀ x ∈ resetWallCylinder Q pose ∩ frontier D,
      |(pose.symm x) (Fin.last d)| ≤ η * resetWall Q (pose.symm x)) :
    frontier D ∩ resetWallCylinder Q pose ⊆ pose '' resetDoublePyramid Q b := by
  rintro z ⟨hz, y, hy, rfl⟩
  have hw : 0 < resetWall Q y :=
    (hQ.isClosed_compl.notMem_iff_infDist_pos hQ').mp (by simpa using hy)
  have ht := hThin (pose y) ⟨⟨y, hy, rfl⟩, hz⟩
  rw [pose.symm_apply_apply] at ht
  exact ⟨y, ht.trans_lt (mul_lt_mul_of_pos_right hηb hw), rfl⟩

namespace ResetMotion

variable {d : ℕ} {X I : Type*} [TopologicalSpace X] (G : ResetMotion (d+1) X I)

/-- The uncovered part of the first-layer coding is exactly the root
frontier outside the union of actual open word apertures. -/
theorem wordBoundaryCell_root_diff_first_eq (t : X) (R : Set (Ambient (d+1))) :
    G.wordBoundaryCell t R [] \ (⋃ i, G.wordBoundaryCell t R [i]) =
      (frontier (G.fluid t) ∩ R) \ (⋃ i, G.wordAperture t R [i]) := by
  ext z
  simp only [wordBoundaryCell, wordAperture_nil, mem_sdiff, mem_inter_iff, mem_iUnion]
  constructor
  · rintro ⟨hz, hNo⟩
    exact ⟨hz, fun ⟨i, hi⟩ => hNo ⟨i, hz.1, hi⟩⟩
  · rintro ⟨hz, hNo⟩
    exact ⟨hz, fun ⟨i, _, hi⟩ => hNo ⟨i, hi⟩⟩

variable [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I]

/-- The address law from finite-word coverage is the actual normalized
planar entrance law pushed through the measurable encoder, and its first
letter refers to the active physical aperture containing the point. -/
theorem exists_normalizedRootAddress_of_apertureCoverage (t : X) (a₀ : I)
    {R B : Set (Ambient (d+1))} (hR : IsOpen R) {D₀ : ℝ} (hD₀ : 0 ≤ D₀)
    (hDiameter : ∀ x ∈ R, ∀ y ∈ R, dist x y ≤ D₀)
    (hChild : ∀ i, 0 < G.ratio t i → G.wordMap t [i] '' R ⊆ R)
    (hSiblings : ∀ i j, i ≠ j → 0 < G.ratio t i → 0 < G.ratio t j →
      Disjoint (G.wordMap t [i] '' R) (G.wordMap t [j] '' R))
    (active : I → Prop) (support : I → Set (Ambient (d+1)))
    (hActive : ∀ i, 0 < G.ratio t i → active i)
    (hPlacement : ∀ i, 0 < G.ratio t i → G.wordMap t [i] '' R = support i) :
    let μ := planarEntranceMeasure (G.open_fluid t)
    R ⊆ B →
    (∀ᵐ z ∂μ, z ∈ frontier (G.fluid t)) →
    μ ((frontier (G.fluid t) ∩ B) \ R) = 0 →
    0 < μ B → μ B < ∞ →
    (∀ m, ∀ᵐ z ∂μ.restrict R, ∃ w : Fin m → I,
      z ∈ G.wordBoundaryCell t R (List.ofFn w)) →
    ∃ (root : ProbabilityMeasure (ℕ → I)) (encode : Ambient (d+1) → ℕ → I),
      MeasurePreserving encode (normalizeOn μ B) (root : Measure (ℕ → I)) ∧
      (∀ m (w : Fin m → I), (root : Measure (ℕ → I)) (addressCylinder w) =
        (normalizeOn μ B) (G.wordBoundaryCell t R (List.ofFn w))) ∧
      ∀ᵐ z ∂normalizeOn μ B, active (encode z 0) ∧ z ∈ support (encode z 0) := by
  intro μ hRB hFront hTrim hPos hFin hCover
  have hTrim' : ∀ᵐ z ∂μ, z ∉ (frontier (G.fluid t) ∩ B) \ R := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using hTrim
  have hBR : B =ᵐ[μ] R := by
    filter_upwards [hFront, hTrim'] with z hz hzTrim
    exact ⟨fun hzB => by by_contra hzR; exact hzTrim ⟨⟨hz, hzB⟩, hzR⟩, fun hzR => hRB hzR⟩
  have hMeasure : normalizeOn μ B = normalizeOn μ R := by
    unfold normalizeOn
    rw [measure_congr hBR, Measure.restrict_congr_set hBR]
  have hCover' (m : ℕ) : ∀ᵐ z ∂normalizeOn μ B, ∃ w : Fin m → I,
      z ∈ G.wordBoundaryCell t R (List.ofFn w) := by
    rw [hMeasure]
    exact Measure.ae_smul_measure (hCover m) _
  let cells := G.nestedWordBoundaryCells t hR hD₀ hDiameter hChild hSiblings hCover'
  have : IsProbabilityMeasure (normalizeOn μ B) := normalizeOn_isProbabilityMeasure μ B hPos hFin
  let root : ProbabilityMeasure (ℕ → I) :=
    ⟨cells.addressLaw a₀, cells.addressLaw_isProbabilityMeasure a₀⟩
  refine ⟨root, cells.encode a₀, ⟨cells.measurable_encode a₀, rfl⟩, ?_, ?_⟩
  · exact cells.addressLaw_cylinder_eq_cell a₀
  filter_upwards [cells.ae_covered] with z hz
  let i := cells.encode a₀ z 0
  have hAddress : cells.encode a₀ z ∈ addressCylinder (fun _ : Fin 1 => i) := by
    change addressPrefix 1 (cells.encode a₀ z) = (fun _ => i)
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rfl
  have hSite : z ∈ G.wordAperture t R [i] := by
    have hf := (cells.encode_mem_cylinder_iff_mem_cell hz a₀ (fun _ : Fin 1 => i)).mp hAddress
    change z ∈ G.wordBoundaryCell t R (List.ofFn (fun _ : Fin 1 => i)) at hf
    have hList : List.ofFn (fun _ : Fin 1 => i) = [i] := by simp
    rw [hList] at hf
    exact hf.2
  have hi : 0 < G.ratio t i := by
    by_contra hi
    simp [wordAperture, hi] at hSite
  refine ⟨hActive i hi, ?_⟩
  have hi' : 0 < G.siteWidth t [i] := by simpa using hi
  rwa [wordAperture, ite_eq_left hi', hPlacement i hi] at hSite

end ResetMotion

end
end ABG5
