module

public import ABG5.PhysicalSectorStep
import Harmonic.CoordinateSymmetry
import Harmonic.HalfSpaceExit
import Mathlib.Analysis.Normed.Affine.Isometry

/-!
# A positive outward seed from a bounded ordinary exit domain

Cut along a coordinate plane through the original pole, keeping one open side
as a common boundary window and adding the half-space on its opposite side.
At least one of these windows carries the whole upper dimension of the old law.
-/

open Harmonic MeasureTheory Metric Set
open scoped ENNReal Topology

@[expose] public section

namespace ABG5

noncomputable section

private def poleChart {k : ℕ} (p : Space k) (flip : Bool) : Space k ≃ᵃⁱ[ℝ] Space k :=
  (if flip then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ (Space k)).toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.constVAdd ℝ (Space k) p)

private theorem poleChart_apply {k : ℕ} (p : Space k) (flip : Bool) (x : Space k) :
    poleChart p flip x = affineCoordinateMap (Equiv.refl _) (fun _ ↦ flip) p x := by
  cases flip <;> ext j <;> simp [poleChart, affineCoordinateMap, signedPoint, vadd_eq_add]

private theorem poleChart_zero {k : ℕ} (p : Space k) (flip : Bool) : poleChart p flip 0 = p := by
  rw [poleChart_apply]
  cases flip <;> ext j <;> simp [affineCoordinateMap, signedPoint]

private def oldWindow {k : ℕ} (p : Space k) (jb : Fin (k + 3) × Bool) : Set (Space k) :=
  if jb.2 then {x | p.ofLp jb.1 < x.ofLp jb.1} else {x | x.ofLp jb.1 < p.ofLp jb.1}

private theorem isOpen_oldWindow {k : ℕ} (p : Space k) (jb : Fin (k+3) × Bool) :
    IsOpen (oldWindow p jb) := by
  have hc : Continuous (fun x : Space k ↦ x.ofLp jb.1) := PiLp.continuous_apply 2 _ _
  obtain ⟨j, b⟩ := jb
  cases b
  · exact isOpen_Iio.preimage hc
  · exact isOpen_Ioi.preimage hc

private theorem poleChart_preimage_oldWindow {k : ℕ} (p : Space k)
    (j : Fin (k + 3)) (b : Bool) :
    poleChart p b ⁻¹' oldWindow p (j, b) = {x : Space k | x.ofLp j < 0} := by
  ext x
  have h := congrArg (fun y : Space k ↦ y.ofLp j) (poleChart_apply p b x)
  cases b <;> simp [oldWindow, h, affineCoordinateMap, signedPoint]

private theorem harmonicMeasure_poleChart_map {k : ℕ} {D : Set (Space k)}
    (hD : IsOpen D) (p : Space k) (b : Bool) :
    (harmonicMeasure (poleChart p b ⁻¹' D) 0).map (poleChart p b) = harmonicMeasure D p := by
  ext S hS
  rw [Measure.map_apply (poleChart p b).continuous.measurable hS]
  have h := harmonicMeasure_affineCoordinate_apply (Equiv.refl _) (fun _ ↦ b) p 0 hD hS
  simpa only [← funext (poleChart_apply p b), poleChart_zero] using h

private theorem dimension_map_affine_le {k : ℕ} (f : Space k ≃ᵃⁱ[ℝ] Space k)
    (μ : Measure (Space k)) : upperHausdorffDimension (μ.map f) ≤ upperHausdorffDimension μ := by
  refine le_upperHausdorffDimension fun S hS hFull ↦ ?_
  have hIm : MeasurableSet (f '' S) :=
    f.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hS
  rw [← f.isometry.dimH_image S]
  apply upperHausdorffDimension_le_dimH hIm
  rwa [Measure.map_apply f.continuous.measurable hIm.compl, preimage_compl, f.injective.preimage_image]

private theorem exists_full_dimension_coordinate_window {k : ℕ} {D : Set (Space k)}
    (hD : IsOpen D) {p : Space k} (hp : p ∈ D) :
    ∃ jb : Fin (k+3) × Bool,
      upperHausdorffDimension ((harmonicMeasure D p).restrict (frontier D ∩ oldWindow p jb)) =
        upperHausdorffDimension (harmonicMeasure D p) := by
  let A (jb : Fin (k+3) × Bool) := frontier D ∩ oldWindow p jb
  have hCover : frontier D ⊆ ⋃ jb, A jb := by
    intro x hx
    have hxp : x ≠ p := by
      intro h
      exact (Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hD) (h ▸ hx) hp)
    have hCoord : ∃ j : Fin (k+3), x.ofLp j ≠ p.ofLp j := by
      by_contra! h
      exact hxp (by ext j; exact h j)
    obtain ⟨j, hj⟩ := hCoord
    rcases lt_or_gt_of_ne hj with h | h
    · exact mem_iUnion.mpr ⟨(j, false), hx, h⟩
    · exact mem_iUnion.mpr ⟨(j, true), hx, h⟩
  have hFull := measure_mono_null (compl_subset_compl.mpr hCover)
    (harmonicMeasure_frontier_compl hD hp)
  have hDim := upperHausdorffDimension_eq_iSup_restrict hFull
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite
    (f := fun jb ↦ upperHausdorffDimension ((harmonicMeasure D p).restrict (A jb)))
  exact ⟨j, hj.trans hDim.symm⟩

/-- Any bounded connected ordinary domain has an outward realization containing a
coordinate half-space, with compact lower support and no decrease in the upper
Hausdorff dimension of the actual finite-pole harmonic measure. -/
theorem exists_outwardSeed_of_bounded {k : ℕ} {D : Set (Space k)}
    (hD : IsOpen D) (hConn : IsPreconnected D) (hBound : Bornology.IsBounded D)
    {p : Space k} (hp : p ∈ D) :
    ∃ (j : Fin (k+3)) (G : Set (Space k)) (q : Space k),
      IsOpen G ∧ IsPreconnected G ∧ gluingHalfSpace j ⊆ G ∧
        IsCompact (closure (G \ gluingHalfSpace j)) ∧ q ∈ gluingHalfSpace j ∧
        wolff D p ≤ wolff G q := by
  obtain ⟨⟨j, b⟩, hWindowDim⟩ := exists_full_dimension_coordinate_window hD hp
  let e := poleChart p b
  let U := e ⁻¹' D
  let W : Set (Space k) := {x | x.ofLp j < 0}
  let H := gluingHalfSpace j
  let G := U ∪ H
  let A := frontier D ∩ oldWindow p (j,b)
  let S := e ⁻¹' A
  have hU : IsOpen U := hD.preimage e.continuous
  have hUC : IsPreconnected U := by
    rw [show U = e.symm '' D by exact (Equiv.image_symm_eq_preimage e.toEquiv D).symm]
    exact hConn.image _ e.symm.continuous.continuousOn
  have hU0 : (0 : Space k) ∈ U := by simpa [U,e,poleChart_zero] using hp
  have hW : IsOpen W := isOpen_Iio.preimage (PiLp.continuous_apply 2 _ _)
  have hH : IsOpen H := isOpen_Ioi.preimage (PiLp.continuous_apply 2 _ _)
  have hHB : Convex ℝ H := convex_gluingHalfSpace j
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU 0 hU0
  let q : Space k := PiLp.single 2 j (r / 2)
  have hqU : q ∈ U := hrU (by
    rw [mem_ball, dist_zero_right, show q = PiLp.single 2 j (r / 2) from rfl, PiLp.norm_single,
      Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr.le (by norm_num))]
    linarith)
  have hqH : q ∈ H := by simpa [H, gluingHalfSpace, q] using (show 0 < r / 2 by positivity)
  have hG : IsOpen G := hU.union hH
  have hGC : IsPreconnected G := IsPreconnected.union q hqU hqH hUC hHB.isPreconnected
  have hB : Bornology.IsBounded U := by
    have hB' := (hBound.isCompact_closure.image e.symm.continuous).isBounded
    refine hB'.subset fun x hx ↦ ⟨e x, subset_closure hx, e.symm_apply_apply x⟩
  have hK : IsCompact (closure (G \ H)) :=
    (hB.subset (by intro x hx; exact hx.1.elim id (fun h ↦ (hx.2 h).elim))).isCompact_closure
  have hSW : S ⊆ W := by
    intro x hx
    have hxw : e x ∈ oldWindow p (j,b) := hx.2
    change x ∈ {x : Space k | x.ofLp j < 0}
    rw [← poleChart_preimage_oldWindow p j b]
    exact hxw
  have hSU : S ⊆ Uᶜ := by
    intro x hx hxU
    exact Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hD) hx.1 hxU
  have hSV : S ⊆ Gᶜ := by
    intro x hx hxG
    rcases hxG with hxU | hxH
    · exact hSU hx hxU
    · exact (not_lt_of_ge (show 0 < x.ofLp j from hxH).le) (hSW hx)
  have hS : MeasurableSet S :=
    (isClosed_frontier.measurableSet.inter (isOpen_oldWindow p (j,b)).measurableSet).preimage
      e.continuous.measurable
  have hSame : U ∩ W = G ∩ W := by
    refine Subset.antisymm (inter_subset_inter_left W (subset_union_left)) ?_
    rintro x ⟨hx | hx, hw⟩
    · exact ⟨hx, hw⟩
    · exact ((not_lt_of_ge (show 0 < x.ofLp j from hx).le) hw).elim
  obtain ⟨a, ha⟩ := (hB.isCompact_closure.image (PiLp.continuous_apply 2 _ j)).bddBelow
  have hULower (x : Space k) (hx : x ∈ U) : min 0 a ≤ x.ofLp j :=
    (min_le_right _ _).trans (ha ⟨x, subset_closure hx, rfl⟩)
  have hGLower (x : Space k) (hx : x ∈ G) : min 0 a ≤ x.ofLp j := by
    rcases hx with hx | hx
    · exact hULower _ hx
    · exact (min_le_left _ _).trans (show 0 < x.ofLp j from hx).le
  have hComparison := harmonicMeasure_common_window_mutuallyAbsolutelyContinuous
    (show 0 < k+3 by omega) hU hG hW hUC hGC
    (fun x _ ↦ euclideanWiener_ae_finiteExit_of_lower_coordinate_bound x j hULower)
    (fun x _ ↦ euclideanWiener_ae_finiteExit_of_lower_coordinate_bound x j hGLower)
    hSame hS hSW hSU hSV hU0 (Or.inl hqU)
  have hA : MeasurableSet A :=
    isClosed_frontier.measurableSet.inter (isOpen_oldWindow p (j,b)).measurableSet
  have hMap : ((harmonicMeasure U 0).restrict S).map e = (harmonicMeasure D p).restrict A := by
    change ((harmonicMeasure (poleChart p b ⁻¹' D) 0).restrict (poleChart p b ⁻¹' A)).map
      (poleChart p b) = (harmonicMeasure D p).restrict A
    rw [← Measure.restrict_map e.continuous.measurable hA, harmonicMeasure_poleChart_map hD]
  have hDim : upperHausdorffDimension (harmonicMeasure D p) ≤
      upperHausdorffDimension (harmonicMeasure G q) := by
    rw [← hWindowDim, ← hMap]
    exact (dimension_map_affine_le e _).trans
      ((upperHausdorffDimension_le_of_absolutelyContinuous hComparison.1).trans
        (upperHausdorffDimension_mono Measure.restrict_le_self))
  refine ⟨j, G, q, hG, hGC, subset_union_right, hK, hqH, ?_⟩
  exact sub_le_sub_right (ENNReal.toReal_mono (exit_dimension_finite G q) hDim) _

/-- A positive bounded Wolff witness supplies the actual initial box of the
physical recursion. This assertion is independent of score attenuation. -/
theorem exists_positive_initialBoxState_of_bounded {k : ℕ} {D : Set (Space k)}
    (hD : IsOpen D) (hConn : IsPreconnected D) (hBound : Bornology.IsBounded D)
    {p : Space k} (hp : p ∈ D) (hPos : 0 < wolff D p) :
    ∃ s : OutwardBoxState k, wolff D p ≤ s.score := by
  obtain ⟨j,G,q,hG,hGC,hCore,hK,hq,hScore⟩ := exists_outwardSeed_of_bounded hD hConn hBound hp
  obtain ⟨s, _, _, _, hs⟩ := OutwardBoxState.exists_initial_state j hG hGC hCore hK hq
    (hPos.trans_le hScore)
  exact ⟨s, hs.symm ▸ hScore⟩

end

end ABG5
