module

public import ABG5.PermutedSector
import Mathlib.Topology.Order.Compact

/-!
# Boundary pieces of the protected gluing

The lower inherited perturbation and the lower active perturbation are
placed in disjoint closed supports inside the clipping box. Near either
support, the other domain agrees with the common upper half-space. The
remaining frontier is contained in the base plane, the two angular cap
planes, and the faces of the box.
-/

@[expose] public section
namespace ABG5

open Harmonic MeasureTheory Set
open scoped ENNReal NNReal Topology

noncomputable section

/-- The upper open half-space with a fixed vertical coordinate. -/
def gluingHalfSpace {d : ℕ} (i : Fin d) : Set (Ambient d) :=
  {x | 0 < x.ofLp i}

private theorem isOpen_gluingHalfSpace {d : ℕ} (i : Fin d) :
    IsOpen (gluingHalfSpace i) :=
  isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i)

/-- The clipping box in the original Euclidean coordinates. -/
def gluingBox {d : ℕ} (lower upper : Fin d → ℝ) : Set (Ambient d) :=
  {x | ∀ i, x.ofLp i ∈ Ioo (lower i) (upper i)}

theorem isOpen_gluingBox {d : ℕ} (lower upper : Fin d → ℝ) :
    IsOpen (gluingBox lower upper) := by
  rw [show gluingBox lower upper =
    ⋂ i, (fun x : Ambient d => x.ofLp i) ⁻¹' Ioo (lower i) (upper i) by
      ext x
      simp [gluingBox]]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i)

/-- The inherited open sector in physical Euclidean coordinates. -/
def gluingSector {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (R c : ℝ) :
    Set (Ambient ((n+1)+1)) :=
  sectorCoordinates (permutedSectorBase σ) ⁻¹' angularSector R c

private theorem isOpen_gluingSector {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (R c : ℝ) :
    IsOpen (gluingSector σ R c) :=
  (isOpen_angularSector R c).preimage (sectorCoordinates (permutedSectorBase σ)).continuous

/-- The two affine planes containing the angular caps and their seams. -/
def gluingCapPlanes {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (R c : ℝ) :
    Set (Ambient ((n+1)+1)) :=
  {v | v.ofLp (Fin.last (n+1)) = c * (v.ofLp (σ (Fin.last n)).castSucc + R)} ∪
  {v | v.ofLp (Fin.last (n+1)) = (-c) * (v.ofLp (σ (Fin.last n)).castSucc + R)}

private theorem frontier_gluingSector_subset_capPlanes {n : ℕ}
    (σ : Equiv.Perm (Fin (n+1))) (R c : ℝ) :
    frontier (gluingSector σ R c) ⊆ gluingCapPlanes σ R c := by
  let d : Ambient ((n+1)+1) → ℝ := fun x => x.ofLp (Fin.last (n+1))
  let a : Ambient ((n+1)+1) → ℝ := fun x => c * (x.ofLp (σ (Fin.last n)).castSucc + R)
  have hd : Continuous d := PiLp.continuous_apply 2 (fun _ : Fin ((n+1)+1) => ℝ) _
  have ha : Continuous a := continuous_const.mul
    ((PiLp.continuous_apply 2 (fun _ : Fin ((n+1)+1) => ℝ) _).add continuous_const)
  have hSet : gluingSector σ R c = {v | |d v| < a v} := rfl
  have hBound : closure (gluingSector σ R c) ⊆ {v | |d v| ≤ a v} :=
    closure_minimal (fun v hv => (show |d v| < a v from hv).le) (isClosed_le hd.abs ha)
  intro v hv
  have hNo : v ∉ gluingSector σ R c := by
    simpa only [frontier, (isOpen_gluingSector σ R c).interior_eq] using hv.2
  have hEq : |d v| = a v := (hBound hv.1).antisymm (le_of_not_gt hNo)
  by_cases hy : 0 ≤ d v
  · refine Or.inl ?_
    change d v = a v
    simpa only [abs_of_nonneg hy] using hEq
  · rw [abs_of_neg (lt_of_not_ge hy)] at hEq
    exact Or.inr (by dsimp [d, a] at hEq ⊢; linarith)

/-- The inherited precursor: the upper half-space and the lower sector lift. -/
def inheritedPrecursor {n : ℕ} (σ : Equiv.Perm (Fin (n+1)))
    (vertical : Fin (n+1)) (R c : ℝ) (G : Set (Ambient (n+1))) :
    Set (Ambient ((n+1)+1)) :=
  gluingHalfSpace vertical.castSucc ∪ (gluingSector σ R c ∩ permutedSectorProjection σ R ⁻¹' G)

/-- The actual clipped union of the inherited precursor with the active one. -/
def protectedGluing {n : ℕ} (σ : Equiv.Perm (Fin (n+1)))
    (vertical : Fin (n+1)) (R c : ℝ) (G : Set (Ambient (n+1)))
    (A : Set (Ambient ((n+1)+1))) (lower upper : Fin ((n+1)+1) → ℝ) :
    Set (Ambient ((n+1)+1)) :=
  (inheritedPrecursor σ vertical R c G ∪ A) ∩ gluingBox lower upper

private theorem frontier_subset_perturbation_union_core {X : Type*} [TopologicalSpace X]
    {D H : Set X} (hH : H ⊆ D) :
    frontier D ⊆ closure (D \ H) ∪ frontier H := by
  have hD : D = H ∪ (D \ H) := by
    ext x
    by_cases hx : x ∈ H
    · simp [hx, hH hx]
    · simp [hx]
  intro x hx
  have hc : x ∈ closure H ∪ closure (D \ H) := by
    have h := hx.1
    rwa [hD, closure_union] at h
  rcases hc with hcore | hPerturbation
  · exact Or.inr ⟨hcore, fun hi => hx.2 (interior_mono hH hi)⟩
  · exact Or.inl hPerturbation

/-- A gap in the appended coordinate separates the two closed lower supports.
The coordinate inequalities need only hold on the open precursors. -/
theorem disjoint_gluing_supports_of_last_gap {n : ℕ}
    {D A : Set (Ambient ((n+1)+1))} (vertical : Fin (n+1)) {s t : ℝ}
    (hst : s < t)
    (hD : ∀ x ∈ D \ gluingHalfSpace vertical.castSucc, x.ofLp (Fin.last (n+1)) ≤ s)
    (hA : ∀ x ∈ A \ gluingHalfSpace vertical.castSucc, t ≤ x.ofLp (Fin.last (n+1))) :
    Disjoint (closure (D \ gluingHalfSpace vertical.castSucc))
      (closure (A \ gluingHalfSpace vertical.castSucc)) := by
  let y : Ambient ((n+1)+1) → ℝ := fun x => x.ofLp (Fin.last (n+1))
  have hy : Continuous y := PiLp.continuous_apply 2 (fun _ : Fin ((n+1)+1) => ℝ) _
  have hLeft := closure_minimal (s := D \ gluingHalfSpace vertical.castSucc)
    (t := y ⁻¹' Iic s) hD (isClosed_Iic.preimage hy)
  have hRight := closure_minimal (s := A \ gluingHalfSpace vertical.castSucc)
    (t := y ⁻¹' Ici t) hA (isClosed_Ici.preimage hy)
  exact disjoint_left.2 fun _ hK hJ => hst.not_ge ((hRight hJ).trans (hLeft hK))


private theorem isClosed_gluingCapPlanes {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (R c : ℝ) :
    IsClosed (gluingCapPlanes σ R c) := by
  unfold gluingCapPlanes
  apply IsClosed.union <;>
    exact isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin ((n+1)+1) => ℝ) _)
      (continuous_const.mul
        ((PiLp.continuous_apply 2 (fun _ : Fin ((n+1)+1) => ℝ) _).add continuous_const))

private theorem gluing_projectedRadius {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (R : ℝ)
    (v : Ambient ((n+1)+1)) :
    permutedSectorRadius σ R (permutedSectorProjection σ R v) =
      Real.sqrt ((v.ofLp (σ (Fin.last n)).castSucc + R)^2 +
        (v.ofLp (Fin.last (n+1)))^2) := by
  change (permutedSectorBase σ (permutedSectorProjection σ R v)).1 + R = _
  rw [permutedSectorProjection_apply, ContinuousLinearEquiv.apply_symm_apply]
  change _ - R + R = _
  rw [sub_add_cancel]
  rfl

/-- The physical active and lateral patches have explicit open comparison
windows. The rest of the frontier is on the retained base plane, the angular
caps and their seams, or the clipping faces. -/
theorem protectedGluing_boundary_pieces {n : ℕ} (σ : Equiv.Perm (Fin (n+1)))
    (vertical : Fin (n+1)) {R c : ℝ} (hc : 0 < c)
    {G : Set (Ambient (n+1))} {A : Set (Ambient ((n+1)+1))}
    (lower upper : Fin ((n+1)+1) → ℝ)
    (hG : IsOpen G) (hA : IsOpen A) (hVertical : vertical ≠ σ (Fin.last n))
    (hGCore : gluingHalfSpace vertical ⊆ G)
    (hACore : gluingHalfSpace vertical.castSucc ⊆ A) :
    let H := gluingHalfSpace vertical.castSucc
    let D := inheritedPrecursor σ vertical R c G
    let U := protectedGluing σ vertical R c G A lower upper
    let P := gluingBox lower upper
    let K := closure (D \ H)
    let J := closure (A \ H)
    let V := gluingSector σ R c
    let Wₐ := P ∩ Kᶜ
    let Wₗ := (P ∩ V) ∩ Jᶜ
    let S := frontier A ∩ J
    let L := frontier U ∩ (K ∩ V)
    let F := (frontier P ∪ frontier H) ∪ gluingCapPlanes σ R c
    Disjoint K J → K ⊆ P → J ⊆ P →
      IsOpen U ∧ IsOpen Wₐ ∧ IsOpen Wₗ ∧
      U ∩ Wₐ = A ∩ Wₐ ∧ U ∩ Wₗ = permutedSectorProjection σ R ⁻¹' G ∩ Wₗ ∧
      MeasurableSet S ∧ MeasurableSet L ∧ MeasurableSet F ∧
      S ⊆ frontier U ∧ S ⊆ Wₐ ∧ L ⊆ Wₗ ∧
      L ⊆ permutedSectorProjection σ R ⁻¹' frontier G ∧
      (∀ v ∈ L, 0 < v.ofLp (σ (Fin.last n)).castSucc + R) ∧
      frontier U ⊆ (S ∪ L) ∪ F := by
  dsimp only
  let H := gluingHalfSpace vertical.castSucc
  let V := gluingSector σ R c
  let project := permutedSectorProjection σ R
  let Q := project ⁻¹' G
  let D := inheritedPrecursor σ vertical R c G
  let P := gluingBox lower upper
  let U := protectedGluing σ vertical R c G A lower upper
  let K := closure (D \ H)
  let J := closure (A \ H)
  let Wₐ := P ∩ Kᶜ
  let Wₗ := (P ∩ V) ∩ Jᶜ
  let S := frontier A ∩ J
  let L := frontier U ∩ (K ∩ V)
  let F := (frontier P ∪ frontier H) ∪ gluingCapPlanes σ R c
  intro hDisjoint hKP hJP
  change Disjoint K J at hDisjoint
  change K ⊆ P at hKP
  change J ⊆ P at hJP
  change IsOpen U ∧ IsOpen Wₐ ∧ IsOpen Wₗ ∧ U ∩ Wₐ = A ∩ Wₐ ∧ U ∩ Wₗ = Q ∩ Wₗ ∧
    MeasurableSet S ∧ MeasurableSet L ∧ MeasurableSet F ∧
    S ⊆ frontier U ∧ S ⊆ Wₐ ∧ L ⊆ Wₗ ∧
    L ⊆ project ⁻¹' frontier G ∧
    (∀ v ∈ L, 0 < v.ofLp (σ (Fin.last n)).castSucc + R) ∧
    frontier U ⊆ (S ∪ L) ∪ F
  have hH : IsOpen H := isOpen_gluingHalfSpace _
  have hV : IsOpen V := isOpen_gluingSector σ R c
  have hQ : IsOpen Q := hG.preimage project.continuous
  have hP : IsOpen P := isOpen_gluingBox lower upper
  have hU : IsOpen U := ((hH.union (hV.inter hQ)).union hA).inter hP
  have hWA : IsOpen Wₐ := hP.inter isClosed_closure.isOpen_compl
  have hWL : IsOpen Wₗ := (hP.inter hV).inter isClosed_closure.isOpen_compl
  have hHQ : H ⊆ Q := by
    intro v hv
    apply hGCore
    change 0 < (project v).ofLp vertical
    rw [permutedSectorProjection_other_coordinate σ R v vertical hVertical]
    exact hv
  have hWinA : U ∩ Wₐ = A ∩ Wₐ := by
    ext v
    change (((v ∈ D ∨ v ∈ A) ∧ v ∈ P) ∧ v ∈ P ∧ v ∉ K) ↔
      v ∈ A ∧ v ∈ P ∧ v ∉ K
    constructor
    · rintro ⟨⟨hvD | hvA, _⟩, hvP, hvK⟩
      · have hvH : v ∈ H := by by_contra hn; exact hvK (subset_closure ⟨hvD, hn⟩)
        exact ⟨hACore hvH, hvP, hvK⟩
      · exact ⟨hvA, hvP, hvK⟩
    · rintro ⟨hvA, hvP, hvK⟩
      exact ⟨⟨Or.inr hvA, hvP⟩, hvP, hvK⟩
  have hWinL : U ∩ Wₗ = Q ∩ Wₗ := by
    ext v
    change (((v ∈ H ∨ (v ∈ V ∧ v ∈ Q)) ∨ v ∈ A) ∧ v ∈ P) ∧
      (v ∈ P ∧ v ∈ V) ∧ v ∉ J ↔ v ∈ Q ∧ (v ∈ P ∧ v ∈ V) ∧ v ∉ J
    constructor
    · rintro ⟨⟨(hvH | ⟨_, hvQ⟩) | hvA, _⟩, hvPV, hvJ⟩
      · exact ⟨hHQ hvH, hvPV, hvJ⟩
      · exact ⟨hvQ, hvPV, hvJ⟩
      · have hvH : v ∈ H := by by_contra hn; exact hvJ (subset_closure ⟨hvA, hn⟩)
        exact ⟨hHQ hvH, hvPV, hvJ⟩
    · rintro ⟨hvQ, hvPV, hvJ⟩
      exact ⟨⟨Or.inl (Or.inr ⟨hvPV.2, hvQ⟩), hvPV.1⟩, hvPV, hvJ⟩
  have hSWA : S ⊆ Wₐ := fun _ hv =>
    ⟨hJP hv.2, fun hk => disjoint_left.1 hDisjoint hk hv.2⟩
  have hLWL : L ⊆ Wₗ := fun _ hv =>
    ⟨⟨hKP hv.2.1, hv.2.2⟩, fun hj => disjoint_left.1 hDisjoint hv.2.1 hj⟩
  have hFrontA : frontier U ∩ Wₐ = frontier A ∩ Wₐ := by
    rw [← frontier_inter_open_inter hWA, hWinA, frontier_inter_open_inter hWA]
  have hFrontQ : frontier U ∩ Wₗ = frontier Q ∩ Wₗ := by
    rw [← frontier_inter_open_inter hWL, hWinL, frontier_inter_open_inter hWL]
  have hLateral : L ⊆ project ⁻¹' frontier G := by
    intro v hv
    have hb : v ∈ frontier Q := (show v ∈ frontier Q ∩ Wₗ from
      hFrontQ ▸ ⟨hv.1, hLWL hv⟩).1
    have hClosure : closure Q ⊆ project ⁻¹' closure G :=
      closure_minimal (fun _ h => subset_closure (show _ ∈ G from h))
        (isClosed_closure.preimage project.continuous)
    refine ⟨hClosure hb.1, ?_⟩
    rw [hG.interior_eq]
    exact (show v ∉ interior Q from hb.2) ∘ (fun h => hQ.interior_eq.symm ▸ h)
  have hPositive : ∀ v ∈ L, 0 < v.ofLp (σ (Fin.last n)).castSucc + R := by
    intro v hv
    have ha : |v.ofLp (Fin.last (n+1))| < c * (v.ofLp (σ (Fin.last n)).castSucc + R) :=
      hv.2.2
    exact pos_of_mul_pos_right ((abs_nonneg _).trans_lt ha) hc.le
  refine ⟨hU, hWA, hWL, hWinA, hWinL, isClosed_frontier.measurableSet.inter
    isClosed_closure.measurableSet, isClosed_frontier.measurableSet.inter
      (isClosed_closure.measurableSet.inter hV.measurableSet),
    ((isClosed_frontier.union isClosed_frontier).union
      (isClosed_gluingCapPlanes σ R c)).measurableSet,
    (fun _ hv => (hFrontA.symm ▸ ⟨hv.1, hSWA hv⟩ : _ ∈ frontier U ∩ Wₐ).1),
    hSWA, hLWL, hLateral, hPositive, ?_⟩
  have hKSub : K ⊆ closure V := closure_minimal (fun v hv =>
    subset_closure (hv.1.resolve_left hv.2).1) isClosed_closure
  intro v hv
  rcases frontier_inter_subset (D ∪ A) P hv with h1 | h2
  · rcases frontier_union_subset D A h1.1 with hD | hA'
    · rcases frontier_subset_perturbation_union_core (H := H) (D := D)
        (fun _ h => Or.inl h) hD.1 with hK | hF
      · by_cases hAng : v ∈ V
        · exact Or.inl (Or.inr ⟨hv, hK, hAng⟩)
        · exact Or.inr (Or.inr (frontier_gluingSector_subset_capPlanes σ R c
            ⟨hKSub hK, by rwa [hV.interior_eq]⟩))
      · exact Or.inr (Or.inl (Or.inr hF))
    · rcases frontier_subset_perturbation_union_core hACore hA'.2 with hJ | hF
      · exact Or.inl (Or.inl ⟨hA'.2, hJ⟩)
      · exact Or.inr (Or.inl (Or.inr hF))
  · exact Or.inr (Or.inl (Or.inl h2.2))


/-- The clipping box is bounded, including when some coordinate interval
is empty. -/
theorem isBounded_gluingBox {d : ℕ} (lower upper : Fin d → ℝ) :
    Bornology.IsBounded (gluingBox lower upper) := by
  let C := {z : Fin d → ℝ | ∀ i, z i ∈ Icc (lower i) (upper i)}
  have hC : IsCompact C := isCompact_pi_infinite (fun _ => isCompact_Icc)
  apply (hC.image (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ))).isBounded.subset
  intro x hx
  exact ⟨x.ofLp, (fun i => Ioo_subset_Icc_self (hx i)), rfl⟩

private theorem dimH_graph_permute_le {d : ℕ} (σ : Equiv.Perm (Fin (d+1)))
    {f : Ambient d → ℝ} (hf : Differentiable ℝ f) :
    dimH {v | (permuteCoordinates σ v).ofLp (Fin.last d) =
      f (dropLast (permuteCoordinates σ v))} ≤ (d : ℝ≥0∞) := by
  let e := permuteCoordinates σ
  let embed : Ambient d → Ambient (d+1) := fun x => e.symm ((splitLinear d).symm (x, f x))
  have hDiff : Differentiable ℝ embed :=
    (e.symm.toContinuousLinearEquiv.toContinuousLinearMap.differentiable.comp
      (splitLinear d).symm.toContinuousLinearEquiv.toContinuousLinearMap.differentiable).comp
      (differentiable_id.prodMk hf)
  have hSub : {v | (e v).ofLp (Fin.last d) = f (dropLast (e v))} ⊆ range embed := by
    intro v hv
    have he : (dropLast (e v), f (dropLast (e v))) = splitLinear d (e v) :=
      Prod.ext rfl hv.symm
    refine ⟨dropLast (e v), ?_⟩
    change e.symm ((splitLinear d).symm (dropLast (e v), f (dropLast (e v)))) = v
    rw [he, LinearEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]
  exact (dimH_mono hSub).trans (by simpa only [finrank_euclideanSpace_fin] using hDiff.dimH_range_le)

private theorem dimH_coordinate_level_le {d : ℕ} (i : Fin (d+1)) (a : ℝ) :
    dimH {x : Ambient (d+1) | x.ofLp i = a} ≤ (d : ℝ≥0∞) := by
  have h := dimH_graph_permute_le (Equiv.swap i (Fin.last d))
    (f := fun _ => a) (differentiable_const a)
  simpa using h

theorem dimH_frontier_gluingHalfSpace_le {d : ℕ} (i : Fin (d+1)) :
    dimH (frontier (gluingHalfSpace i)) ≤ (d : ℝ≥0∞) := by
  apply (dimH_mono _).trans (dimH_coordinate_level_le i 0)
  have hClosure : closure (gluingHalfSpace i) ⊆ {x | 0 ≤ x.ofLp i} :=
    closure_minimal (fun x hx => (show 0 < x.ofLp i from hx).le)
      (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin (d+1) => ℝ) i))
  intro v hv
  have hnot : ¬ 0 < v.ofLp i := by
    change v ∉ gluingHalfSpace i
    simpa only [(isOpen_gluingHalfSpace i).interior_eq] using hv.2
  exact (le_of_not_gt hnot).antisymm (hClosure hv.1)

theorem dimH_frontier_gluingBox_le {d : ℕ} (lower upper : Fin (d+1) → ℝ) :
    dimH (frontier (gluingBox lower upper)) ≤ (d : ℝ≥0∞) := by
  let faces (i : Fin (d+1)) :=
    {x : Ambient (d+1) | x.ofLp i = lower i} ∪ {x : Ambient (d+1) | x.ofLp i = upper i}
  have hClosed : IsClosed {x : Ambient (d+1) | ∀ i, x.ofLp i ∈ Icc (lower i) (upper i)} := by
    rw [show {x : Ambient (d+1) | ∀ i, x.ofLp i ∈ Icc (lower i) (upper i)} =
      ⋂ i, (fun x : Ambient (d+1) => x.ofLp i) ⁻¹' Icc (lower i) (upper i) by ext; simp]
    exact isClosed_iInter fun i =>
      isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin (d+1) => ℝ) i)
  have hCl : closure (gluingBox lower upper) ⊆ {x | ∀ i, x.ofLp i ∈ Icc (lower i) (upper i)} :=
    closure_minimal (fun _ hv i => Ioo_subset_Icc_self (hv i)) hClosed
  have hSub : frontier (gluingBox lower upper) ⊆ ⋃ i, faces i := by
    intro v hv
    have hNo : ¬ ∀ i, v.ofLp i ∈ Ioo (lower i) (upper i) := by
      change v ∉ gluingBox lower upper
      simpa only [(isOpen_gluingBox lower upper).interior_eq] using hv.2
    obtain ⟨i, hi⟩ := not_forall.mp hNo
    obtain ⟨hlo, hhi⟩ := hCl hv.1 i
    refine mem_iUnion.2 ⟨i, ?_⟩
    rcases eq_or_lt_of_le hlo with heq | hlt
    · exact Or.inl heq.symm
    · exact Or.inr (hhi.antisymm (le_of_not_gt fun hup => hi ⟨hlt, hup⟩))
  apply (dimH_mono hSub).trans
  rw [dimH_iUnion]
  exact iSup_le fun i => (dimH_union _ _).trans_le
    (max_le (dimH_coordinate_level_le i (lower i)) (dimH_coordinate_level_le i (upper i)))

private theorem dimH_gluingCapPlanes_le {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (R c : ℝ) :
    dimH (gluingCapPlanes σ R c) ≤ ((n+1 : ℕ) : ℝ≥0∞) := by
  let i := σ (Fin.last n)
  have hGraph (s : ℝ) : dimH {x : Ambient ((n+1)+1) |
      x.ofLp (Fin.last (n+1)) = s * (x.ofLp i.castSucc + R)} ≤ ((n+1 : ℕ) : ℝ≥0∞) := by
    have hCoord : Differentiable ℝ (fun x : Ambient (n+1) => x.ofLp i) :=
      (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin (n+1) => ℝ) i).differentiable
    have h := dimH_graph_permute_le (Equiv.refl (Fin ((n+1)+1)))
      ((differentiable_const s).mul (hCoord.add (differentiable_const R)) :
        Differentiable ℝ (fun x : Ambient (n+1) => s * (x.ofLp i + R)))
    simpa only [permuteCoordinates_apply, Equiv.refl_apply, dropLast, WithLp.ofLp_toLp, Pi.mul_apply] using h
  unfold gluingCapPlanes
  exact (dimH_union _ _).trans_le (max_le (hGraph c) (hGraph (-c)))

/-- The base plane, the angular caps and seams, and the clipping box faces
together have Hausdorff dimension at most the old ambient dimension. -/
theorem dimH_gluing_flat_boundary_le {n : ℕ} (σ : Equiv.Perm (Fin (n+1)))
    (vertical : Fin (n+1)) (R c : ℝ) (lower upper : Fin ((n+1)+1) → ℝ) :
    dimH ((frontier (gluingBox lower upper) ∪ frontier (gluingHalfSpace vertical.castSucc)) ∪
      gluingCapPlanes σ R c) ≤ ((n+1 : ℕ) : ℝ≥0∞) := by
  rw [dimH_union, dimH_union]
  exact max_le (max_le (dimH_frontier_gluingBox_le _ _)
    (dimH_frontier_gluingHalfSpace_le _)) (dimH_gluingCapPlanes_le σ R c)


/-- For the literal protected gluing, the three explicit boundary pieces
carry the entire actual exit measure. The inherited lateral part projects
absolutely continuously to the old ordinary harmonic measure. -/
theorem protectedGluing_harmonic_boundary_cover {n : ℕ} (σ : Equiv.Perm (Fin (n+1)))
    (vertical : Fin (n+1)) {R c : ℝ} (hc : 0 < c)
    {G : Set (Ambient (n+1))} {A : Set (Ambient ((n+1)+1))}
    (lower upper : Fin ((n+1)+1) → ℝ) {p : Ambient ((n+1)+1)} {g : Ambient (n+1)}
    (hG : IsOpen G) (hA : IsOpen A) (hVertical : vertical ≠ σ (Fin.last n))
    (hGCore : gluingHalfSpace vertical ⊆ G)
    (hACore : gluingHalfSpace vertical.castSucc ⊆ A)
    (hGC : IsPreconnected G)
    (hGF : ∀ x ∈ G, ∀ᵐ γ ∂euclideanWiener _ x, exitTime G γ ≠ ⊤)
    (hg : g ∈ G) :
    let H := gluingHalfSpace vertical.castSucc
    let D := inheritedPrecursor σ vertical R c G
    let P := gluingBox lower upper
    let U := protectedGluing σ vertical R c G A lower upper
    let K := closure (D \ H)
    let J := closure (A \ H)
    let S := frontier A ∩ J
    let L := frontier U ∩ (K ∩ gluingSector σ R c)
    let F := (frontier P ∪ frontier H) ∪ gluingCapPlanes σ R c
    Disjoint K J → K ⊆ P → J ⊆ P → p ∈ U →
      harmonicMeasure U p ((S ∪ L) ∪ F)ᶜ = 0 ∧
      ((harmonicMeasure U p).restrict L).map (permutedSectorProjection σ R) ≪
        harmonicMeasure G g ∧ dimH F ≤ ((n+1 : ℕ) : ℝ≥0∞) := by
  dsimp only
  intro hDisj hK hJ hp
  obtain ⟨hU, _, hWL, _, hWinL, _, hL, _, _, _, hLWL, _, hPos, hCover⟩ :=
    protectedGluing_boundary_pieces σ vertical hc lower upper hG hA hVertical
      hGCore hACore hDisj hK hJ
  refine ⟨measure_mono_null (compl_subset_compl.mpr hCover)
      (harmonicMeasure_frontier_compl hU hp), ?_, dimH_gluing_flat_boundary_le σ vertical R c _ _⟩
  exact permutedSector_projected_harmonicMeasure_restrict_ac σ hU hWL hG hGC hGF
    hp hg hL hLWL hWinL (fun v hv => by
      rw [gluing_projectedRadius]
      exact Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos (hPos v hv) 2) (sq_nonneg _)))

/-- A positive-excess isolated active model carries its full upper dimension
on the closure of its lower perturbation. Outside that patch its boundary is
planar. -/
theorem gluing_active_patch_dimension_eq {n : ℕ}
    (vertical : Fin (n+1)) {A : Set (Ambient ((n+1)+1))}
    {q : Ambient ((n+1)+1)}
    (hA : IsOpen A) (hq : q ∈ A)
    (hCore : gluingHalfSpace vertical.castSucc ⊆ A)
    (hPos : ((n+1 : ℕ) : ℝ≥0∞) < upperHausdorffDimension (harmonicMeasure A q)) :
    let S := frontier A ∩ closure (A \ gluingHalfSpace vertical.castSucc)
    upperHausdorffDimension ((harmonicMeasure A q).restrict S) =
      upperHausdorffDimension (harmonicMeasure A q) := by
  dsimp only
  let H := gluingHalfSpace vertical.castSucc
  let S := frontier A ∩ closure (A \ H)
  let μ := harmonicMeasure A q
  let ν := μ.restrict Sᶜ
  have hS : MeasurableSet S := isClosed_frontier.measurableSet.inter
    isClosed_closure.measurableSet
  have hCover : frontier A ⊆ S ∪ frontier H := by
    intro v hv
    rcases frontier_subset_perturbation_union_core hCore hv with hvK | hvH
    · exact Or.inl ⟨hv, hvK⟩
    · exact Or.inr hvH
  have hν : ν (frontier H)ᶜ = 0 := by
    rw [Measure.restrict_apply isClosed_frontier.measurableSet.compl]
    apply measure_mono_null _ (harmonicMeasure_frontier_compl hA hq)
    rintro v ⟨hH, hs⟩ ha
    exact (hCover ha).elim hs hH
  have hTail : upperHausdorffDimension ν ≤ ((n+1 : ℕ) : ℝ≥0∞) :=
    (upperHausdorffDimension_le_dimH isClosed_frontier.measurableSet hν).trans
      (dimH_frontier_gluingHalfSpace_le vertical.castSucc)
  have hSplit : upperHausdorffDimension μ =
      max (upperHausdorffDimension (μ.restrict S)) (upperHausdorffDimension ν) := by
    rw [← upperHausdorffDimension_add, Measure.restrict_add_restrict_compl hS]
  rcases le_total (upperHausdorffDimension ν) (upperHausdorffDimension (μ.restrict S))
    with hLe | hGe
  · exact (hSplit.trans (max_eq_left hLe)).symm
  · exact (hPos.not_ge ((hSplit.trans (max_eq_right hGe)).trans_le hTail)).elim


/-- The actual clipped domain has the exact old clipped section when the
active perturbation misses the old plane and the appended box interval
contains zero. -/
theorem protectedGluing_zero_section {n : ℕ} (σ : Equiv.Perm (Fin (n+1)))
    (vertical : Fin (n+1)) {R c : ℝ} (hc : 0 < c)
    {G : Set (Ambient (n+1))} {A : Set (Ambient ((n+1)+1))}
    (lower upper : Fin ((n+1)+1) → ℝ)
    (hCore : gluingHalfSpace vertical ⊆ G)
    (hPos : ∀ x ∈ G, x ∉ gluingHalfSpace vertical → 0 < x.ofLp (σ (Fin.last n)) + R)
    (hActive : ∀ x : Ambient (n+1), planeEmbed x ∈ A → x ∈ gluingHalfSpace vertical)
    (hLower : lower (Fin.last (n+1)) < 0) (hUpper : 0 < upper (Fin.last (n+1))) :
    planeEmbed ⁻¹' protectedGluing σ vertical R c G A lower upper =
      G ∩ gluingBox (fun i => lower i.castSucc) (fun i => upper i.castSucc) := by
  ext x
  have hVert : planeEmbed x ∈ gluingHalfSpace vertical.castSucc ↔
      x ∈ gluingHalfSpace vertical := by
    change 0 < (planeEmbed x).ofLp vertical.castSucc ↔ 0 < x.ofLp vertical
    simp [planeEmbed]
  have hAngle : planeEmbed x ∈ gluingSector σ R c ↔ 0 < x.ofLp (σ (Fin.last n)) + R := by
    change |(planeEmbed x).ofLp (Fin.last (n+1))| <
      c * ((planeEmbed x).ofLp (σ (Fin.last n)).castSucc + R) ↔ _
    simp only [planeEmbed, WithLp.ofLp_toLp, Fin.snoc_last, Fin.snoc_castSucc,
      abs_zero, mul_pos_iff_of_pos_left hc]
  have hTrace : planeEmbed x ∈ inheritedPrecursor σ vertical R c G ∪ A ↔ x ∈ G := by
    change ((planeEmbed x ∈ gluingHalfSpace vertical.castSucc ∨
      (planeEmbed x ∈ gluingSector σ R c ∧ permutedSectorProjection σ R (planeEmbed x) ∈ G)) ∨
        planeEmbed x ∈ A) ↔ x ∈ G
    rw [hVert, hAngle]
    constructor
    · rintro ((hH | ⟨hR, hG⟩) | hA)
      · exact hCore hH
      · rwa [permutedSectorProjection_planeEmbed σ x hR] at hG
      · exact hCore (hActive x hA)
    · intro hG
      by_cases hH : x ∈ gluingHalfSpace vertical
      · exact Or.inl (Or.inl hH)
      · have hR := hPos x hG hH
        exact Or.inl (Or.inr ⟨hR, (permutedSectorProjection_planeEmbed σ x hR).symm ▸ hG⟩)
  have hBox : planeEmbed x ∈ gluingBox lower upper ↔
      x ∈ gluingBox (fun i => lower i.castSucc) (fun i => upper i.castSucc) := by
    change (∀ i, (planeEmbed x).ofLp i ∈ Ioo (lower i) (upper i)) ↔ _
    constructor
    · intro h i
      simpa only [planeEmbed, WithLp.ofLp_toLp, Fin.snoc_castSucc] using h i.castSucc
    · intro h i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [planeEmbed, WithLp.ofLp_toLp, Fin.snoc_last] using (show (0 : ℝ) ∈ Ioo (lower (Fin.last (n+1))) (upper (Fin.last (n+1))) from
          ⟨hLower, hUpper⟩)
      · simpa only [planeEmbed, WithLp.ofLp_toLp, Fin.snoc_castSucc] using h j
  exact and_congr hTrace hBox

/-- The radial values on the clipped box are uniformly bounded. This is
the bound required by the Lipschitz angular lift. -/
theorem exists_gluingBox_radius_bound {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (R : ℝ)
    (lower upper : Fin ((n+1)+1) → ℝ) :
    ∃ B : ℝ≥0, ∀ v ∈ gluingBox lower upper,
      permutedSectorRadius σ R (permutedSectorProjection σ R v) ≤ B := by
  have hRad : Continuous (permutedSectorRadius σ R ∘ permutedSectorProjection σ R) :=
    (((permutedSectorBase σ).continuous.fst).add continuous_const).comp
      (permutedSectorProjection σ R).continuous
  obtain ⟨b, hb⟩ := (isBounded_gluingBox lower upper).isCompact_closure.bddAbove_image
    hRad.continuousOn
  exact ⟨b.toNNReal, fun v hv => (hb ⟨v, subset_closure hv, rfl⟩).trans
    (Real.le_coe_toNNReal b)⟩

end

end ABG5
