module

public import ABG5.InheritedSector
public import Harmonic.CoordinateSymmetry
import Mathlib.Logic.Equiv.Option

/-!
# The selected radial coordinate of an inherited sector

A permutation of the old coordinates is extended by fixing the appended
coordinate. Brownian coordinate invariance transports the annular prefix
estimate to the conjugated sector projection with its original constant.
-/

@[expose] public section
namespace ABG5

open Harmonic MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

/-- Reindex Euclidean coordinates by reading coordinate `σ i` at position `i`. -/
def permuteCoordinates {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Ambient n ≃ₗᵢ[ℝ] Ambient n :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm

@[simp] theorem permuteCoordinates_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (x : Ambient n) (i : Fin n) :
    (permuteCoordinates σ x).ofLp i = x.ofLp (σ i) := rfl

@[simp] theorem permuteCoordinates_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permuteCoordinates σ).symm = permuteCoordinates σ.symm := by
  simp [permuteCoordinates]

/-- Extend a permutation of the old indices by fixing the appended index. -/
def extendCoordinatePerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  finSuccEquivLast.trans ((Equiv.optionCongr σ).trans finSuccEquivLast.symm)

@[simp] theorem extendCoordinatePerm_castSucc {n : ℕ} (σ : Equiv.Perm (Fin n))
    (i : Fin n) : extendCoordinatePerm σ i.castSucc = (σ i).castSucc := by
  simp [extendCoordinatePerm]

@[simp] theorem extendCoordinatePerm_last {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    extendCoordinatePerm σ (Fin.last n) = Fin.last n := by
  simp [extendCoordinatePerm]

/-- Extending a coordinate permutation commutes with the old zero section. -/
theorem permuteCoordinates_planeEmbed {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Ambient n) :
    permuteCoordinates (extendCoordinatePerm σ) (planeEmbed x) =
      planeEmbed (permuteCoordinates σ x) := by
  apply WithLp.ofLp_injective 2
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [planeEmbed]
  · simp [planeEmbed]

private theorem dropLast_permuteCoordinates {n : ℕ} (σ : Equiv.Perm (Fin n))
    (x : Ambient (n+1)) :
    dropLast (permuteCoordinates (extendCoordinatePerm σ) x) =
      permuteCoordinates σ (dropLast x) := by
  apply WithLp.ofLp_injective 2
  funext i
  simp [dropLast]

/-- A coordinate permutation as a continuous map. -/
def permutationMap {n : ℕ} (σ : Equiv.Perm (Fin n)) : C(Ambient n, Ambient n) :=
  ⟨permuteCoordinates σ, (permuteCoordinates σ).continuous⟩

private theorem measurable_postcompose {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [LocallyCompactSpace X] {m n : ℕ}
    (f : C(Ambient m, Ambient n)) : Measurable (fun w : C(X, Ambient m) => f.comp w) :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    f.continuous.measurable.comp (ContinuousMap.measurable_eval t)

private theorem measurable_readPrefix {m n : ℕ} (T : Time) (f : C(Ambient m, Ambient n)) :
    Measurable (fun w : Path (Ambient m) => (f.comp w).restrict (Icc (0 : Time) T)) :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    f.continuous.measurable.comp (ContinuousMap.measurable_eval (t : Time))

private theorem measurable_restrictPrefix {n : ℕ} (T : Time) :
    Measurable (fun w : Path (Ambient n) => w.restrict (Icc (0 : Time) T)) :=
  ContinuousMap.measurable_iff_eval.mpr fun t => ContinuousMap.measurable_eval (t : Time)

private theorem map_permuteCoordinates_euclideanWiener {n : ℕ} (σ : Equiv.Perm (Fin n))
    (x : Ambient n) :
    (euclideanWiener n x).map (fun w => (permutationMap σ).comp w) =
      euclideanWiener n (permuteCoordinates σ x) :=
  map_signedPath_euclideanWiener σ (fun _ => false) x

/-- The old chart whose radial coordinate is the selected old index
`σ (Fin.last n)`. -/
def permutedSectorBase {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) :
    Ambient (n+1) ≃L[ℝ] ℝ × Ambient n :=
  (permuteCoordinates σ).toContinuousLinearEquiv.trans (oldSectorCoordinates n)

@[simp] theorem permutedSectorBase_fst {n : ℕ} (σ : Equiv.Perm (Fin (n+1)))
    (x : Ambient (n+1)) : (permutedSectorBase σ x).1 = x.ofLp (σ (Fin.last n)) := rfl

/-- The meridional projection conjugated by the chosen old-coordinate
permutation and its extension. -/
def permutedSectorProjection {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (R : ℝ) :
    C(Ambient ((n+1)+1), Ambient (n+1)) :=
  (permutationMap σ.symm).comp ((sectorProjection n R).comp
    (permutationMap (extendCoordinatePerm σ)))

/-- Radius as a function of the old point in the chosen coordinates. -/
def permutedSectorRadius {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (R : ℝ)
    (x : Ambient (n+1)) : ℝ :=
  sectorRadius n R (permuteCoordinates σ x)

theorem permutedSectorRadius_eq {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (R : ℝ)
    (x : Ambient (n+1)) :
    permutedSectorRadius σ R x = x.ofLp (σ (Fin.last n)) + R := rfl

private theorem sectorCoordinates_extendCoordinatePerm {n : ℕ} (σ : Equiv.Perm (Fin (n+1)))
    (x : Ambient ((n+1)+1)) :
    sectorCoordinates (permutedSectorBase σ) x =
      sectorCoordinates (oldSectorCoordinates n) (permuteCoordinates (extendCoordinatePerm σ) x) := by
  apply Prod.ext
  · change oldSectorCoordinates n (permuteCoordinates σ (dropLast x)) =
      oldSectorCoordinates n (dropLast (permuteCoordinates (extendCoordinatePerm σ) x))
    rw [dropLast_permuteCoordinates]
  · change x.ofLp (Fin.last (n+1)) =
      (permuteCoordinates (extendCoordinatePerm σ) x).ofLp (Fin.last (n+1))
    simp

theorem permutedSectorProjection_apply {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (R : ℝ)
    (x : Ambient ((n+1)+1)) :
    permutedSectorProjection σ R x =
      (permutedSectorBase σ).symm (meridional R (sectorCoordinates (permutedSectorBase σ) x)) := by
  rw [sectorCoordinates_extendCoordinatePerm]
  change permuteCoordinates σ.symm
      ((oldSectorCoordinates n).symm (meridional R
        (sectorCoordinates (oldSectorCoordinates n) (permuteCoordinates (extendCoordinatePerm σ) x)))) = _
  rw [← permuteCoordinates_symm]
  rfl

/-- The projection is the identity on the old zero section where the
translated chosen coordinate is positive. -/
theorem permutedSectorProjection_planeEmbed {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) {R : ℝ}
    (x : Ambient (n+1)) (hx : 0 < x.ofLp (σ (Fin.last n)) + R) :
    permutedSectorProjection σ R (planeEmbed x) = x := by
  rw [permutedSectorProjection_apply, sectorCoordinates_planeEmbed,
    meridional_zero_of_axis_pos (permutedSectorBase σ x) hx]
  exact (permutedSectorBase σ).symm_apply_apply x

/-- A swap makes any chosen old index the radial coordinate. -/
theorem swapSectorBase_fst {n : ℕ} (i : Fin (n+1)) (x : Ambient (n+1)) :
    (permutedSectorBase (Equiv.swap i (Fin.last n)) x).1 = x.ofLp i := by simp

/-- The annular prefix inequality for a selected old radial coordinate.
The Gaussian comparison constant is invariant under the two permutations. -/
theorem permutedSector_annularPath_le {n : ℕ} (σ : Equiv.Perm (Fin (n+1)))
    (R : ℝ) {a b : ℝ} (ha : 0 < a) (x : Ambient ((n+1)+1)) (T : Time)
    (hx : permutedSectorRadius σ R (permutedSectorProjection σ R x) ∈ Icc a b) :
    (((euclideanWiener ((n+1)+1) x).map
      (fun w => ((permutedSectorProjection σ R).comp w).restrict (Icc (0 : Time) T))).restrict
        {w | ∀ t, permutedSectorRadius σ R (w t) ∈ Icc a b}) ≤
      ENNReal.ofReal (Real.sqrt (b / a) * Real.exp (7 * (T : ℝ) / a ^ 2)) •
        (euclideanWiener (n+1) (permutedSectorProjection σ R x)).map
          (fun w => w.restrict (Icc (0 : Time) T)) := by
  let P := permutationMap (extendCoordinatePerm σ)
  let Q := permutationMap σ.symm
  let p := sectorProjection n R
  let move (w : C(Icc (0 : Time) T, Ambient (n+1))) := Q.comp w
  let read (f : C(Ambient ((n+1)+1), Ambient (n+1))) (w : Path (Ambient ((n+1)+1))) :=
    (f.comp w).restrict (Icc (0 : Time) T)
  let readOld (w : Path (Ambient (n+1))) := w.restrict (Icc (0 : Time) T)
  let oldAnn : Set C(Icc (0 : Time) T, Ambient (n+1)) :=
    {w | ∀ t, sectorRadius n R (w t) ∈ Icc a b}
  let newAnn : Set C(Icc (0 : Time) T, Ambient (n+1)) :=
    {w | ∀ t, permutedSectorRadius σ R (w t) ∈ Icc a b}
  have hRad (z : Ambient (n+1)) : permutedSectorRadius σ R (Q z) = sectorRadius n R z := by
    change sectorRadius n R (permuteCoordinates σ (permuteCoordinates σ.symm z)) = _
    rw [← permuteCoordinates_symm]
    exact congrArg (sectorRadius n R) ((permuteCoordinates σ).apply_symm_apply z)
  have hAnnMeas : MeasurableSet newAnn := by
    have hContinuous : Continuous (permutedSectorRadius σ R) :=
      ((permutedSectorBase σ).continuous.fst).add continuous_const
    rw [show newAnn = ⋂ t, (fun w : C(Icc (0 : Time) T, Ambient (n+1)) =>
      permutedSectorRadius σ R (w t)) ⁻¹' Icc a b by ext; simp [newAnn]]
    exact (isClosed_iInter fun t =>
      isClosed_Icc.preimage (hContinuous.comp (continuous_eval_const t))).measurableSet
  have hAnn : move ⁻¹' newAnn = oldAnn := by
    ext w
    change (∀ t, permutedSectorRadius σ R (Q (w t)) ∈ Icc a b) ↔
      (∀ t, sectorRadius n R (w t) ∈ Icc a b)
    simp only [hRad]
  have hStart : sectorRadius n R (p (P x)) ∈ Icc a b := by
    change permutedSectorRadius σ R (Q (p (P x))) ∈ Icc a b at hx
    rwa [hRad] at hx
  have hMove := measurable_postcompose (X := Icc (0 : Time) T) Q
  have hNewLaw : (euclideanWiener ((n+1)+1) x).map
      (read (permutedSectorProjection σ R)) =
      ((euclideanWiener ((n+1)+1) (P x)).map (read p)).map move := by
    have hLaw : (euclideanWiener ((n+1)+1) x).map (fun w => P.comp w) =
        euclideanWiener ((n+1)+1) (P x) :=
      map_permuteCoordinates_euclideanWiener (extendCoordinatePerm σ) x
    rw [← hLaw, Measure.map_map (measurable_readPrefix T p) (measurable_postcompose P),
      Measure.map_map hMove ((measurable_readPrefix T p).comp (measurable_postcompose P))]
    rfl
  have hOldLaw : (euclideanWiener (n+1) (permutedSectorProjection σ R x)).map readOld =
      ((euclideanWiener (n+1) (p (P x))).map readOld).map move := by
    change (euclideanWiener (n+1) (Q (p (P x)))).map readOld = _
    have hLaw : (euclideanWiener (n+1) (p (P x))).map (fun w => Q.comp w) =
        euclideanWiener (n+1) (Q (p (P x))) :=
      map_permuteCoordinates_euclideanWiener σ.symm (p (P x))
    rw [← hLaw, Measure.map_map (measurable_restrictPrefix T) (measurable_postcompose Q),
      Measure.map_map hMove (measurable_restrictPrefix T)]
    rfl
  change ((euclideanWiener ((n+1)+1) x).map
    (read (permutedSectorProjection σ R))).restrict newAnn ≤
      ENNReal.ofReal (Real.sqrt (b / a) * Real.exp (7 * (T : ℝ) / a ^ 2)) •
        (euclideanWiener (n+1) (permutedSectorProjection σ R x)).map readOld
  rw [hNewLaw, Measure.restrict_map hMove hAnnMeas, hAnn, hOldLaw,
    ← Measure.map_smul _ hMove.aemeasurable]
  exact Measure.map_mono (sector_annularPath_le n R ha (P x) T hStart) hMove

/-- Annular prefix absolute continuity in any selected old radial
coordinate. -/
theorem permutedSector_annularPathAC {n : ℕ} (σ : Equiv.Perm (Fin (n+1)))
    (R : ℝ) {a b : ℝ} (ha : 0 < a) :
    AnnularPathAC (permutedSectorProjection σ R) (permutedSectorRadius σ R) a b :=
  fun x T hx => Measure.absolutelyContinuous_of_le_smul
    (permutedSector_annularPath_le σ R ha x T hx)


/-- Every old coordinate except the chosen radial one is unchanged by projection.
In particular any distinct vertical coordinate keeps its original value. -/
theorem permutedSectorProjection_other_coordinate {n : ℕ} (σ : Equiv.Perm (Fin (n+1)))
    (R : ℝ) (x : Ambient ((n+1)+1)) (i : Fin (n+1)) (hi : i ≠ σ (Fin.last n)) :
    (permutedSectorProjection σ R x).ofLp i = x.ofLp i.castSucc := by
  have hOld (v : Ambient ((n+1)+1)) (j : Fin (n+1)) (hj : j ≠ Fin.last n) :
      (sectorProjection n R v).ofLp j = v.ofLp j.castSucc := by
    revert hj
    refine Fin.lastCases (fun h => (h rfl).elim) (fun j _ => ?_) j
    have hTransverse :
        (oldSectorCoordinates n (sectorProjection n R v)).2 =
          (sectorCoordinates (oldSectorCoordinates n) v).1.2 := by
      change (oldSectorCoordinates n ((oldSectorCoordinates n).symm
        (meridional R (sectorCoordinates (oldSectorCoordinates n) v)))).2 = _
      rw [ContinuousLinearEquiv.apply_symm_apply]
      rfl
    exact congrArg (fun z : Ambient n => z.ofLp j) hTransverse
  have hi' : σ.symm i ≠ Fin.last n := by
    intro h
    apply hi
    simpa using congrArg σ h
  change (sectorProjection n R (permuteCoordinates (extendCoordinatePerm σ) x)).ofLp
    (σ.symm i) = _
  rw [hOld _ _ hi']
  simp

/-- The selected-coordinate comparison in the path interface for a general
sector chart. -/
theorem annularPathAC_permutedSectorBase {k : ℕ} (σ : Equiv.Perm (Fin (k+3)))
    (R : ℝ) {a b : ℝ} (ha : 0 < a) :
    AnnularPathAC (sectorProject (permutedSectorBase σ) R)
      (meridionalRadius (permutedSectorBase σ) R) a b := by
  have hProjection : sectorProject (permutedSectorBase σ) R = permutedSectorProjection σ R := by
    ext x : 1
    exact (permutedSectorProjection_apply σ R x).symm
  rw [hProjection]
  exact permutedSector_annularPathAC σ R ha

/-- The old-coordinate projection of the lateral harmonic measure has the
required absolute continuity for a selected radial coordinate. The lateral
window can be subdivided into annular windows around its positive-radius
points. -/
theorem permutedSector_projected_harmonicMeasure_restrict_ac {n : ℕ}
    (σ : Equiv.Perm (Fin (n+1))) {R : ℝ}
    {U W L : Set (Ambient ((n+1)+1))} {G : Set (Ambient (n+1))}
    {p : Ambient ((n+1)+1)} {g : Ambient (n+1)}
    (hU : IsOpen U) (hW : IsOpen W) (hG : IsOpen G) (hGc : IsPreconnected G)
    (hGF : ∀ x ∈ G, ∀ᵐ γ ∂euclideanWiener _ x, exitTime G γ ≠ ⊤)
    (hp : p ∈ U) (hg : g ∈ G) (hL : MeasurableSet L) (hLW : L ⊆ W)
    (hWindow : U ∩ W = permutedSectorProjection σ R ⁻¹' G ∩ W)
    (hPos : ∀ v ∈ L, 0 < permutedSectorRadius σ R (permutedSectorProjection σ R v)) :
    ((harmonicMeasure U p).restrict L).map (permutedSectorProjection σ R) ≪
      harmonicMeasure G g := by
  let project := permutedSectorProjection σ R
  let radius := permutedSectorRadius σ R
  let inner (j : ℕ) := 1 / ((j : ℝ) + 1)
  let outer (j : ℕ) := (j : ℝ) + 1
  let annulus (j : ℕ) := (radius ∘ project) ⁻¹' Ioo (inner j) (outer j)
  let window (j : ℕ) := W ∩ annulus j
  let patch (j : ℕ) := L ∩ annulus j
  have hRadius : Continuous radius := ((permutedSectorBase σ).continuous.fst).add continuous_const
  have hAnnulus (j : ℕ) : IsOpen (annulus j) :=
    isOpen_Ioo.preimage (hRadius.comp project.continuous)
  have hPatch (j : ℕ) : MeasurableSet (patch j) := hL.inter (hAnnulus j).measurableSet
  have hCover : L ⊆ ⋃ j, patch j := by
    intro v hv
    let r := radius (project v)
    have hr : 0 < r := hPos v hv
    obtain ⟨j, hj⟩ := exists_nat_gt (max r (1/r))
    have ht : max r (1/r) < outer j := hj.trans (by dsimp [outer]; linarith)
    have hInv : 1/r < outer j := (le_max_right r (1/r)).trans_lt ht
    have hOuter : r < outer j := (le_max_left r (1/r)).trans_lt ht
    have hInner : inner j < r := by
      change 1 / outer j < r
      exact (div_lt_iff₀ (hr.trans hOuter)).2 (mul_comm (outer j) r ▸ (div_lt_iff₀ hr).1 hInv)
    exact mem_iUnion.2 ⟨j, hv, hInner, hOuter⟩
  have hAC (j : ℕ) : ((harmonicMeasure U p).restrict (patch j)).map project ≪
      harmonicMeasure G g := by
    have hInner : 0 < inner j := by dsimp [inner]; positivity
    have hWindow' : U ∩ window j = project ⁻¹' G ∩ window j := by
      simpa only [window, ← inter_assoc] using congrArg (fun A => A ∩ annulus j) hWindow
    exact projected_harmonicMeasure_restrict_ac_of_annular_path (Nat.succ_pos n) hRadius
      (permutedSector_annularPathAC σ R hInner)
      hU (hW.inter (hAnnulus j)) hG hGc hGF hp hg (hPatch j)
      (fun _ h => ⟨hLW h.1, h.2⟩) hWindow' inter_subset_right
  refine Measure.AbsolutelyContinuous.mk fun E hE hZero => ?_
  have hm := project.continuous.measurable
  rw [Measure.map_apply hm hE, Measure.restrict_apply (hE.preimage hm)]
  have hNull (j : ℕ) : harmonicMeasure U p (project ⁻¹' E ∩ patch j) = 0 := by
    have h := hAC j hZero
    rwa [Measure.map_apply hm hE, Measure.restrict_apply (hE.preimage hm)] at h
  apply measure_mono_null _ (measure_iUnion_null_iff.mpr hNull)
  rintro v ⟨hvE, hvL⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hCover hvL)
  exact mem_iUnion.2 ⟨j, hvE, hj⟩

end

end ABG5
