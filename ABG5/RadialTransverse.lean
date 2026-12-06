module

public import ABG5.RadialPath
public import ABG5.SectorSection
import Harmonic.IndependentCoordinate
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Independent transverse coordinates in the sector projection
-/

@[expose] public section

namespace ABG5

open Harmonic MeasureTheory Set
open scoped ENNReal

noncomputable section

private def ambientHead (n k : ℕ) : C(Ambient (n+k), Ambient n) :=
  ⟨fun x => WithLp.toLp 2 (fun i : Fin n => x.ofLp (Fin.castAdd k i)),
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
      PiLp.continuous_apply 2 (fun _ : Fin (n+k) => ℝ) (Fin.castAdd k i))⟩

private def ambientTail (n k : ℕ) : C(Ambient (n+k), Ambient k) :=
  ⟨fun x => WithLp.toLp 2 (fun i : Fin k => x.ofLp (Fin.natAdd n i)),
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
      PiLp.continuous_apply 2 (fun _ : Fin (n+k) => ℝ) (Fin.natAdd n i))⟩

private theorem measurable_compPath {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SecondCountableTopology Y] [RegularSpace Y] [MeasurableSpace X]
    [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] (f : C(X, Y)) :
    Measurable (fun p : Path X => f.comp p) :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    f.continuous.measurable.comp (ContinuousMap.measurable_eval t)

/-- The first `n` and final `k` coordinates of a Euclidean Wiener path are
independent Euclidean Wiener paths with their corresponding initial values. -/
private theorem wiener_split_prod (n k : ℕ) (pole : Ambient (n+k)) :
    (euclideanWiener (n+k) pole).map (fun p => ((ambientHead n k).comp p, (ambientTail n k).comp p)) =
      (euclideanWiener n (ambientHead n k pole)).prod (euclideanWiener k (ambientTail n k pole)) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n ⊕ Fin k => Path ℝ)
    (finSumFinEquiv (m := n) (n := k)).symm
  let split := e.trans (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin k => Path ℝ))
  have hSplit : (coordinateWiener (n+k)).map split =
      (coordinateWiener n).prod (coordinateWiener k) :=
    ((measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin k => wienerMeasure)).comp
      (measurePreserving_piCongrLeft (fun _ : Fin n ⊕ Fin k => wienerMeasure)
        (finSumFinEquiv (m := n) (n := k)).symm)).map_eq
  let f := Prod.map (assemblePaths (ambientHead n k pole)) (assemblePaths (ambientTail n k pole))
  have hf : Measurable f := (measurable_assemblePaths _).prodMap (measurable_assemblePaths _)
  have hcomm :
      (fun p => ((ambientHead n k).comp p, (ambientTail n k).comp p)) ∘ assemblePaths pole =
        f ∘ split := by
    funext paths
    apply Prod.ext
    · ext t i
      change pole.ofLp (Fin.castAdd k i) + paths (Fin.castAdd k i) t =
        pole.ofLp (Fin.castAdd k i) + e paths (Sum.inl i) t
      have hi := MeasurableEquiv.piCongrLeft_apply_apply
        (finSumFinEquiv (m := n) (n := k)).symm
        (β := fun _ => Path ℝ) paths (finSumFinEquiv (Sum.inl i))
      rw [Equiv.symm_apply_apply] at hi
      rw [show e paths (Sum.inl i) = paths (finSumFinEquiv (Sum.inl i)) from hi,
        finSumFinEquiv_apply_left]
    · ext t i
      change pole.ofLp (Fin.natAdd n i) + paths (Fin.natAdd n i) t =
        pole.ofLp (Fin.natAdd n i) + e paths (Sum.inr i) t
      have hi := MeasurableEquiv.piCongrLeft_apply_apply
        (finSumFinEquiv (m := n) (n := k)).symm
        (β := fun _ => Path ℝ) paths (finSumFinEquiv (Sum.inr i))
      rw [Equiv.symm_apply_apply] at hi
      rw [show e paths (Sum.inr i) = paths (finSumFinEquiv (Sum.inr i)) from hi,
        finSumFinEquiv_apply_right]
  rw [euclideanWiener_eq_map, Measure.map_map
    ((measurable_compPath _).prodMk (measurable_compPath _)) (measurable_assemblePaths _),
    hcomm, ← Measure.map_map hf split.measurable, hSplit]
  change ((coordinateWiener n).prod (coordinateWiener k)).map
    (Prod.map (assemblePaths _) (assemblePaths _)) = _
  rw [← Measure.map_prod_map _ _ (measurable_assemblePaths _) (measurable_assemblePaths _),
    euclideanWiener_eq_map, euclideanWiener_eq_map]

private def translateSpace {n : ℕ} (c : Ambient n) : C(Ambient n, Ambient n) :=
  ⟨fun x => c+x, continuous_const.add continuous_id⟩

private theorem wiener_translate {n : ℕ} (p c : Ambient n) :
    (euclideanWiener n p).map (fun w => (translateSpace c).comp w) =
      euclideanWiener n (c+p) := by
  rw [euclideanWiener_eq_map, Measure.map_map (measurable_compPath _) (measurable_assemblePaths _),
    euclideanWiener_eq_map]
  congr 1
  funext paths
  ext t i
  exact (add_assoc _ _ _).symm

/-- The meridional map in the old Euclidean coordinates. -/
def sectorProjection (n : ℕ) (R : ℝ) : C(Ambient ((n+1)+1), Ambient (n+1)) :=
  ⟨fun x => (oldSectorCoordinates n).symm (meridional R (sectorCoordinates (oldSectorCoordinates n) x)),
    (oldSectorCoordinates n).symm.continuous.comp
      ((continuous_meridional R).comp (sectorCoordinates (oldSectorCoordinates n)).continuous)⟩

/-- The physical radius corresponding to a point of the meridional section. -/
def sectorRadius (n : ℕ) (R : ℝ) (x : Ambient (n+1)) : ℝ :=
  (oldSectorCoordinates n x).1 + R

private theorem continuous_sectorRadius (n : ℕ) (R : ℝ) :
    Continuous (sectorRadius n R) :=
  ((oldSectorCoordinates n).continuous.fst).add continuous_const

private def sectorPlaneShift (R : ℝ) : Ambient 2 :=
  WithLp.toLp 2 ![R, 0]

private def sectorPlanePoint (n : ℕ) (R : ℝ) : C(Ambient ((n+1)+1), Ambient 2) :=
  (translateSpace (sectorPlaneShift R)).comp (ambientTail n 2)

private theorem sectorProjection_eq (n : ℕ) (R : ℝ) (x : Ambient ((n+1)+1)) :
    sectorProjection n R x =
      (oldSectorCoordinates n).symm (planarRadius (planarCoordinates (sectorPlanePoint n R x)) - R,
        ambientHead n 2 x) := by
  have h0 : Fin.natAdd n (0 : Fin 2) = (Fin.last n).castSucc := by
    apply Fin.ext
    simp
  have h1 : Fin.natAdd n (1 : Fin 2) = Fin.last (n+1) := by
    apply Fin.ext
    simp
  change (oldSectorCoordinates n).symm
    (Real.sqrt (((x.ofLp (Fin.last n).castSucc) + R)^2 + (x.ofLp (Fin.last (n+1)))^2) - R,
      ABG5.dropLast (ABG5.dropLast x)) =
    (oldSectorCoordinates n).symm
    (Real.sqrt ((R + x.ofLp (Fin.natAdd n (0 : Fin 2)))^2 +
        ((0 : ℝ) + x.ofLp (Fin.natAdd n (1 : Fin 2)))^2) - R,
      ambientHead n 2 x)
  rw [h0, h1, zero_add, add_comm R]
  rfl

private theorem sectorRadius_project (n : ℕ) (R : ℝ) (x : Ambient ((n+1)+1)) :
    sectorRadius n R (sectorProjection n R x) = planarRadius (planarCoordinates (sectorPlanePoint n R x)) := by
  rw [sectorProjection_eq, sectorRadius, ContinuousLinearEquiv.apply_symm_apply]
  exact sub_add_cancel _ _

private theorem sectorProjection_dropLast (n : ℕ) (R : ℝ) (x : Ambient ((n+1)+1)) :
    Harmonic.dropLast (sectorProjection n R x) = ambientHead n 2 x := by
  have he (y : Ambient (n+1)) : (oldSectorCoordinates n y).2 = Harmonic.dropLast y := rfl
  rw [← he, sectorProjection_eq, ContinuousLinearEquiv.apply_symm_apply]

/-- The translated physical plane and the unchanged transverse coordinates
carry independent Wiener laws. -/
private theorem sectorWiener_split (n : ℕ) (R : ℝ) (x : Ambient ((n+1)+1)) :
    (euclideanWiener ((n+1)+1) x).map
      (fun p => ((ambientHead n 2).comp p, (sectorPlanePoint n R).comp p)) =
      (euclideanWiener n (ambientHead n 2 x)).prod
        (euclideanWiener 2 (sectorPlanePoint n R x)) := by
  let F := Prod.map (@id (Path (Ambient n)))
    (fun p : Path (Ambient 2) => (translateSpace (sectorPlaneShift R)).comp p)
  have hF : Measurable F := measurable_id.prodMap (measurable_compPath _)
  have hs := (measurable_compPath (ambientHead n 2)).prodMk
    (measurable_compPath (ambientTail n 2))
  have hcomp :
      (fun p => ((ambientHead n 2).comp p, (sectorPlanePoint n R).comp p)) =
        F ∘ (fun p => ((ambientHead n 2).comp p, (ambientTail n 2).comp p)) := by
    funext p
    refine Prod.ext ?_ ?_
    · rfl
    · ext t
      rfl
  rw [hcomp, ← Measure.map_map hF hs, wiener_split_prod,
    ← Measure.map_prod_map _ _ measurable_id (measurable_compPath _), Measure.map_id,
    wiener_translate]
  rfl

private def readWindow {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (T : Time) (w : Path X) : C(timeWindow T, Y) :=
  (f.comp w).restrict (Icc 0 T)

private def restrictionWindow {X : Type*} [TopologicalSpace X] (T : Time)
    (w : Path X) : C(timeWindow T, X) := w.restrict (Icc 0 T)

private theorem measurable_restrictionWindow {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [RegularSpace X] [MeasurableSpace X] [BorelSpace X]
    (T : Time) : Measurable (restrictionWindow (X := X) T) :=
  ContinuousMap.measurable_iff_eval.mpr fun t => ContinuousMap.measurable_eval (t : Time)

private def shiftedLastWindow {n : ℕ} (R : ℝ) (T : Time) (w : Path (Ambient (n+1))) :
    C(timeWindow T, ℝ) :=
  ⟨fun t => R + (w t).ofLp (Fin.last n),
    continuous_const.add ((PiLp.continuous_apply 2 (fun _ : Fin (n+1) => ℝ) (Fin.last n)).comp
      (w.continuous.comp continuous_subtype_val))⟩

private theorem measurable_shiftedLastWindow (n : ℕ) (R : ℝ) (T : Time) :
    Measurable (@shiftedLastWindow n R T) :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    measurable_const.add ((PiLp.continuous_apply 2 (fun _ : Fin (n+1) => ℝ) (Fin.last n)).measurable.comp
      (ContinuousMap.measurable_eval (t : Time)))

private theorem wiener_lastWindow_prod (n : ℕ) (p : Ambient (n+1)) (R : ℝ) (T : Time) :
    (euclideanWiener (n+1) p).map
      (fun w => (restrictionWindow T (Harmonic.dropPath w), shiftedLastWindow R T w)) =
      ((euclideanWiener n (Harmonic.dropLast p)).map (restrictionWindow T)).prod
        (wienerMeasure.map (scalarWindow (R + p.ofLp (Fin.last n)) T)) := by
  let f := Prod.map (restrictionWindow (X := Ambient n) T)
    (scalarWindow (R + p.ofLp (Fin.last n)) T)
  have hf : Measurable f := (measurable_restrictionWindow T).prodMap (measurable_scalarWindow _ _)
  have hs := (Harmonic.measurable_dropPath n).prodMk (Harmonic.measurable_lastNoise p)
  have hcomm : (fun w => (restrictionWindow T (Harmonic.dropPath w), shiftedLastWindow R T w)) =
      f ∘ (fun w => (Harmonic.dropPath w, Harmonic.lastNoise p w)) := by
    funext w
    refine Prod.ext ?_ ?_
    · rfl
    ext t
    change R + (w t).ofLp (Fin.last n) =
      (R + p.ofLp (Fin.last n)) + ((w t).ofLp (Fin.last n) - p.ofLp (Fin.last n))
    ring
  rw [hcomm, ← Measure.map_map hf hs, Harmonic.wiener_last_independent,
    ← Measure.map_prod_map _ _ (measurable_restrictionWindow T) (measurable_scalarWindow _ _)]

/-- Reassemble the scalar radial coordinate and the transverse path in
the old Euclidean coordinates. -/
private def sectorMergeWindow (n : ℕ) (R : ℝ) (T : Time)
    (v : C(timeWindow T, Ambient n) × C(timeWindow T, ℝ)) :
    C(timeWindow T, Ambient (n+1)) :=
  ⟨fun t => (oldSectorCoordinates n).symm (v.2 t - R, v.1 t),
    (oldSectorCoordinates n).symm.continuous.comp
      ((v.2.continuous.sub continuous_const).prodMk v.1.continuous)⟩

private theorem measurable_sectorMergeWindow (n : ℕ) (R : ℝ) (T : Time) :
    Measurable (sectorMergeWindow n R T) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (oldSectorCoordinates n).symm.continuous.measurable.comp
    (((ContinuousMap.measurable_eval t).comp measurable_snd).sub measurable_const |>.prodMk
      ((ContinuousMap.measurable_eval t).comp measurable_fst))

private theorem sectorRadius_merge (n : ℕ) (R : ℝ) (T : Time)
    (v : C(timeWindow T, Ambient n) × C(timeWindow T, ℝ)) (t : timeWindow T) :
    sectorRadius n R (sectorMergeWindow n R T v t) = v.2 t := by
  change ((oldSectorCoordinates n)
    ((oldSectorCoordinates n).symm (v.2 t - R, v.1 t))).1 + R = v.2 t
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact sub_add_cancel _ _

private theorem wiener_sectorProjection_prod (n : ℕ) (R : ℝ) (T : Time)
    (x : Ambient ((n+1)+1)) :
    (euclideanWiener ((n+1)+1) x).map (readWindow (sectorProjection n R) T) =
      (((euclideanWiener n (ambientHead n 2 x)).map (restrictionWindow T)).prod
        ((euclideanWiener 2 (sectorPlanePoint n R x)).map (radialWindow T))).map
          (sectorMergeWindow n R T) := by
  let split := fun p : Path (Ambient ((n+1)+1)) =>
    ((ambientHead n 2).comp p, (sectorPlanePoint n R).comp p)
  let read := Prod.map (restrictionWindow (X := Ambient n) T) (radialWindow T)
  have hs : Measurable split :=
    (measurable_compPath _).prodMk (measurable_compPath _)
  have hr : Measurable read :=
    (measurable_restrictionWindow T).prodMap (measurable_radialWindow T)
  have hcomm : readWindow (sectorProjection n R) T =
      sectorMergeWindow n R T ∘ (read ∘ split) := by
    funext w
    apply ContinuousMap.ext
    intro t
    exact sectorProjection_eq n R (w t)
  rw [hcomm, ← Measure.map_map (measurable_sectorMergeWindow n R T) (hr.comp hs),
    ← Measure.map_map hr hs]
  change (((euclideanWiener ((n+1)+1) x).map (fun p =>
    ((ambientHead n 2).comp p, (sectorPlanePoint n R).comp p))).map read).map _ = _
  rw [sectorWiener_split, ← Measure.map_prod_map _ _
    (measurable_restrictionWindow T) (measurable_radialWindow T)]

private theorem wiener_sectorComparison_prod (n : ℕ) (R : ℝ) (T : Time)
    (x : Ambient ((n+1)+1)) :
    (euclideanWiener (n+1) (sectorProjection n R x)).map (restrictionWindow T) =
      (((euclideanWiener n (ambientHead n 2 x)).map (restrictionWindow T)).prod
        (wienerMeasure.map (scalarWindow (sectorRadius n R (sectorProjection n R x)) T))).map
          (sectorMergeWindow n R T) := by
  let split := fun w : Path (Ambient (n+1)) =>
    (restrictionWindow T (Harmonic.dropPath w), shiftedLastWindow R T w)
  have hs : Measurable split :=
    ((measurable_restrictionWindow T).comp (Harmonic.measurable_dropPath n)).prodMk
      (measurable_shiftedLastWindow n R T)
  have hcomm : restrictionWindow (X := Ambient (n+1)) T = sectorMergeWindow n R T ∘ split := by
    funext w
    apply ContinuousMap.ext
    intro t
    change w t = (oldSectorCoordinates n).symm
      (R + (w t).ofLp (Fin.last n) - R, Harmonic.dropLast (w t))
    rw [add_comm R, add_sub_cancel_right]
    exact ((oldSectorCoordinates n).symm_apply_apply (w t)).symm
  rw [hcomm, ← Measure.map_map (measurable_sectorMergeWindow n R T) hs]
  change (((euclideanWiener (n+1) (sectorProjection n R x)).map (fun w =>
    (restrictionWindow T (Harmonic.dropPath w), shiftedLastWindow R T w))).map _) = _
  rw [wiener_lastWindow_prod, sectorProjection_dropLast]
  congr 4
  exact add_comm _ _

/-- The planar annular comparison extends with the same constant through
the independent transverse coordinates to the Euclidean sector projection. -/
theorem sector_annularPath_le (n : ℕ) (R : ℝ) {a b : ℝ} (ha : 0 < a)
    (x : Ambient ((n+1)+1)) (T : Time) (hx : sectorRadius n R (sectorProjection n R x) ∈ Icc a b) :
    (((euclideanWiener ((n+1)+1) x).map
      (fun p => ((sectorProjection n R).comp p).restrict (Icc (0 : Time) T))).restrict
        {p | ∀ t, sectorRadius n R (p t) ∈ Icc a b}) ≤
      ENNReal.ofReal (Real.sqrt (b / a) * Real.exp (7 * (T : ℝ) / a ^ 2)) •
        (euclideanWiener (n+1) (sectorProjection n R x)).map
          (fun p => p.restrict (Icc (0 : Time) T)) := by
  let E : Set C(timeWindow T, ℝ) := {p | ∀ t, p t ∈ Icc a b}
  let F : Set C(timeWindow T, Ambient (n+1)) := {p | ∀ t, sectorRadius n R (p t) ∈ Icc a b}
  let μ := (euclideanWiener n (ambientHead n 2 x)).map (restrictionWindow T)
  let ρ := (euclideanWiener 2 (sectorPlanePoint n R x)).map (radialWindow T)
  let ν := wienerMeasure.map (scalarWindow (sectorRadius n R (sectorProjection n R x)) T)
  let c := ENNReal.ofReal (Real.sqrt (b / a) * Real.exp (7 * (T : ℝ) / a ^ 2))
  have hradius := sectorRadius_project n R x
  have hρ : ρ.restrict E ≤ c • ν := by
    have hx' : planarRadius (planarCoordinates (sectorPlanePoint n R x)) ∈ Icc a b := by rwa [← hradius]
    have h := euclideanWiener_radialPath_le_scalar (sectorPlanePoint n R x) T ha hx'
    change ρ.restrict E ≤ c • (wienerMeasure.map
      (scalarWindow (planarRadius (planarCoordinates (sectorPlanePoint n R x))) T)) at h
    rw [← hradius] at h
    exact h
  have hF : MeasurableSet F := by
    have he : F = ⋂ t : timeWindow T, (fun p : C(timeWindow T, Ambient (n+1)) =>
        sectorRadius n R (p t)) ⁻¹' Icc a b := by
      ext p
      simp [F]
    rw [he]
    apply IsClosed.measurableSet
    exact isClosed_iInter fun t =>
      isClosed_Icc.preimage ((continuous_sectorRadius n R).comp (continuous_eval_const t))
  have hPre : sectorMergeWindow n R T ⁻¹' F = univ ×ˢ E := by
    ext p
    simp [F, E, sectorRadius_merge]
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_restrictionWindow T).aemeasurable).mpr
      inferInstance
  have : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_radialWindow T).aemeasurable).mpr
      inferInstance
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (measurable_scalarWindow _ _).aemeasurable).mpr
      inferInstance
  have : IsFiniteMeasure (c • ν) := ν.smul_finite ENNReal.ofReal_ne_top
  change ((euclideanWiener ((n+1)+1) x).map (readWindow (sectorProjection n R) T)).restrict F ≤
    c • (euclideanWiener (n+1) (sectorProjection n R x)).map (restrictionWindow T)
  rw [wiener_sectorProjection_prod, wiener_sectorComparison_prod]
  change ((μ.prod ρ).map (sectorMergeWindow n R T)).restrict F ≤
    c • (μ.prod ν).map (sectorMergeWindow n R T)
  have hm := measurable_sectorMergeWindow n R T
  rw [Measure.restrict_map hm hF, hPre, ← Measure.prod_restrict, Measure.restrict_univ,
    ← Measure.map_smul c hm.aemeasurable, ← Measure.prod_smul_right]
  exact Measure.map_mono (Measure.prod_mono le_rfl hρ) hm

/-- The projected Wiener law, restricted to staying in the closed annulus,
is absolutely continuous with respect to the old Euclidean Wiener law. -/
theorem sector_annularPathAC (n : ℕ) (R : ℝ) {a b : ℝ} (ha : 0 < a) :
    ∀ (x : Ambient ((n+1)+1)) (T : Time), sectorRadius n R (sectorProjection n R x) ∈ Icc a b →
      (((euclideanWiener ((n+1)+1) x).map
        (fun p => ((sectorProjection n R).comp p).restrict (Icc (0 : Time) T))).restrict
          {p | ∀ t, sectorRadius n R (p t) ∈ Icc a b}) ≪
        (euclideanWiener (n+1) (sectorProjection n R x)).map
          (fun p => p.restrict (Icc (0 : Time) T)) :=
  fun x T hx => Measure.absolutelyContinuous_of_le_smul (sector_annularPath_le n R ha x T hx)

end

end ABG5
