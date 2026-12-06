module

public import ABG5.Projection
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section
namespace ABG5
open Filter Harmonic Set ProbabilityTheory MeasureTheory
open scoped ENNReal

/-- The extra Brownian coordinate at a base-measurable positive time,
kept next to the specified base exit location. -/
noncomputable def transverseLaw {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) (x : Ω → X) (τ : Ω → Time) (c : ℝ) : Measure (X × ℝ) :=
  (μ.prod wienerMeasure).map fun z => (x z.1, c + z.2 (τ z.1))

theorem transverse_null_iff {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) (x : Ω → X) (hx : Measurable x) (τ : Ω → Time) (hτ : Measurable τ)
    (hpos : ∀ᵐ w ∂μ, τ w ≠ 0) (c : ℝ) {S : Set (X × ℝ)} (hS : MeasurableSet S) :
    transverseLaw μ x τ c S = 0 ↔ ((μ.map x).prod volume) S = 0 := by
  let out := fun z : Ω × Path ℝ => (x z.1, c + z.2 (τ z.1))
  have hmo : Measurable out := (hx.comp measurable_fst).prodMk (measurable_const.add
    (continuous_eval.measurable.comp (measurable_snd.prodMk (hτ.comp measurable_fst))))
  rw [transverseLaw, Measure.map_apply hmo hS, Measure.measure_prod_null (hmo hS),
    Measure.measure_prod_null hS]
  change (∀ᵐ w ∂μ, wienerMeasure (Prod.mk w ⁻¹' out ⁻¹' S) = 0) ↔
    (∀ᵐ v ∂μ.map x, volume (Prod.mk v ⁻¹' S) = 0)
  rw [ae_map_iff hx.aemeasurable]
  · apply Filter.eventually_congr
    filter_upwards [hpos] with w hw
    have heval := isBrownianReal_wiener.toIsPreBrownianReal.hasLaw_eval (τ w)
    have hAdd : Measurable (fun u : ℝ => c+u) := by fun_prop
    have hEval : Measurable (fun z : Path ℝ => z (τ w)) := ContinuousMap.measurable_eval _
    have hsEval : Measurable (fun z : Path ℝ => c+z (τ w)) := hAdd.comp hEval
    have hmap : wienerMeasure.map (fun z : Path ℝ => c + z (τ w)) = gaussianReal c (τ w) := by
      rw [show (fun z : Path ℝ => c + z (τ w)) =
        (fun u : ℝ => c + u) ∘ (fun z : Path ℝ => z (τ w)) from rfl,
        ← Measure.map_map hAdd hEval,
        heval.map_eq, gaussianReal_map_const_add, zero_add]
    let A := Prod.mk (x w) ⁻¹' S
    have hA : MeasurableSet A := hS.preimage (measurable_const.prodMk measurable_id)
    change wienerMeasure ((fun z : Path ℝ => c + z (τ w)) ⁻¹' A) = 0 ↔ volume A = 0
    rw [← Measure.map_apply hsEval hA, hmap]
    exact ⟨fun h => gaussianReal_absolutelyContinuous' c hw h,
      fun h => gaussianReal_absolutelyContinuous c hw h⟩
  · exact (measurable_measure_prodMk_left (ν := volume) hS) (measurableSet_singleton 0)

/-- The last-coordinate noise starts from zero, independently of the full
meridional path. -/
def lastNoise {n : ℕ} (p : Ambient (n+1)) (w : Path (Ambient (n+1))) : Path ℝ :=
  ⟨fun t => (w t).ofLp (Fin.last n) - p.ofLp (Fin.last n),
    ((PiLp.continuous_apply 2 (fun _ : Fin (n+1) => ℝ) (Fin.last n)).comp w.continuous).sub
      continuous_const⟩

theorem measurable_lastNoise {n : ℕ} (p : Ambient (n+1)) : Measurable (lastNoise p) :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    (((PiLp.continuous_apply 2 (fun _ : Fin (n+1) => ℝ) (Fin.last n)).measurable.comp
      (ContinuousMap.measurable_eval t)).sub measurable_const)

theorem wiener_last_independent {n : ℕ} (p : Ambient (n+1)) :
    (euclideanWiener (n+1) p).map (fun w => (dropPath w, lastNoise p w)) =
      (euclideanWiener n (dropLast p)).prod wienerMeasure := by
  let split := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Path ℝ) (Fin.last n)
  let f := fun z : Path ℝ × ScalarPaths n => (assemblePaths (dropLast p) z.2, z.1)
  have hsplit : (coordinateWiener (n+1)).map split = wienerMeasure.prod (coordinateWiener n) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => wienerMeasure) (Fin.last n)).map_eq
  have hf : Measurable f := ((measurable_assemblePaths _).comp measurable_snd).prodMk measurable_fst
  have hcomm : (fun w => (dropPath w, lastNoise p w)) ∘ assemblePaths p = f ∘ split := by
    funext a
    apply Prod.ext
    · ext t i
      change p.ofLp i.castSucc + a i.castSucc t =
        p.ofLp i.castSucc + a ((Fin.last n).succAbove i) t
      rw [Fin.succAbove_last_apply]
    · ext t
      change p.ofLp (Fin.last n) + a (Fin.last n) t - p.ofLp (Fin.last n) = a (Fin.last n) t
      abel
  rw [euclideanWiener_eq_map, Measure.map_map
    ((measurable_dropPath n).prodMk (measurable_lastNoise p)) (measurable_assemblePaths _),
    hcomm, ← Measure.map_map hf split.measurable, hsplit]
  change ((wienerMeasure.prod (coordinateWiener n)).map
    (Prod.map (assemblePaths (dropLast p)) id ∘ Prod.swap)) = _
  rw [← Measure.map_map ((measurable_assemblePaths _).prodMap measurable_id) measurable_swap,
    Measure.prod_swap, ← Measure.map_prod_map _ _ (measurable_assemblePaths _) measurable_id,
    Measure.map_id, euclideanWiener_eq_map]

def splitPoint {n : ℕ} (v : Ambient (n+1)) : Ambient n × ℝ :=
  (dropLast v, v.ofLp (Fin.last n))

theorem measurable_splitPoint (n : ℕ) : Measurable (@splitPoint n) :=
  (continuous_dropLast n).measurable.prodMk
    (PiLp.continuous_apply 2 (fun _ : Fin (n+1) => ℝ) (Fin.last n)).measurable

/-- Every Borel set has equal null status for the actual finite-pole exit law
of an infinite Cartesian cylinder and the product of the old exit law with
transverse Lebesgue measure. The cylinder itself is unbounded. -/
theorem harmonic_cylinder_null_iff_open {n : ℕ} (p : Ambient (n+1))
    {D : Set (Ambient n)} (hD : IsOpen D) (hp : dropLast p ∈ D)
    {S : Set (Ambient n × ℝ)} (hS : MeasurableSet S) :
    harmonicMeasure (dropLast ⁻¹' D) p (splitPoint ⁻¹' S) = 0 ↔
      ((harmonicMeasure D (dropLast p)).prod volume) S = 0 := by
  let W := euclideanWiener n (dropLast p)
  let W' := euclideanWiener (n+1) p
  let τ := fun w : Path (Ambient n) => (exitTime D w).toNNReal
  let X := exitPoint D
  let c := p.ofLp (Fin.last n)
  let split := fun w : Path (Ambient (n+1)) => (dropPath w, lastNoise p w)
  let obs := fun z : Path (Ambient n) × Path ℝ => (X z.1, c+z.2 (τ z.1))
  have hX : Measurable X := measurable_exitPoint hD
  have hτ : Measurable τ := ENNReal.measurable_toNNReal.comp (measurable_exitTime hD)
  have hspl : Measurable split := (measurable_dropPath n).prodMk (measurable_lastNoise p)
  have hobs : Measurable obs := (hX.comp measurable_fst).prodMk (measurable_const.add
    (continuous_eval.measurable.comp (measurable_snd.prodMk (hτ.comp measurable_fst))))
  let G := {w : Path (Ambient n) | exitTime D w ≠ ⊤}
  have hG : MeasurableSet G := measurableSet_finiteExit hD
  let μ := W.restrict G
  have hst : ∀ᵐ w ∂μ, w 0 = dropLast p :=
    ae_mono Measure.restrict_le_self (euclideanWiener_ae_start (dropLast p))
  have hpos : ∀ᵐ w ∂μ, τ w ≠ 0 := by
    filter_upwards [ae_restrict_mem hG,hst] with w hf hw
    change exitTime D w ≠ ⊤ at hf
    have hz : exitTime D w ≠ 0 := by
      intro hz
      have hle : exitTime D w ≤ ((0 : Time) : ENNReal) := by simp [hz]
      obtain ⟨t, ht, hout⟩ := (exitTime_le_iff_exists hD w 0).mp hle
      have he : t = 0 := nonpos_iff_eq_zero.mp ht
      exact hout (he ▸ hw ▸ hp)
    have := ENNReal.coe_toNNReal hf
    intro h
    change (exitTime D w).toNNReal = 0 at h
    rw [h, ENNReal.coe_zero] at this
    exact hz this.symm
  let C := G ×ˢ (univ : Set (Path ℝ))
  have hC : MeasurableSet C := hG.prod MeasurableSet.univ
  have hsplit : (W'.restrict (split ⁻¹' C)).map split = μ.prod wienerMeasure := by
    rw [← Measure.restrict_map hspl hC, show W'.map split = _ from wiener_last_independent p]
    simpa [μ,C] using (Measure.prod_restrict (μ := W) (ν := wienerMeasure) G univ).symm
  have heq : (harmonicMeasure (dropLast ⁻¹' D) p).map splitPoint = transverseLaw μ X τ c := by
    rw [harmonicMeasure_eq_firstExitLaw, firstExitLaw,
      Measure.map_map (measurable_splitPoint n) (measurable_exitPoint (hD.preimage (continuous_dropLast n)))]
    have hcomp : splitPoint ∘ exitPoint (dropLast ⁻¹' D) = obs ∘ split := by
      funext w
      apply Prod.ext
      · rfl
      · change (w (τ (dropPath w))).ofLp (Fin.last n) =
          c + ((w (τ (dropPath w))).ofLp (Fin.last n) - c)
        abel
    rw [hcomp]
    have he : {w : Path (Ambient (n+1)) | exitTime (dropLast ⁻¹' D) w ≠ ⊤} = split ⁻¹' C := by
      ext w
      simp [C,split,G,exitTime_cylinder]
    rw [he, ← Measure.map_map hobs hspl, hsplit]
    rfl
  rw [← Measure.map_apply (measurable_splitPoint n) hS, heq,
    transverse_null_iff μ X hX τ hτ hpos c hS, harmonicMeasure_eq_firstExitLaw]
  rfl

/-- The bounded-base specialization. -/
theorem harmonic_cylinder_null_iff {n : ℕ} (_hn : 0 < n) (p : Ambient (n+1))
    {D : Set (Ambient n)} (hD : IsOpen D) (_hb : Bornology.IsBounded D) (hp : dropLast p ∈ D)
    {S : Set (Ambient n × ℝ)} (hS : MeasurableSet S) :
    harmonicMeasure (dropLast ⁻¹' D) p (splitPoint ⁻¹' S) = 0 ↔
      ((harmonicMeasure D (dropLast p)).prod volume) S = 0 :=
  harmonic_cylinder_null_iff_open p hD hp hS

/-- Restricting a Wiener probability to genuine finite exits gives
a finite measure for every domain. -/
theorem harmonicMeasure_finite {n : ℕ} (D : Set (Ambient n)) (p : Ambient n) :
    IsFiniteMeasure (harmonicMeasure D p) := by
  rw [harmonicMeasure_eq_firstExitLaw,firstExitLaw]
  exact Measure.isFiniteMeasure_map _ _

end ABG5
