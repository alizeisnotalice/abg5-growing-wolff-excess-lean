module

public import ABG5.CubeLists
public import ABG5.RepeatedCapGrid
public import Harmonic.IndependentCoordinate
public import Harmonic.PlanarFlux
public import Harmonic.CoordinateSymmetry
import Mathlib.MeasureTheory.Group.LIntegral

/-!
# Integrated flux of an infinite transverse product
-/

@[expose] public section

namespace ABG5

open Harmonic MeasureTheory ProbabilityTheory Set Filter Metric
open scoped ENNReal NNReal Topology

noncomputable section

/-- Delaying the transverse observation by an arbitrary measurable base time
does not change its Lebesgue intensity when all starting positions are used. -/
private theorem integrated_transverse_apply {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] (μ : Measure Ω) [SFinite μ] {x : Ω → X} (hx : Measurable x)
    {τ : Ω → Time} (hτ : Measurable τ) {S : Set (X × ℝ)} (hS : MeasurableSet S) :
    (∫⁻ c : ℝ, Harmonic.transverseLaw μ x τ c S) =
      ∫⁻ v, volume (Prod.mk v ⁻¹' S) ∂μ.map x := by
  let Y := fun z : Ω × Path ℝ ↦ z.2 (τ z.1)
  let f := fun p : ℝ × (Ω × Path ℝ) ↦ (x p.2.1, p.1 + Y p.2)
  have hY : Measurable Y := continuous_eval.measurable.comp
    (measurable_snd.prodMk (hτ.comp measurable_fst))
  have hf : Measurable f := (hx.comp (measurable_fst.comp measurable_snd)).prodMk
    (measurable_fst.add (hY.comp measurable_snd))
  let g := (f ⁻¹' S).indicator (1 : (ℝ × (Ω × Path ℝ)) → ℝ≥0∞)
  have hg : Measurable g := measurable_const.indicator (hf hS)
  have heval (c : ℝ) : Harmonic.transverseLaw μ x τ c S =
      ∫⁻ z, g (c, z) ∂μ.prod wienerMeasure := by
    let emb := fun z : Ω × Path ℝ ↦ (c, z)
    have hemb : Measurable emb := measurable_const.prodMk measurable_id
    change ((μ.prod wienerMeasure).map (f ∘ emb)) S = _
    rw [Measure.map_apply (hf.comp hemb) hS]
    change _ = ∫⁻ z, ((f ∘ emb) ⁻¹' S).indicator (1 : (Ω × Path ℝ) → ℝ≥0∞) z
        ∂μ.prod wienerMeasure
    rw [lintegral_indicator_one ((hf.comp hemb) hS)]
  let q := fun v : X ↦ volume (Prod.mk v ⁻¹' S)
  have hq : Measurable q := measurable_measure_prodMk_left hS
  have hslide (z : Ω × Path ℝ) : (∫⁻ c, g (c, z)) = q (x z.1) := by
    let A : Set ℝ := Prod.mk (x z.1) ⁻¹' S
    have hA : MeasurableSet A := hS.preimage (measurable_const.prodMk measurable_id)
    change (∫⁻ c, A.indicator (1 : ℝ → ℝ≥0∞) (c + Y z)) = _
    rw [lintegral_add_right_eq_self (μ := volume) _ (Y z), lintegral_indicator_one hA]
  calc
    _ = ∫⁻ c, ∫⁻ z, g (c, z) ∂μ.prod wienerMeasure := lintegral_congr heval
    _ = ∫⁻ z, ∫⁻ c, g (c, z) ∂volume ∂μ.prod wienerMeasure :=
      lintegral_lintegral_swap hg.aemeasurable
    _ = ∫⁻ z, q (x z.1) ∂μ.prod wienerMeasure := lintegral_congr hslide
    _ = ∫⁻ w, q (x w) ∂μ := by
      have hm : Measurable (fun z : Ω × Path ℝ ↦ q (x z.1)) :=
        (hq.comp hx).comp measurable_fst
      rw [lintegral_prod _ hm.aemeasurable]
      simp
    _ = _ := (lintegral_map hq hx).symm

/-- A split-coordinate exit law from an arbitrary pole, including poles with
zero first-exit time. The base path measure is restricted to finite exits. -/
private theorem map_harmonic_cylinder_eq_transverse {n : ℕ} {D : Set (Ambient n)}
    (hD : IsOpen D) (p : Ambient (n+1)) :
    (harmonicMeasure (Harmonic.dropLast ⁻¹' D) p).map Harmonic.splitPoint =
      Harmonic.transverseLaw
        ((euclideanWiener n (Harmonic.dropLast p)).restrict {w | exitTime D w ≠ ⊤})
        (exitPoint D) (fun w ↦ (exitTime D w).toNNReal) (p.ofLp (Fin.last n)) := by
  let W := euclideanWiener n (Harmonic.dropLast p)
  let W' := euclideanWiener (n+1) p
  let τ := fun w : Path (Ambient n) ↦ (exitTime D w).toNNReal
  let X := exitPoint D
  let c := p.ofLp (Fin.last n)
  let split := fun w : Path (Ambient (n+1)) ↦ (Harmonic.dropPath w, Harmonic.lastNoise p w)
  let obs := fun z : Path (Ambient n) × Path ℝ ↦ (X z.1, c + z.2 (τ z.1))
  have hX : Measurable X := measurable_exitPoint hD
  have hτ : Measurable τ := ENNReal.measurable_toNNReal.comp (measurable_exitTime hD)
  have hspl : Measurable split := (measurable_dropPath n).prodMk (Harmonic.measurable_lastNoise p)
  have hobs : Measurable obs := (hX.comp measurable_fst).prodMk (measurable_const.add
    (continuous_eval.measurable.comp (measurable_snd.prodMk (hτ.comp measurable_fst))))
  let G := {w : Path (Ambient n) | exitTime D w ≠ ⊤}
  have hG : MeasurableSet G := measurableSet_finiteExit hD
  let μ := W.restrict G
  let C := G ×ˢ (univ : Set (Path ℝ))
  have hC : MeasurableSet C := hG.prod MeasurableSet.univ
  have hsplit : (W'.restrict (split ⁻¹' C)).map split = μ.prod wienerMeasure := by
    rw [← Measure.restrict_map hspl hC, show W'.map split = _ from Harmonic.wiener_last_independent p]
    change (W.prod wienerMeasure).restrict C = μ.prod wienerMeasure
    simpa [μ, C] using (Measure.prod_restrict (μ := W) (ν := wienerMeasure) G univ).symm
  have hCylinder : IsOpen (Harmonic.dropLast ⁻¹' D) := hD.preimage (continuous_dropLast n)
  rw [harmonicMeasure_eq_firstExitLaw, firstExitLaw, Measure.map_map
    (Harmonic.measurable_splitPoint n) (measurable_exitPoint hCylinder)]
  have hcomp : Harmonic.splitPoint ∘ exitPoint (Harmonic.dropLast ⁻¹' D) = obs ∘ split := by
    funext w
    apply Prod.ext
    · rfl
    · change (w (τ (Harmonic.dropPath w))).ofLp (Fin.last n) =
        c + ((w (τ (Harmonic.dropPath w))).ofLp (Fin.last n) - c)
      abel
  have he : {w : Path (Ambient (n+1)) | exitTime (Harmonic.dropLast ⁻¹' D) w ≠ ⊤} = split ⁻¹' C := by
    ext w
    change (exitTime (Harmonic.dropLast ⁻¹' D) w ≠ ⊤) ↔ (exitTime D (Harmonic.dropPath w) ≠ ⊤) ∧ True
    exact ⟨fun h ↦ ⟨h, trivial⟩, And.left⟩
  rw [hcomp, he, ← Measure.map_map hobs hspl, hsplit]
  rfl

/-- Integrating the cylinder exit law over the arbitrary initial transverse
coordinate yields the old-pole exit mass with a Lebesgue transverse factor. -/
theorem integrated_harmonic_cylinder_apply {n : ℕ} {D : Set (Ambient n)}
    (hD : IsOpen D) (p : Ambient n) {S : Set (Ambient n × ℝ)} (hS : MeasurableSet S) :
    (∫⁻ c : ℝ, harmonicMeasure (Harmonic.dropLast ⁻¹' D) (horizontalLayer c p)
      (Harmonic.splitPoint ⁻¹' S)) = (harmonicMeasure D p).prod volume S := by
  let μ := (euclideanWiener n p).restrict {w | exitTime D w ≠ ⊤}
  have hp (c : ℝ) : harmonicMeasure (Harmonic.dropLast ⁻¹' D) (horizontalLayer c p)
      (Harmonic.splitPoint ⁻¹' S) =
      Harmonic.transverseLaw μ (exitPoint D) (fun w ↦ (exitTime D w).toNNReal) c S := by
    rw [← Measure.map_apply (Harmonic.measurable_splitPoint n) hS,
      map_harmonic_cylinder_eq_transverse hD, dropLast_horizontalLayer, horizontalLayer_height]
  calc
    _ = ∫⁻ c, Harmonic.transverseLaw μ (exitPoint D) (fun w ↦ (exitTime D w).toNNReal) c S :=
      lintegral_congr hp
    _ = ∫⁻ v, volume (Prod.mk v ⁻¹' S) ∂μ.map (exitPoint D) :=
      integrated_transverse_apply μ (measurable_exitPoint hD)
        (ENNReal.measurable_toNNReal.comp (measurable_exitTime hD)) hS
    _ = _ := (Measure.prod_apply hS).symm


variable {n : ℕ}

/-- Exchange the last two coordinates to pass from last-vertical planar
coordinates to the last-transverse coordinates of the cap construction. -/
def capVerticalSwap (n : ℕ) : Ambient ((n+1)+1) → Ambient ((n+1)+1) :=
  signedPoint (Equiv.swap (Fin.last (n+1)) (Fin.last n).castSucc) (fun _ ↦ false)

theorem continuous_capVerticalSwap (n : ℕ) : Continuous (capVerticalSwap n) :=
  continuous_signedPoint _ _

/-- Infinite transverse product in last-vertical planar coordinates. -/
def planarProductDomain (D : Set (Ambient (n+1))) : Set (Ambient ((n+1)+1)) :=
  (Harmonic.dropLast ∘ capVerticalSwap n) ⁻¹' D

/-- Return the old Euclidean point and the single transverse scalar. -/
def planarProductSplit (n : ℕ) : Ambient ((n+1)+1) → Ambient (n+1) × ℝ :=
  Harmonic.splitPoint ∘ capVerticalSwap n

theorem isOpen_planarProductDomain {D : Set (Ambient (n+1))} (hD : IsOpen D) :
    IsOpen (planarProductDomain D) :=
  hD.preimage ((continuous_dropLast _).comp (continuous_signedPoint _ _))

theorem measurable_planarProductSplit (n : ℕ) : Measurable (planarProductSplit n) :=
  (Harmonic.measurable_splitPoint _).comp (continuous_signedPoint _ _).measurable

private theorem swap_planeEmbed (z : Ambient (n+1)) :
    capVerticalSwap n (planeEmbed z) =
      horizontalLayer (z.ofLp (Fin.last n)) (planeEmbed (Harmonic.dropLast z)) := by
  let a : Fin ((n+1)+1) := Fin.last (n+1)
  let b : Fin ((n+1)+1) := (Fin.last n).castSucc
  have hab : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    simp [a, b] at hv
  apply WithLp.ofLp_injective 2
  funext i
  refine Fin.lastCases ?_ (fun j ↦ Fin.lastCases ?_ (fun k ↦ ?_) j) i
  · change (planeEmbed z).ofLp (Equiv.swap a b a) = _
    rw [Equiv.swap_apply_left]
    simp [b, horizontalLayer, planeEmbed]
  · change (planeEmbed z).ofLp (Equiv.swap a b b) = _
    rw [Equiv.swap_apply_right]
    simp [a, horizontalLayer, planeEmbed]
  · have ha : k.castSucc.castSucc ≠ a := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_castSucc, a, Fin.val_last] at hv
      omega
    have hb : k.castSucc.castSucc ≠ b := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_castSucc, b, Fin.val_last] at hv
      omega
    change (planeEmbed z).ofLp (Equiv.swap a b k.castSucc.castSucc) = _
    rw [Equiv.swap_apply_of_ne_of_ne ha hb]
    simp [horizontalLayer, planeEmbed, Harmonic.dropLast]

/-- The literal planar first-exit flux of an infinite transverse product
factors as the old planar flux times Lebesgue measure. This includes starting
points on the flat portion of the entrance plane, where exit occurs at time
zero, and uses no absolute-continuity substitute for the equality. -/
theorem planarEntranceMeasure_product {D : Set (Ambient (n+1))} (hD : IsOpen D) :
    (planarEntranceMeasure (isOpen_planarProductDomain hD)).map (planarProductSplit n) =
      (planarEntranceMeasure hD).prod (volume : Measure ℝ) := by
  ext S hS
  let A := Harmonic.splitPoint ⁻¹' S
  have hA : MeasurableSet A := (Harmonic.measurable_splitPoint _) hS
  have hCylinder : IsOpen (Harmonic.dropLast ⁻¹' D) := hD.preimage (continuous_dropLast _)
  let f := fun z : Ambient (n+1) ↦ harmonicMeasure (Harmonic.dropLast ⁻¹' D)
      (horizontalLayer (z.ofLp (Fin.last n)) (planeEmbed (Harmonic.dropLast z))) A
  have hheight : Measurable (fun z : Ambient (n+1) ↦ z.ofLp (Fin.last n)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin (n+1) ↦ ℝ) (Fin.last n)).measurable
  have hbase : Measurable (fun z : Ambient (n+1) ↦ planeEmbed (Harmonic.dropLast z)) :=
    (continuous_planeEmbed n).measurable.comp (continuous_dropLast n).measurable
  have hf : Measurable f := (measurable_harmonicMeasure_apply hCylinder hA).comp
      (continuous_horizontalLayer.measurable.comp (hheight.prodMk hbase))
  have hTransform (z : Ambient (n+1)) :
      harmonicMeasure (planarProductDomain D) (planeEmbed z) (planarProductSplit n ⁻¹' S) = f z := by
    have h := harmonicMeasure_affineCoordinate_apply
      (Equiv.swap (Fin.last (n+1)) (Fin.last n).castSucc) (fun _ ↦ false)
      (0 : Ambient ((n+1)+1)) (planeEmbed z) hCylinder hA
    have hswap : affineCoordinateMap (Equiv.swap (Fin.last (n+1)) (Fin.last n).castSucc)
        (fun _ ↦ false) (0 : Ambient ((n+1)+1)) = capVerticalSwap n := by
      funext x
      simp only [affineCoordinateMap, zero_add, capVerticalSwap]
    rw [hswap, swap_planeEmbed z] at h
    exact h
  rw [Measure.map_apply (measurable_planarProductSplit n) hS,
    planarEntranceMeasure_apply _ ((measurable_planarProductSplit n) hS)]
  calc
    _ = ∫⁻ z, f z := lintegral_congr hTransform
    _ = ∫⁻ c : ℝ, ∫⁻ z : Ambient n, harmonicMeasure (Harmonic.dropLast ⁻¹' D)
        (horizontalLayer c (planeEmbed z)) A := by
      rw [lintegral_volume_horizontalLayers hf]
      simp only [f, horizontalLayer_height, dropLast_horizontalLayer]
    _ = ∫⁻ z : Ambient n, ∫⁻ c : ℝ, harmonicMeasure (Harmonic.dropLast ⁻¹' D)
        (horizontalLayer c (planeEmbed z)) A := by
      apply lintegral_lintegral_swap
      exact ((measurable_harmonicMeasure_apply hCylinder hA).comp
        (continuous_horizontalLayer.measurable.comp (measurable_fst.prodMk
          ((continuous_planeEmbed n).measurable.comp measurable_snd)))).aemeasurable
    _ = ∫⁻ z : Ambient n, (harmonicMeasure D (planeEmbed z)).prod volume S :=
      lintegral_congr (fun z ↦ integrated_harmonic_cylinder_apply hD (planeEmbed z) hS)
    _ = _ := by
      simp only [Measure.prod_apply hS]
      change _ = ∫⁻ v, volume (Prod.mk v ⁻¹' S) ∂volume.bind (exitKernel hD ∘ planeEmbed)
      rw [Measure.lintegral_bind
        ((exitKernel hD).measurable.comp (continuous_planeEmbed n).measurable).aemeasurable
        (measurable_measure_prodMk_left hS).aemeasurable]
      rfl


theorem capVerticalSwap_involutive (n : ℕ) : Function.Involutive (capVerticalSwap n) := by
  intro x
  apply WithLp.ofLp_injective 2
  funext i
  change x.ofLp (Equiv.swap _ _ (Equiv.swap _ _ i)) = x.ofLp i
  rw [Equiv.swap_apply_self]

/-- Actual planar first-exit flux of an open set written in the cap
coordinates, where the last variable is transverse. -/
def capPlanarEntranceMeasure {D : Set (Ambient ((n+1)+1))} (hD : IsOpen D) :
    Measure (Ambient ((n+1)+1)) :=
  (planarEntranceMeasure (hD.preimage (continuous_capVerticalSwap n))).map (capVerticalSwap n)

theorem capPlanarEntranceMeasure_product {D : Set (Ambient (n+1))} (hD : IsOpen D) :
    (capPlanarEntranceMeasure (hD.preimage (continuous_dropLast (n+1)))).map Harmonic.splitPoint =
      (planarEntranceMeasure hD).prod (volume : Measure ℝ) := by
  rw [capPlanarEntranceMeasure, Measure.map_map (Harmonic.measurable_splitPoint _)
    (continuous_capVerticalSwap n).measurable]
  exact planarEntranceMeasure_product hD

/-- Brownian continuation of any planar entrance law from an inner
outward domain into an outer one. Zero-time exits are included. -/
theorem planarEntranceMeasure_nested_apply {D U : Set (Ambient (n+1))}
    (hD : IsOpen D) (hU : IsOpen U) (hsub : D ⊆ U) (hfin : FiniteExits U)
    {E : Set (Ambient (n+1))} (hE : MeasurableSet E) :
    planarEntranceMeasure hU E =
      ∫⁻ x, harmonicMeasure U x E ∂planarEntranceMeasure hD := by
  have hM := measurable_harmonicMeasure_apply hU hE
  rw [planarEntranceMeasure_apply hU hE]
  change _ = ∫⁻ x, harmonicMeasure U x E ∂volume.bind (exitKernel hD ∘ planeEmbed)
  rw [Measure.lintegral_bind
    ((exitKernel hD).measurable.comp (continuous_planeEmbed n).measurable).aemeasurable
    hM.aemeasurable]
  exact lintegral_congr (fun x ↦
    harmonicMeasure_nested_apply_of_ae_finite (planeEmbed x) hD hU hsub hfin hE)

private theorem sectionMeasurable {X : Type*} [MeasurableSpace X] {S : Set (X × ℝ)}
    (hS : MeasurableSet S) (c : ℝ) : MeasurableSet ((fun x ↦ (x, c)) ⁻¹' S) :=
  hS.preimage (measurable_id.prodMk measurable_const)

/-- Coupling the genuine product fluxes by continuing the base exit while
keeping the transverse Lebesgue coordinate fixed. Exceptional mass is paid
only on the specified bounded entrance region. -/
theorem planar_cutoff_product_event_le {D U : Set (Ambient (n+1))}
    (hD : IsOpen D) (hU : IsOpen U) (hsub : D ⊆ U) (hfin : FiniteExits U)
    [SFinite (planarEntranceMeasure hD)] [SFinite (planarEntranceMeasure hU)]
    {B : Set (Ambient (n+1))} (hB : MeasurableSet B)
    {I : Set ℝ} (hI : MeasurableSet I)
    {E F : Set (Ambient (n+1) × ℝ)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hEB : E ⊆ B ×ˢ I) {s : ℝ} {ε : ENNReal}
    (hmove : ∀ᵐ x ∂planarEntranceMeasure hD, x ∈ B →
      harmonicMeasure U x {y | s < dist y x} ≤ ε)
    (hclose : ∀ x y c, (x, c) ∈ E → dist y x ≤ s → (y, c) ∈ F) :
    (planarEntranceMeasure hD).prod volume E ≤
      (planarEntranceMeasure hU).prod volume F +
        volume I * (ε * planarEntranceMeasure hD B) := by
  let μ := planarEntranceMeasure hD
  let ν := planarEntranceMeasure hU
  let cut := fun c : ℝ ↦ (fun x : Ambient (n+1) ↦ (x, c)) ⁻¹' E
  let lim := fun c : ℝ ↦ (fun x : Ambient (n+1) ↦ (x, c)) ⁻¹' F
  have ht (c : ℝ) : μ (cut c) ≤ ν (lim c) +
      I.indicator (fun _ ↦ ε * μ B) c := by
    by_cases hc : c ∈ I
    · have hpoint : ∀ᵐ x ∂μ, (cut c).indicator (1 : Ambient (n+1) → ENNReal) x ≤
          harmonicMeasure U x (lim c) + B.indicator (fun _ ↦ ε) x := by
        filter_upwards [hmove] with x hx
        by_cases hcut : x ∈ cut c
        · have hxB : x ∈ B := (hEB hcut).1
          have hcover : lim c ∪ {y | s < dist y x} = univ := by
            apply eq_univ_of_forall
            intro y
            by_cases hy : dist y x ≤ s
            · exact Or.inl (hclose x y c hcut hy)
            · exact Or.inr (lt_of_not_ge hy)
          have : IsProbabilityMeasure (harmonicMeasure U x) :=
            firstExitLaw_isProbabilityMeasure hU _ (hfin x)
          rw [indicator_of_mem hcut, Pi.one_apply, indicator_of_mem hxB, ← measure_univ
            (μ := harmonicMeasure U x), ← hcover]
          exact (measure_union_le _ _).trans (add_le_add le_rfl (hx hxB))
        · simp [indicator_of_notMem hcut]
      have h := lintegral_mono_ae hpoint
      rw [lintegral_indicator_one (sectionMeasurable hE c), lintegral_add_right _
        (measurable_const.indicator hB), lintegral_indicator hB,
        lintegral_const, Measure.restrict_apply_univ,
        ← planarEntranceMeasure_nested_apply hD hU hsub hfin (sectionMeasurable hF c)] at h
      simpa [hc] using h
    · have hz : cut c = ∅ := eq_empty_iff_forall_notMem.mpr (fun _ hx ↦ hc (hEB hx).2)
      simp [hz]
  change μ.prod volume E ≤ ν.prod volume F + _
  rw [Measure.prod_apply_symm hE, Measure.prod_apply_symm hF]
  apply (lintegral_mono ht).trans_eq
  rw [lintegral_add_right _ (measurable_const.indicator hI), lintegral_indicator hI,
    lintegral_const, Measure.restrict_apply_univ, mul_comm (ε * μ B)]


private theorem splitPoint_horizontalLayer (x : Ambient (n+1)) (c : ℝ) :
    Harmonic.splitPoint (horizontalLayer c x) = (x, c) := by
  exact Prod.ext (dropLast_horizontalLayer c x) (horizontalLayer_height c x)

private theorem horizontalLayer_splitPoint (x : Ambient ((n+1)+1)) :
    horizontalLayer (Harmonic.splitPoint x).2 (Harmonic.splitPoint x).1 = x :=
  (splitLinear (n+1)).left_inv x

/-- The actual limiting comparison product has vanishing small lists on
the bounded transverse strip and the prescribed exact-dimensional root patch. -/
theorem cap_planar_product_grid_small_lists {U : Set (Ambient (n+1))}
    (hU : IsOpen U) {R : Set (Ambient (n+1))} (hR : MeasurableSet R)
    [SFinite (planarEntranceMeasure hU)]
    [IsFiniteMeasure ((planarEntranceMeasure hU).restrict R)]
    {d : ℝ≥0} (hd : ∀ᵐ x ∂(planarEntranceMeasure hU).restrict R,
      Tendsto (localDimensionQuotient ((planarEntranceMeasure hU).restrict R) x)
        (𝓝[>] 0) (𝓝 (d : ℝ)))
    (a b : ℝ) {q : ℝ≥0} (hq : (q : ℝ) < (d : ℝ) + 1)
    (s : ℕ → ℝ) (hs : ∀ j, 0 < s j) (hlim : Tendsto s atTop (𝓝 0)) (k : ℕ → ℕ)
    (hk : Tendsto (fun j ↦ (k j : ENNReal) *
      (ENNReal.ofReal ((n+3 : ℝ)*s j))^(q : ℝ)) atTop (𝓝 0))
    {ε : ENNReal} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ S : Finset (Grid ((n+1)+1)), S.card ≤ k j →
      capPlanarEntranceMeasure (hU.preimage (continuous_dropLast (n+1)))
        (cellEvent (s j) S ∩ Harmonic.splitPoint ⁻¹' (R ×ˢ Ioo a b)) < ε := by
  let μ := (planarEntranceMeasure hU).restrict R
  let ν := (volume : Measure ℝ).restrict (Ioo a b)
  have : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioo]⟩
  let join := fun p : Ambient (n+1) × ℝ ↦ horizontalLayer p.2 p.1
  have hj : Measurable join := continuous_horizontalLayer.measurable.comp measurable_swap
  let code := fun j (z : Ambient (n+1) × ℝ) ↦ cell (s j) (join z).ofLp
  have hc : ∀ j x y, code j x = code j y → dist y x < (n+3 : ℝ)*s j := by
    intro j x y h
    have hcube := cube_diameter (hs j) (join y) (join x) h.symm
    have hcube' : dist (join y) (join x) < (n+3 : ℝ)*s j := by
      convert hcube using 2
      push_cast
      ring
    apply lt_of_le_of_lt _ hcube'
    rw [Prod.dist_eq, max_le_iff]
    constructor
    · have hproj := dropLast_dist_le (join y) (join x)
      change dist (Harmonic.dropLast (join y)) (Harmonic.dropLast (join x)) ≤ _ at hproj
      simpa only [join, dropLast_horizontalLayer] using hproj
    · simpa only [join, horizontalLayer_height] using PiLp.dist_apply_le (join y) (join x)
        (Fin.last (n+1))
  have hr : Tendsto (fun j ↦ (n+3 : ℝ)*s j) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using hlim.const_mul (n+3 : ℝ),
      .of_forall (fun j ↦ mul_pos (by positivity) (hs j))⟩
  have he : ∀ᵐ x ∂ν, Tendsto (localDimensionQuotient ν x) (𝓝[>] 0) (𝓝 ((1 : ℝ≥0) : ℝ)) :=
    (ae_restrict_mem measurableSet_Ioo).mono (fun _ hx ↦ interval_local_dimension hx)
  have hdim := ae_local_dimension_product μ ν hd he
  have hq' : (q : ℝ) < ((d+1 : ℝ≥0) : ℝ) := by simpa using hq
  have hcon := concentration_of_exact_dimension (μ.prod ν) hdim hq' _ hr code k hc hk hε
  filter_upwards [hcon] with j hh S hS
  have H := hh S hS
  change (μ.prod ν) (join ⁻¹' cellEvent (s j) S) < ε at H
  rw [show μ.prod ν = ((planarEntranceMeasure hU).prod volume).restrict (R ×ˢ Ioo a b) from
    Measure.prod_restrict R (Ioo a b),
    Measure.restrict_apply ((measurable_cellEvent (s j) S).preimage hj),
    ← capPlanarEntranceMeasure_product hU,
    Measure.map_apply (Harmonic.measurable_splitPoint _)
      (((measurable_cellEvent (s j) S).preimage hj).inter (hR.prod measurableSet_Ioo))] at H
  simpa only [preimage_inter, ← preimage_comp, show join ∘ Harmonic.splitPoint = id from
    funext horizontalLayer_splitPoint, preimage_id] using H


/-- Frontiers carry the whole planar entrance measure in an outward domain.
The positive entrance layer lets all the starting poles lie in the fluid. -/
theorem planarEntranceMeasure_ae_frontier {D : Set (Ambient (n+1))}
    (hD : IsOpen D) (hOut : upperHalfSpace n ⊆ D)
    {A : ℝ} (hLower : ∀ z ∈ D, A ≤ z.ofLp (Fin.last n)) :
    ∀ᵐ x ∂planarEntranceMeasure hD, x ∈ frontier D := by
  apply mem_ae_iff.mpr
  change planarEntranceMeasure hD (frontier D)ᶜ = 0
  rw [planarEntranceMeasure_apply_eq_layer hD hOut hLower (v := 1)
    zero_le_one isClosed_frontier.measurableSet.compl]
  have hp (x : Ambient n) : horizontalLayer 1 x ∈ D := by
    apply hOut
    change 0 < (horizontalLayer 1 x).ofLp (Fin.last n)
    rw [horizontalLayer_height]
    exact zero_lt_one
  simp only [harmonicMeasure_frontier_compl hD (hp _), lintegral_zero]

/-- The scale-uniform exterior-ball estimate applies to planar fluxes on
old boundary anchor sets, with no contribution from already stopped points. -/
theorem exists_planar_cutoff_displacement {a : ℝ} (ha : 0 < a) :
    ∃ L : ℝ, 1 < L ∧ ∃ q : ENNReal, 0 < q ∧ q < 1 ∧
      ∀ {D U : Set (Ambient (n+1))} (hD : IsOpen D) (_hU : IsOpen U)
        (_hOut : upperHalfSpace n ⊆ D)
        {A : ℝ} (_hLower : ∀ z ∈ D, A ≤ z.ofLp (Fin.last n))
        (_hfin : FiniteExits U) {B : Set (Ambient (n+1))} {r s : ℝ}
        (K : ℕ) (_hr : 0 < r) (_hs : r*L^K ≤ s)
        (_hholes : ∀ x ∈ frontier D, x ∈ B → x ∈ U → HoleScales U x a r L K),
      ∀ᵐ x ∂planarEntranceMeasure hD, x ∈ B →
        harmonicMeasure U x {y | s < dist y x} ≤ q^K := by
  obtain ⟨L, hL, q, hq, hq', hshell⟩ := exteriorBall_exit_displacement_of_ae_finite
    (Nat.zero_lt_succ n) ha
  refine ⟨L, hL, q, hq, hq', ?_⟩
  intro D U hD hU hOut A hLower hfin B r s K hr hscale hholes
  have hs : 0 < s := (mul_pos hr (pow_pos (zero_lt_one.trans hL) K)).trans_le hscale
  filter_upwards [planarEntranceMeasure_ae_frontier hD hOut hLower] with x hx hxB
  by_cases hxU : x ∈ U
  · apply (measure_mono (t := (closedBall x (r*L^K))ᶜ) ?_).trans
      (hshell hU hfin hr ⟨hxU, mem_ball_self hr⟩ K (hholes x hx hxB hxU))
    intro y hy hy'
    exact (show s < dist y x from hy).not_ge ((mem_closedBall.mp hy').trans hscale)
  · have hset : MeasurableSet {y : Ambient (n+1) | s < dist y x} :=
      measurableSet_lt measurable_const (measurable_id.dist measurable_const)
    rw [harmonicMeasure_of_notMem hU hxU, Measure.dirac_apply' _ hset]
    simp [hs.le.not_gt]

theorem capPlanarEntranceMeasure_product_apply {D : Set (Ambient (n+1))} (hD : IsOpen D)
    {E : Set (Ambient (n+1) × ℝ)} (hE : MeasurableSet E) :
    capPlanarEntranceMeasure (hD.preimage (continuous_dropLast (n+1)))
        (Harmonic.splitPoint ⁻¹' E) = (planarEntranceMeasure hD).prod volume E := by
  rw [← Measure.map_apply (Harmonic.measurable_splitPoint _) hE,
    capPlanarEntranceMeasure_product hD]

/-- A coarse grid list on the retained cutoff product transfers to the
adjacent list on the limiting root patch plus the true base shell error. -/
theorem cap_planar_cutoff_grid_transfer {D U : Set (Ambient (n+1))}
    (hD : IsOpen D) (hU : IsOpen U) (hsub : D ⊆ U) (hfin : FiniteExits U)
    [SFinite (planarEntranceMeasure hD)] [SFinite (planarEntranceMeasure hU)]
    {B R : Set (Ambient (n+1))} (hB : MeasurableSet B) (hR : MeasurableSet R)
    (a b : ℝ) {s : ℝ} (hs : 0 < s) {ε : ENNReal}
    (hmove : ∀ᵐ x ∂planarEntranceMeasure hD, x ∈ B →
      harmonicMeasure U x {y | s < dist y x} ≤ ε)
    (hclear : ∀ x ∈ B, closedBall x s ⊆ R)
    (S : Finset (Grid ((n+1)+1))) :
    capPlanarEntranceMeasure (hD.preimage (continuous_dropLast (n+1)))
        (cellEvent s S ∩ Harmonic.splitPoint ⁻¹' (B ×ˢ Ioo a b)) ≤
      capPlanarEntranceMeasure (hU.preimage (continuous_dropLast (n+1)))
        (cellEvent s (S.biUnion adjacent) ∩ Harmonic.splitPoint ⁻¹' (R ×ˢ Ioo a b)) +
      volume (Ioo a b) * (ε * planarEntranceMeasure hD B) := by
  classical
  let join := fun p : Ambient (n+1) × ℝ ↦ horizontalLayer p.2 p.1
  have hj : Measurable join := continuous_horizontalLayer.measurable.comp measurable_swap
  let E := (join ⁻¹' cellEvent s S) ∩ (B ×ˢ Ioo a b)
  let F := (join ⁻¹' cellEvent s (S.biUnion adjacent)) ∩ (R ×ˢ Ioo a b)
  have hE : MeasurableSet E := ((measurable_cellEvent s S).preimage hj).inter
    (hB.prod measurableSet_Ioo)
  have hF : MeasurableSet F := ((measurable_cellEvent s _).preimage hj).inter
    (hR.prod measurableSet_Ioo)
  have h := planar_cutoff_product_event_le hD hU hsub hfin hB measurableSet_Ioo hE hF
    inter_subset_right hmove ?_
  · rw [← capPlanarEntranceMeasure_product_apply hD hE,
      ← capPlanarEntranceMeasure_product_apply hU hF] at h
    simpa only [E, F, preimage_inter, ← preimage_comp, show join ∘ Harmonic.splitPoint = id from
      funext horizontalLayer_splitPoint, preimage_id] using h
  · intro x y c hxe hd
    refine ⟨?_, hclear x hxe.2.1 hd, hxe.2.2⟩
    have hcoord (i : Fin ((n+1)+1)) :
        |(horizontalLayer c y) i - (horizontalLayer c x) i| ≤ s := by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [horizontalLayer_height, sub_self, abs_zero, hs.le]
      · simp only [horizontalLayer, WithLp.ofLp_toLp, Fin.snoc_castSucc]
        exact (show |y j - x j| ≤ dist y x by
          simpa only [Real.dist_eq] using PiLp.dist_apply_le y x j).trans hd
    exact Finset.mem_biUnion.mpr ⟨_, hxe.1, cell_adjacent hs hcoord⟩


private theorem capVerticalSwap_height (z : Ambient ((n+1)+1)) :
    (capVerticalSwap n z).ofLp (Fin.last n).castSucc = z.ofLp (Fin.last (n+1)) := by
  change z.ofLp (Equiv.swap (Fin.last (n+1)) (Fin.last n).castSucc (Fin.last n).castSucc) = _
  rw [Equiv.swap_apply_right]

theorem cap_harmonicMeasure_swap_apply {U S : Set (Ambient ((n+1)+1))}
    (hU : IsOpen U) (hS : MeasurableSet S) (z : Ambient ((n+1)+1)) :
    harmonicMeasure (capVerticalSwap n ⁻¹' U) z (capVerticalSwap n ⁻¹' S) =
      harmonicMeasure U (capVerticalSwap n z) S := by
  let p := Equiv.swap (Fin.last (n+1)) (Fin.last n).castSucc
  have h := harmonicMeasure_affineCoordinate_apply p (fun _ ↦ false)
    (0 : Ambient ((n+1)+1)) z hU hS
  have heq : affineCoordinateMap p (fun _ ↦ false) (0 : Ambient ((n+1)+1)) =
      capVerticalSwap n := by
    funext x
    simp only [affineCoordinateMap, zero_add, capVerticalSwap, p]
  rwa [heq] at h

/-- The actual cap fluxes obey the Brownian continuation law after
the outward support is enlarged. -/
theorem capPlanarEntranceMeasure_nested_apply {D U : Set (Ambient ((n+1)+1))}
    (hD : IsOpen D) (hU : IsOpen U) (hsub : D ⊆ U) {A : ℝ}
    (hLower : ∀ z ∈ U, A ≤ z.ofLp (Fin.last n).castSucc)
    {S : Set (Ambient ((n+1)+1))} (hS : MeasurableSet S) :
    capPlanarEntranceMeasure hU S =
      ∫⁻ x, harmonicMeasure U x S ∂capPlanarEntranceMeasure hD := by
  let j := capVerticalSwap n
  have hj := (continuous_capVerticalSwap n).measurable
  have hFin : FiniteExits (j ⁻¹' U) := finiteExits_of_lower_coordinate (Fin.last (n+1))
    (fun z hz ↦ capVerticalSwap_height z ▸ hLower (j z) hz)
  simp only [capPlanarEntranceMeasure]
  rw [Measure.map_apply hj hS,
    planarEntranceMeasure_nested_apply _ _ (preimage_mono hsub) hFin (hS.preimage hj),
    lintegral_map (measurable_harmonicMeasure_apply hU hS) hj]
  exact lintegral_congr (cap_harmonicMeasure_swap_apply hU hS)


private def capVerticalHomeomorph (n : ℕ) : Ambient ((n+1)+1) ≃ₜ Ambient ((n+1)+1) where
  toEquiv := (capVerticalSwap_involutive n).toPerm (capVerticalSwap n)
  continuous_toFun := continuous_capVerticalSwap n
  continuous_invFun := continuous_capVerticalSwap n

theorem capPlanarEntranceMeasure_ae_frontier {D : Set (Ambient ((n+1)+1))}
    (hD : IsOpen D)
    (hOut : ∀ z : Ambient ((n+1)+1), 0 < z.ofLp (Fin.last n).castSucc → z ∈ D)
    {A : ℝ} (hLower : ∀ z ∈ D, A ≤ z.ofLp (Fin.last n).castSucc) :
    ∀ᵐ x ∂capPlanarEntranceMeasure hD, x ∈ frontier D := by
  let j := capVerticalHomeomorph n
  have htop : upperHalfSpace (n+1) ⊆ (j ⁻¹' D) := by
    intro z hz
    apply hOut
    change 0 < (capVerticalSwap n z).ofLp (Fin.last n).castSucc
    rwa [capVerticalSwap_height]
  have hlow (z : Ambient ((n+1)+1)) (hz : z ∈ j ⁻¹' D) :
      A ≤ z.ofLp (Fin.last (n+1)) := capVerticalSwap_height z ▸ hLower (j z) hz
  have h := planarEntranceMeasure_ae_frontier (hD.preimage j.continuous) htop hlow
  change ∀ᵐ x ∂(planarEntranceMeasure (hD.preimage j.continuous)).map j, x ∈ frontier D
  apply (ae_map_iff (p := fun x ↦ x ∈ frontier D) j.continuous.measurable.aemeasurable
    isClosed_frontier.measurableSet).mpr
  apply h.mono
  intro x hx
  rw [← j.preimage_frontier D] at hx
  exact hx

/-- A coarse-grid comparison for the true unnormalized frozen and repeated
cap fluxes. The continuation error is proportional to the old root mass,
which handles the infinite initial planar entrance measure. -/
theorem cap_planar_nested_root_grid_transfer {D U : Set (Ambient ((n+1)+1))}
    (hD : IsOpen D) (hU : IsOpen U) (hsub : D ⊆ U)
    (hOut : ∀ z : Ambient ((n+1)+1), 0 < z.ofLp (Fin.last n).castSucc → z ∈ D)
    {A : ℝ} (hLower : ∀ z ∈ U, A ≤ z.ofLp (Fin.last n).castSucc)
    {B E : Set (Ambient ((n+1)+1))} (hB : MeasurableSet B) (hE : MeasurableSet E)
    (hfoot : U \ D ⊆ B) {s : ℝ} (hs : 0 < s)
    (hclear : ∀ x ∈ B, x ∉ E → closedBall x s ⊆ B)
    {k : ℕ} {m δ ε : ENNReal}
    (hseam : capPlanarEntranceMeasure hD E ≤ δ)
    (hOld : ∀ T : Finset (Grid ((n+1)+1)), T.card ≤ k * 3^((n+1)+1) →
      capPlanarEntranceMeasure hD (B ∩ cellEvent s T) ≤ m)
    (hmove : ∀ᵐ x ∂capPlanarEntranceMeasure hD, x ∈ B → x ∉ E →
      harmonicMeasure U x {y | s < dist y x} ≤ ε) :
    (∀ S : Finset (Grid ((n+1)+1)), S.card ≤ k →
      capPlanarEntranceMeasure hU (B ∩ cellEvent s S) ≤
        m + δ + ε * capPlanarEntranceMeasure hD B) ∧
    capPlanarEntranceMeasure hD B ≤ capPlanarEntranceMeasure hU B +
      δ + ε * capPlanarEntranceMeasure hD B := by
  classical
  let μ := capPlanarEntranceMeasure hD
  have hfr := capPlanarEntranceMeasure_ae_frontier hD hOut
    (fun z hz ↦ hLower z (hsub hz))
  have hfin := finiteExits_of_lower_coordinate (Fin.last n).castSucc hLower
  have hprob (x : Ambient ((n+1)+1)) : IsProbabilityMeasure (harmonicMeasure U x) :=
    firstExitLaw_isProbabilityMeasure hU _ (hfin x)
  have hcut (ε : ENNReal) :
      (∫⁻ x, B.indicator (fun _ ↦ ε) x ∂μ) = ε * μ B := by
    rw [lintegral_indicator hB, lintegral_const, Measure.restrict_apply_univ]
  constructor
  · intro S hS
    let T := S.biUnion adjacent
    have hT : T.card ≤ k * 3^((n+1)+1) :=
      (Finset.card_biUnion_le_card_mul S adjacent _ (fun z _ ↦ (adjacent_count z).le)).trans
        (Nat.mul_le_mul_right _ hS)
    let G := (B ∩ cellEvent s T) ∪ E
    have hG := (hB.inter (measurable_cellEvent s T)).union hE
    have hS' := hB.inter (measurable_cellEvent s S)
    have hpoint : ∀ᵐ x ∂μ, harmonicMeasure U x (B ∩ cellEvent s S) ≤
        G.indicator (1 : Ambient ((n+1)+1) → ENNReal) x + B.indicator (fun _ ↦ ε) x := by
      filter_upwards [hmove, hfr] with x hx hxD
      by_cases hxB : x ∈ B
      · by_cases hxG : x ∈ G
        · have := hprob x
          rw [indicator_of_mem hxG, Pi.one_apply]
          exact prob_le_one.trans (le_self_add)
        · rw [indicator_of_notMem hxG, zero_add, indicator_of_mem hxB]
          refine (measure_mono ?_).trans (hx hxB (fun hxE ↦ hxG (Or.inr hxE)))
          intro y hy
          change s < dist y x
          by_contra! hd
          have hp (i : Fin ((n+1)+1)) : |x i - y i| ≤ s := by
            rw [dist_comm] at hd
            exact (show |x i - y i| ≤ dist x y by
              simpa only [Real.dist_eq] using PiLp.dist_apply_le x y i).trans hd
          exact hxG (Or.inl ⟨hxB, Finset.mem_biUnion.mpr ⟨_, hy.2, cell_adjacent hs hp⟩⟩)
      · have hxD' : x ∉ D := by
          rw [frontier, hD.interior_eq] at hxD
          exact hxD.2
        have hxU : x ∉ U := fun hu ↦ hxB (hfoot ⟨hu, hxD'⟩)
        rw [harmonicMeasure_of_notMem hU hxU, Measure.dirac_apply' _ hS']
        simp [hxB]
    rw [capPlanarEntranceMeasure_nested_apply hD hU hsub hLower hS']
    apply (lintegral_mono_ae hpoint).trans
    rw [lintegral_add_right _ (measurable_const.indicator hB),
      lintegral_indicator_one hG, hcut]
    exact add_le_add ((measure_union_le _ _).trans (add_le_add (hOld T hT) hseam)) le_rfl
  · have hpoint : ∀ᵐ x ∂μ, B.indicator (1 : Ambient ((n+1)+1) → ENNReal) x ≤
        harmonicMeasure U x B + E.indicator (1 : Ambient ((n+1)+1) → ENNReal) x +
          B.indicator (fun _ ↦ ε) x := by
      filter_upwards [hmove] with x hx
      by_cases hxB : x ∈ B
      · rw [indicator_of_mem hxB, Pi.one_apply, indicator_of_mem hxB]
        by_cases hxE : x ∈ E
        · rw [indicator_of_mem hxE, Pi.one_apply]
          exact (le_add_left le_rfl).trans (le_self_add)
        · rw [indicator_of_notMem hxE, add_zero]
          have := hprob x
          rw [← prob_add_prob_compl (μ := harmonicMeasure U x) hB]
          have hbad : Bᶜ ⊆ {y | s < dist y x} := by
            intro y hy
            change s < dist y x
            exact lt_of_not_ge (fun hle ↦ hy (hclear x hxB hxE hle))
          exact add_le_add le_rfl ((measure_mono hbad).trans (hx hxB hxE))
      · rw [indicator_of_notMem hxB, indicator_of_notMem hxB]
        exact bot_le
    have HH := lintegral_mono_ae hpoint
    rw [lintegral_indicator_one hB, lintegral_add_right _ (measurable_const.indicator hB),
      hcut, lintegral_add_right _ (measurable_one.indicator hE), lintegral_indicator_one hE,
      ← capPlanarEntranceMeasure_nested_apply hD hU hsub hLower hB] at HH
    exact HH.trans (add_le_add (add_le_add le_rfl hseam) le_rfl)


/-- The comparison still needed on the retained middle of a physical
frozen cap is a uniform eventwise comparison on its pieces. Once supplied,
the cover and the discarded mass give this concrete flux inequality. -/
theorem frozen_cap_grid_le_sum_cutoff_products {ι ι' : Type*} [Fintype ι'] {a C : ℝ}
    (F : FrozenCapArray n ι a C) {B E : Set (Ambient ((n+1)+1))}
    (P : ι' → Set (Ambient ((n+1)+1))) (hP : ∀ i, MeasurableSet (P i))
    (hcover : B \ E ⊆ ⋃ i, P i)
    (D : ι' → Set (Ambient (n+1))) (hD : ∀ i, IsOpen (D i))
    (R : ι' → Set (Ambient (n+1))) (l u : ι' → ℝ)
    (hpatch : ∀ i, P i ⊆ Harmonic.splitPoint ⁻¹' (R i ×ˢ Ioo (l i) (u i)))
    (c : ι' → ENNReal)
    (hcompare : ∀ i G, MeasurableSet G → G ⊆ P i →
      capPlanarEntranceMeasure F.isOpen_domain G ≤
        c i * capPlanarEntranceMeasure ((hD i).preimage (continuous_dropLast (n+1))) G)
    (s : ℝ) (S : Finset (Grid ((n+1)+1))) :
    capPlanarEntranceMeasure F.isOpen_domain (B ∩ cellEvent s S) ≤
      capPlanarEntranceMeasure F.isOpen_domain E +
        ∑ i, c i * capPlanarEntranceMeasure ((hD i).preimage (continuous_dropLast (n+1)))
          (cellEvent s S ∩ Harmonic.splitPoint ⁻¹' (R i ×ˢ Ioo (l i) (u i))) := by
  classical
  let μ := capPlanarEntranceMeasure F.isOpen_domain
  let V := fun i ↦ cellEvent s S ∩ P i
  have hsub : B ∩ cellEvent s S ⊆ E ∪ ⋃ i, V i := by
    intro x hx
    by_cases he : x ∈ E
    · exact Or.inl he
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover ⟨hx.1, he⟩)
      exact Or.inr (mem_iUnion.mpr ⟨i, hx.2, hi⟩)
  calc
    μ (B ∩ cellEvent s S) ≤ μ (E ∪ ⋃ i, V i) := measure_mono hsub
    _ ≤ μ E + ∑ i, μ (V i) := by
      refine (measure_union_le _ _).trans (add_le_add le_rfl ?_)
      simpa only [tsum_fintype] using (measure_iUnion_le V (μ := μ))
    _ ≤ _ := by
      apply add_le_add le_rfl (Finset.sum_le_sum ?_)
      intro i _
      exact (hcompare i (V i) ((measurable_cellEvent _ _).inter (hP i))
        inter_subset_right).trans (mul_le_mul_right (measure_mono (inter_subset_inter_right _
          (hpatch i))) _)


/-- In a varying cutoff sequence, the genuinely continued predecessor
products have vanishing small-list mass on the retained part. -/
theorem cap_planar_cutoff_grid_lists_eventually {U : Set (Ambient (n+1))}
    (hU : IsOpen U) (hfin : FiniteExits U) (D : ℕ → Set (Ambient (n+1)))
    (hD : ∀ j, IsOpen (D j)) (hsub : ∀ j, D j ⊆ U)
    [SFinite (planarEntranceMeasure hU)] [∀ j, SFinite (planarEntranceMeasure (hD j))]
    (B : ℕ → Set (Ambient (n+1))) (hB : ∀ j, MeasurableSet (B j))
    {R : Set (Ambient (n+1))} (hR : MeasurableSet R)
    [IsFiniteMeasure ((planarEntranceMeasure hU).restrict R)]
    {d : ℝ≥0} (hd : ∀ᵐ x ∂(planarEntranceMeasure hU).restrict R,
      Tendsto (localDimensionQuotient ((planarEntranceMeasure hU).restrict R) x)
        (𝓝[>] 0) (𝓝 (d : ℝ)))
    (a b : ℝ) {q : ℝ≥0} (hq : (q : ℝ) < (d : ℝ) + 1)
    (s : ℕ → ℝ) (hs : ∀ j, 0 < s j) (hlim : Tendsto s atTop (𝓝 0)) (k : ℕ → ℕ)
    (hk : Tendsto (fun j ↦ (k j : ENNReal) *
      (ENNReal.ofReal ((n+3 : ℝ)*s j))^(q : ℝ)) atTop (𝓝 0))
    (δ : ℕ → ENNReal)
    (hmove : ∀ᶠ j in atTop, ∀ᵐ x ∂planarEntranceMeasure (hD j), x ∈ B j →
      harmonicMeasure U x {y | s j < dist y x} ≤ δ j)
    (hclear : ∀ᶠ j in atTop, ∀ x ∈ B j, closedBall x (s j) ⊆ R)
    (herr : Tendsto (fun j ↦ volume (Ioo a b) *
      (δ j * planarEntranceMeasure (hD j) (B j))) atTop (𝓝 0))
    {ε : ENNReal} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ S : Finset (Grid ((n+1)+1)), S.card ≤ k j →
      capPlanarEntranceMeasure ((hD j).preimage (continuous_dropLast (n+1)))
        (cellEvent (s j) S ∩ Harmonic.splitPoint ⁻¹' (B j ×ˢ Ioo a b)) < ε := by
  classical
  obtain ⟨e, he, he'⟩ := exists_between hε
  let l := fun j : ℕ ↦ k j * 3^((n+1)+1)
  let C : ENNReal := 3^((n+1)+1)
  have hkl : Tendsto (fun j ↦ (l j : ENNReal) *
      (ENNReal.ofReal ((n+3 : ℝ)*s j))^(q : ℝ)) atTop (𝓝 0) := by
    have hC : C ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    have hh := ENNReal.Tendsto.const_mul hk (Or.inr hC)
    simpa only [l, C, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_zero,
      mul_left_comm, mul_assoc] using hh
  have hlim := cap_planar_product_grid_small_lists hU hR hd a b hq s hs hlim l hkl he
  have hsmall := (tendsto_const_nhds.add herr).eventually_lt_const
    (show e + 0 < ε by simpa using he')
  filter_upwards [hmove, hclear, hlim, hsmall] with j hm hc hl hs' S hS
  have hT : (S.biUnion adjacent).card ≤ l j :=
    (Finset.card_biUnion_le_card_mul S adjacent _ (fun z _ ↦ (adjacent_count z).le)).trans
      (Nat.mul_le_mul_right _ hS)
  have ht := cap_planar_cutoff_grid_transfer (hD j) hU (hsub j) hfin (hB j) hR a b
    (hs j) hm hc S
  exact (ht.trans (add_le_add (hl _ hT).le le_rfl)).trans_lt hs'


/-- The finite retained cover transfers uniform small-list concentration
from the actual cutoff products to the cap, up to the discarded mass.
The comparison coefficients are independent of the cutoff index. -/
theorem frozen_cap_grid_lists_of_local_comparison {ι ι' : Type*} [Fintype ι'] {a C : ℝ}
    (F : ℕ → FrozenCapArray n ι a C) (B E : ℕ → Set (Ambient ((n+1)+1)))
    (P : ℕ → ι' → Set (Ambient ((n+1)+1))) (hP : ∀ j i, MeasurableSet (P j i))
    (hcover : ∀ j, B j \ E j ⊆ ⋃ i, P j i)
    (D : ℕ → ι' → Set (Ambient (n+1))) (hD : ∀ j i, IsOpen (D j i))
    (R : ℕ → ι' → Set (Ambient (n+1))) (l u : ι' → ℝ)
    (hpatch : ∀ j i, P j i ⊆ Harmonic.splitPoint ⁻¹' (R j i ×ˢ Ioo (l i) (u i)))
    (c : ι' → ENNReal) (hc : ∀ i, c i ≠ ⊤)
    (hcompare : ∀ j i G, MeasurableSet G → G ⊆ P j i →
      capPlanarEntranceMeasure (F j).isOpen_domain G ≤
        c i * capPlanarEntranceMeasure ((hD j i).preimage (continuous_dropLast (n+1))) G)
    (s : ℕ → ℝ) (k : ℕ → ℕ)
    (hCutoff : ∀ i (e : ENNReal), 0 < e → ∀ᶠ j in atTop,
      ∀ (S : Finset (Grid ((n+1)+1))), S.card ≤ k j →
      capPlanarEntranceMeasure ((hD j i).preimage (continuous_dropLast (n+1)))
        (cellEvent (s j) S ∩ Harmonic.splitPoint ⁻¹' (R j i ×ˢ Ioo (l i) (u i))) < e)
    {δ ε : ENNReal} (hδε : δ < ε)
    (hdiscard : ∀ᶠ j in atTop, capPlanarEntranceMeasure (F j).isOpen_domain (E j) ≤ δ) :
    ∀ᶠ j in atTop, ∀ S : Finset (Grid ((n+1)+1)), S.card ≤ k j →
      capPlanarEntranceMeasure (F j).isOpen_domain (B j ∩ cellEvent (s j) S) < ε := by
  classical
  let v (j : ℕ) (i : ι') (S : Finset (Grid ((n+1)+1))) : ENNReal :=
    capPlanarEntranceMeasure ((hD j i).preimage (continuous_dropLast (n+1)))
      (cellEvent (s j) S ∩ Harmonic.splitPoint ⁻¹' (R j i ×ˢ Ioo (l i) (u i)))
  let m (j : ℕ) (i : ι') : ENNReal :=
    ⨆ S : {S : Finset (Grid ((n+1)+1)) // S.card ≤ k j}, v j i S.1
  have hm (i : ι') : Tendsto (fun j ↦ m j i) atTop (𝓝 0) := by
    apply tendsto_order.2
    refine ⟨fun _ ha ↦ (not_lt_of_ge bot_le ha).elim, ?_⟩
    intro e he
    obtain ⟨d, hd, hd'⟩ := exists_between he
    filter_upwards [hCutoff i d hd] with j hj
    have hv : m j i ≤ d := by
      apply iSup_le
      intro S
      exact (hj S.1 S.2).le
    exact hv.trans_lt hd'
  have hsum (T : Finset ι') : Tendsto (fun j ↦ ∑ i ∈ T, c i * m j i) atTop (𝓝 0) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T hi ih =>
      have hh := ENNReal.Tendsto.const_mul (hm i) (Or.inr (hc i))
      simpa only [Finset.sum_insert hi, mul_zero, add_zero] using hh.add ih
  have ht := (tendsto_const_nhds.add (hsum Finset.univ)).eventually_lt_const
    (show δ + 0 < ε by simpa using hδε)
  filter_upwards [hdiscard, ht] with j he hh S hS
  have h := frozen_cap_grid_le_sum_cutoff_products (F j) (P j) (hP j) (hcover j)
    (D j) (hD j) (R j) l u (hpatch j) c (hcompare j) (s j) S
  have hlist (i : ι') : v j i S ≤ m j i :=
    le_iSup (fun T : {T : Finset (Grid ((n+1)+1)) // T.card ≤ k j} ↦ v j i T.1) ⟨S, hS⟩
  exact (h.trans (add_le_add he (Finset.sum_le_sum
    (fun i _ ↦ mul_le_mul_right (hlist i) _)))).trans_lt hh


/-- The physical reset shadow and the frozen cap's slice holes imply a
scale-uniform displacement tail under its actual planar flux. -/
theorem exists_cap_planar_reset_displacement {ι : Type*} {a C : ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1) (hC : 0 ≤ C) :
    ∃ L : ℝ, 1 < L ∧ ∃ θ : ENNReal, 0 < θ ∧ θ < 1 ∧
      ∀ (F : FrozenCapArray n ι a C) (D : ℕ → Set (Ambient ((n+1)+1)))
        {U : Set (Ambient ((n+1)+1))} (_hzero : D 0 = F.domain)
        (_hU : IsOpen U) (_hlim : U ⊆ closure (⋃ j, D j))
        {H q : ℝ} (_hH : 0 ≤ H) (_hq : 0 ≤ q) (_hq' : q < 1)
        (_hstep : ∀ j y, y ∈ D (j+1) → ∃ v ∈ closure (D j), dist y v ≤ H*q^j)
        {r s : ℝ} (K : ℕ) (_hr : 0 < r) (_hs : r*L^K ≤ s)
        (_hbudget : H/(1-q) ≤ (min a (2/9)/(1+C))*r/2),
      ∀ᵐ x ∂capPlanarEntranceMeasure F.isOpen_domain,
        harmonicMeasure U x {y | s < dist y x} ≤ θ^K := by
  let b := min a (2/9)/(1+C)
  have hb : 0 < b := div_pos (lt_min ha (by norm_num)) (by positivity)
  obtain ⟨L, hL, θ, hθ, hθ', hshell⟩ := exteriorBall_exit_displacement_of_ae_finite
    (n := (n+1)+1) (by omega) (show 0 < b/2 by positivity)
  refine ⟨L, hL, θ, hθ, hθ', ?_⟩
  intro F D U hzero hU hlim H q hH hq hq' hstep r s K hr hscale hbudget
  have hout (x : Ambient ((n+1)+1)) (hx : 0 < x.ofLp (Fin.last n).castSucc) :
      x ∈ F.domain := Or.inl hx
  have hbase : (D 0).Nonempty := by
    rw [hzero]
    let z := horizontalLayer 0 (horizontalLayer 1 (0 : Ambient n))
    refine ⟨z, hout z ?_⟩
    change 0 < (Fin.snoc (α := fun _ : Fin ((n+1)+1) ↦ ℝ)
      (horizontalLayer 1 (0 : Ambient n)).ofLp 0) (Fin.last n).castSucc
    simp only [Fin.snoc_castSucc, horizontalLayer_height, zero_lt_one]
  have hfin := finiteExits_of_generation_shadow D hbase hH hq hq' hstep hlim
    (Fin.last n).castSucc (fun z hz ↦ F.lower_coordinate z (hzero ▸ hz))
  have hs : 0 < s := (mul_pos hr (pow_pos (zero_lt_one.trans hL) K)).trans_le hscale
  filter_upwards [capPlanarEntranceMeasure_ae_frontier F.isOpen_domain hout F.lower_coordinate]
    with x hx
  by_cases hxU : x ∈ U
  · have hhol : HoleScales U x (b/2) r L K := by
      apply generation_hole_scales D hbase hH hq hq' hstep hlim hb.le hr.le hL.le K _ hbudget
      rw [hzero]
      exact F.hole_scales ha.le ha₁ x hx hr hL.le K
    apply (measure_mono (t := (closedBall x (r*L^K))ᶜ) ?_).trans
      (hshell hU hfin hr ⟨hxU, mem_ball_self hr⟩ K hhol)
    intro y hy hy'
    exact (show s < dist y x from hy).not_ge ((mem_closedBall.mp hy').trans hscale)
  · have hset : MeasurableSet {y : Ambient ((n+1)+1) | s < dist y x} :=
      measurableSet_lt measurable_const (measurable_id.dist measurable_const)
    rw [harmonicMeasure_of_notMem hU hxU, Measure.dirac_apply' _ hset]
    simp [hs.le.not_gt]


/-- Quantitative normalization of the actual repeated cap flux.
The discarded frozen list mass and seam loss may be held at fixed
small tolerances while the continuation error vanishes. -/
theorem cap_planar_repeated_root_lists_eventually {ι : Type*} {a C : ℝ}
    (F : ℕ → FrozenCapArray n ι a C) (U : ℕ → Set (Ambient ((n+1)+1)))
    (hU : ∀ j, IsOpen (U j)) (hsub : ∀ j, (F j).domain ⊆ U j)
    (A : ℕ → ℝ) (hLower : ∀ j z, z ∈ U j → A j ≤ z.ofLp (Fin.last n).castSucc)
    (B E : ℕ → Set (Ambient ((n+1)+1)))
    (hB : ∀ j, MeasurableSet (B j)) (hE : ∀ j, MeasurableSet (E j))
    (hfoot : ∀ j, U j \ (F j).domain ⊆ B j)
    (s : ℕ → ℝ) (hs : ∀ j, 0 < s j) (k : ℕ → ℕ)
    (hclear : ∀ j x, x ∈ B j → x ∉ E j → closedBall x (s j) ⊆ B j)
    {m δ : ENNReal}
    (hseam : ∀ᶠ j in atTop, capPlanarEntranceMeasure (F j).isOpen_domain (E j) ≤ δ)
    (hOld : ∀ᶠ j in atTop, ∀ T : Finset (Grid ((n+1)+1)), T.card ≤ k j * 3^((n+1)+1) →
      capPlanarEntranceMeasure (F j).isOpen_domain (B j ∩ cellEvent (s j) T) ≤ m)
    (e : ℕ → ENNReal)
    (hmove : ∀ᶠ j in atTop, ∀ᵐ x ∂capPlanarEntranceMeasure (F j).isOpen_domain,
      x ∈ B j → x ∉ E j → harmonicMeasure (U j) x {y | s j < dist y x} ≤ e j)
    (herr : Tendsto (fun j ↦ e j *
      capPlanarEntranceMeasure (F j).isOpen_domain (B j)) atTop (𝓝 0))
    {c : ℝ≥0} (hc : 0 < c)
    (hmass : ∀ j, (c : ENNReal) ≤ capPlanarEntranceMeasure (F j).isOpen_domain (B j))
    {ε : ENNReal} (hδ : δ < ((c/2 : ℝ≥0) : ENNReal))
    (hε : m + δ < ε * ((c/2 : ℝ≥0) : ENNReal)) :
    ∀ᶠ j in atTop, ∀ S : Finset (Grid ((n+1)+1)), S.card ≤ k j →
      capPlanarEntranceMeasure (hU j) (B j ∩ cellEvent (s j) S) /
        capPlanarEntranceMeasure (hU j) (B j) < ε := by
  let b : ℝ≥0 := c/2
  have hb : 0 < b := by dsimp [b]; positivity
  have hb0 : (b : ENNReal) ≠ 0 := by exact_mod_cast hb.ne'
  have hbb : (b : ENNReal) + b = c := by
    rw [← ENNReal.coe_add]
    exact congrArg _ (add_halves c)
  change δ < (b : ENNReal) at hδ
  change m + δ < ε * (b : ENNReal) at hε
  have hsmall := (tendsto_const_nhds.add herr).eventually_lt_const
    (show δ + 0 < (b : ENNReal) by simpa only [add_zero] using hδ)
  have hnum := (tendsto_const_nhds.add herr).eventually_lt_const
    (show m + δ + 0 < ε * (b : ENNReal) by simpa only [add_zero] using hε)
  filter_upwards [hseam, hOld, hmove, hsmall, hnum] with j hj ho hm hl hn S hS
  have ht := cap_planar_nested_root_grid_transfer (F j).isOpen_domain (hU j)
    (hsub j) (fun _ hz ↦ Or.inl hz) (hLower j) (hB j) (hE j) (hfoot j)
    (hs j) (hclear j) hj ho hm
  have hlo : (b : ENNReal) ≤ capPlanarEntranceMeasure (hU j) (B j) := by
    by_contra! hbad
    have him := (hmass j).trans ht.2
    have hi : capPlanarEntranceMeasure (hU j) (B j) +
        (δ + e j * capPlanarEntranceMeasure (F j).isOpen_domain (B j)) <
        (b : ENNReal) + b := by gcongr
    rw [hbb] at hi
    exact hi.not_ge (by simpa only [add_assoc] using him)
  calc
    _ ≤ capPlanarEntranceMeasure (hU j) (B j ∩ cellEvent (s j) S) / (b : ENNReal) := by
      gcongr
    _ < ε := (ENNReal.div_lt_iff (Or.inl hb0) (Or.inl ENNReal.coe_ne_top)).2 ((ht.1 S hS).trans_lt hn)


/-- The isolated translated predecessor used in a single full-amplitude
microcell of a frozen cap. -/
def FrozenCapArray.middleProductBase {ι : Type*} {a C : ℝ}
    (F : FrozenCapArray n ι a C) (i : ι) : Set (Ambient (n+1)) :=
  upperHalfSpace n ∪ (fun v ↦ F.centers i + v) '' F.prototypes i

theorem FrozenCapArray.isOpen_middleProductBase {ι : Type*} {a C : ℝ}
    (F : FrozenCapArray n ι a C) (i : ι) : IsOpen (F.middleProductBase i) := by
  apply (isOpen_upperHalfSpace n).union
  exact (isOpenMap_add_left (F.centers i)) _ (F.prototype_open i)

/-- A retained window in the full-amplitude middle, confined to a single
microcell, is an exact common open-domain window. The comparison of the
two entrance fluxes on boundary subsets of the window is a separate input. -/
theorem FrozenCapArray.domain_inter_middle_eq_product {ι : Type*} {a C : ℝ}
    (F : FrozenCapArray n ι a C) (i : ι) (W : Set (Ambient ((n+1)+1)))
    (hW : ∀ x ∈ W,
      let t := x.ofLp (Fin.last (n+1))
      F.width ≤ t - F.lo ∧ F.width ≤ F.hi - t ∧
        dropLast (dropLast x) ∈ F.footprint t i) :
    F.domain ∩ W = (Harmonic.dropLast ⁻¹' F.middleProductBase i) ∩ W := by
  ext x
  constructor
  · rintro ⟨hx, hW'⟩
    let t := x.ofLp (Fin.last (n+1))
    obtain ⟨hl, hu, hf⟩ := hW x hW'
    have hp : capAmplitude F.lo F.hi F.width t = 1 := by
      unfold capAmplitude
      rw [min_eq_right ((le_div_iff₀ F.width_pos).2 (by simpa using le_min hl hu)),
        max_eq_left zero_le_one]
    dsimp [t] at hp
    refine ⟨?_, hW'⟩
    rcases hx with hx | ⟨hpos, j, v, hv, heq⟩
    · exact Or.inl hx
    · have hj := F.supported t j (dropLast x) ⟨hpos, v, hv, heq⟩
      have hji : j = i := by
        by_contra hne
        exact (Set.disjoint_left.mp (F.disjoint t hne)) hj hf
      subst j
      have heq' : Harmonic.dropLast x =
          F.centers i + capAmplitude F.lo F.hi F.width (x.ofLp (Fin.last (n+1))) • v := heq
      exact Or.inr ⟨v, hv, by simpa only [hp, one_smul] using heq'.symm⟩
  · rintro ⟨hx, hW'⟩
    let t := x.ofLp (Fin.last (n+1))
    obtain ⟨hl, hu, _⟩ := hW x hW'
    have hp : capAmplitude F.lo F.hi F.width t = 1 := by
      unfold capAmplitude
      rw [min_eq_right ((le_div_iff₀ F.width_pos).2 (by simpa using le_min hl hu)),
        max_eq_left zero_le_one]
    dsimp [t] at hp
    refine ⟨?_, hW'⟩
    rcases hx with hx | ⟨v, hv, heq⟩
    · exact Or.inl hx
    · refine Or.inr ⟨by simpa only [hp] using zero_lt_one, i, v, hv, ?_⟩
      change Harmonic.dropLast x = _
      simpa only [hp, one_smul] using heq.symm

end

end ABG5
