module

public import ABG5.SectorScore

/-!
# Localized meridional exit laws

In an open lateral window the new domain is a pullback of the old domain.
An exit through that window can be observed inside a finite annular prefix.
Absolute continuity of the two prefix laws transfers old harmonic null sets
to the projected new exit.
-/

@[expose] public section
namespace ABG5

open Filter Harmonic MeasureTheory Set
open scoped ENNReal NNReal Topology

noncomputable section

/-- Absolute continuity of the projected Euclidean Wiener prefix restricted
to a closed annulus, with respect to the Wiener prefix at the projected pole.
The radius is expressed in the old coordinates. -/
def AnnularPathAC {m n : ℕ} (project : C(Ambient m, Ambient n))
    (radius : Ambient n → ℝ) (a b : ℝ) : Prop :=
  ∀ (x : Ambient m) (T : Time), radius (project x) ∈ Icc a b →
    (((euclideanWiener m x).map
      (fun γ => (project.comp γ).restrict (Icc (0 : Time) T))).restrict
      {γ | ∀ t, radius (γ t) ∈ Icc a b}) ≪
      (euclideanWiener n (project x)).map (fun γ => γ.restrict (Icc (0 : Time) T))

private def holdPrefix {n : ℕ} (T : Time) (γ : C(Icc (0 : Time) T, Ambient n)) :
    Path (Ambient n) :=
  γ.comp ⟨fun t => ⟨min t T, by positivity, min_le_right t T⟩, by fun_prop⟩

private theorem measurable_holdPrefix {n : ℕ} (T : Time) :
    Measurable (holdPrefix (n := n) T) :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    ContinuousMap.measurable_eval (X := Icc (0 : Time) T) (Y := Ambient n)
      ⟨min t T, by positivity, min_le_right t T⟩

private theorem measurable_projected_prefix {m n : ℕ}
    (project : C(Ambient m, Ambient n)) (T : Time) :
    Measurable (fun γ : Path (Ambient m) =>
      (project.comp γ).restrict (Icc (0 : Time) T)) :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    project.continuous.measurable.comp (ContinuousMap.measurable_eval (t : Time))

private theorem measurable_prefix {n : ℕ} (T : Time) :
    Measurable (fun γ : Path (Ambient n) => γ.restrict (Icc (0 : Time) T)) :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    ContinuousMap.measurable_eval (t : Time)

private theorem firstExit_spec {n : ℕ} {D : Set (Ambient n)} (hD : IsOpen D)
    (γ : Path (Ambient n)) {s : Time} (h : exitTime D γ = (s : ℝ≥0∞)) :
    (∀ t < s, γ t ∈ D) ∧ γ s ∉ D := by
  have hmin : ∀ t, γ t ∉ D → s ≤ t := by
    intro t ht
    rw [← ENNReal.coe_le_coe, ← h]
    exact (exitTime_le_iff_exists hD γ t).2 ⟨t, le_rfl, ht⟩
  obtain ⟨t, ht, htout⟩ := (exitTime_le_iff_exists hD γ s).1 h.le
  exact ⟨fun t ht => by
    by_contra hOut
    exact ht.not_ge (hmin t hOut),
    (ht.antisymm (hmin t htout)) ▸ htout⟩

private theorem firstExit_eq_of_before {n : ℕ} {D : Set (Ambient n)}
    (γ : Path (Ambient n)) {s : Time} (hBefore : ∀ t < s, γ t ∈ D)
    (hOutside : γ s ∉ D) : exitTime D γ = (s : ℝ≥0∞) := by
  have hs : s ∈ outsideTimes D γ := hOutside
  rw [exitTime, ite_eq_left ⟨s, hs⟩, ENNReal.coe_inj]
  exact (csInf_le (OrderBot.bddBelow _) hs).antisymm
    (le_csInf ⟨s, hs⟩ fun t ht => le_of_not_gt fun hlt => ht (hBefore t hlt))

private def prefixExitEvent {n : ℕ} (D S : Set (Ambient n)) (T : Time) :
    Set C(Icc (0 : Time) T, Ambient n) :=
  {γ | exitTime D (holdPrefix T γ) ≤ (T : ℝ≥0∞) ∧ exitPoint D (holdPrefix T γ) ∈ S}

private theorem measurableSet_prefixExitEvent {n : ℕ} {D S : Set (Ambient n)}
    (hD : IsOpen D) (hS : MeasurableSet S) (T : Time) :
    MeasurableSet (prefixExitEvent D S T) :=
  (((isClosed_exitTime_le hD T).measurableSet).inter
    (hS.preimage (measurable_exitPoint hD))).preimage (measurable_holdPrefix T)

private theorem holdPrefix_restrict_apply {n : ℕ} (γ : Path (Ambient n))
    {T t : Time} (ht : t ≤ T) :
    holdPrefix T (γ.restrict (Icc (0 : Time) T)) t = γ t := by
  change γ (min t T) = γ t
  rw [min_eq_left ht]

private theorem prefixExitEvent_iff {n : ℕ} {D S : Set (Ambient n)}
    (hD : IsOpen D) (γ : Path (Ambient n)) (T : Time) :
    γ.restrict (Icc (0 : Time) T) ∈ prefixExitEvent D S T ↔
      exitTime D γ ≤ (T : ℝ≥0∞) ∧ exitPoint D γ ∈ S := by
  let η := holdPrefix T (γ.restrict (Icc (0 : Time) T))
  have holds : ∀ t ≤ T, η t = γ t := fun _ ht => holdPrefix_restrict_apply γ ht
  have compare {α β : Path (Ambient n)} (hEq : ∀ t ≤ T, β t = α t)
      (hα : exitTime D α ≤ (T : ℝ≥0∞)) :
      exitTime D β = exitTime D α ∧ exitPoint D β = exitPoint D α := by
    let s := (exitTime D α).toNNReal
    have hs : exitTime D α = (s : ℝ≥0∞) :=
      (ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top hα)).symm
    have hsT : s ≤ T := by rwa [hs, ENNReal.coe_le_coe] at hα
    obtain ⟨hbefore, hout⟩ := firstExit_spec hD α hs
    have hβ : exitTime D β = (s : ℝ≥0∞) := firstExit_eq_of_before β
      (fun t ht => (hEq t (ht.le.trans hsT)).symm ▸ hbefore t ht) ((hEq s hsT).symm ▸ hout)
    refine ⟨hβ.trans hs.symm, ?_⟩
    simp only [exitPoint, hs, hβ, ENNReal.toNNReal_coe, hEq s hsT]
  change (exitTime D η ≤ (T : ℝ≥0∞) ∧ exitPoint D η ∈ S) ↔ _
  constructor
  · rintro ⟨hη, hS⟩
    obtain ⟨htime, hpoint⟩ := compare (fun t ht => (holds t ht).symm) hη
    exact ⟨htime.symm ▸ hη, hpoint.symm ▸ hS⟩
  · rintro ⟨hγ, hS⟩
    obtain ⟨htime, hpoint⟩ := compare holds hγ
    exact ⟨htime.symm ▸ hγ, hpoint.symm ▸ hS⟩

private theorem prefixExitEvent_null {n : ℕ} {G S : Set (Ambient n)}
    (hG : IsOpen G) (hS : MeasurableSet S) (x : Ambient n)
    (hZero : harmonicMeasure G x S = 0) (T : Time) :
    ((euclideanWiener n x).map (fun γ => γ.restrict (Icc (0 : Time) T)))
      (prefixExitEvent G S T) = 0 := by
  rw [Measure.map_apply (measurable_prefix T) (measurableSet_prefixExitEvent hG hS T)]
  rw [harmonicMeasure_apply_eq_exitEvent x hG hS] at hZero
  apply measure_mono_null _ hZero
  intro γ hγ
  obtain ⟨hT, hγS⟩ := (prefixExitEvent_iff hG γ T).mp hγ
  exact ⟨ne_top_of_le_ne_top ENNReal.coe_ne_top hT, hγS⟩

private theorem exists_rational_prefix_window {n : ℕ} {W : Set (Ambient n)}
    (hW : IsOpen W) (γ : Path (Ambient n)) {s : Time}
    (hBefore : ∀ t < s, γ t ∈ W) (hAt : γ s ∈ W) :
    ∃ q : ℚ, let T := (q : ℝ).toNNReal
      s < T ∧ ∀ t ≤ T, γ t ∈ W := by
  have hNear : ∀ᶠ t in 𝓝 s, γ t ∈ W :=
    γ.continuous.continuousAt.eventually (hW.mem_nhds hAt)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hNear
  obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn (lt_add_of_pos_right (s : ℝ) hε)
  let T := (q : ℝ).toNNReal
  have hT : (T : ℝ) = (q : ℝ) := Real.coe_toNNReal _ ((NNReal.coe_nonneg s).trans hqlo.le)
  have hsT : s < T := by exact_mod_cast (show (s : ℝ) < (T : ℝ) by rwa [hT])
  refine ⟨q, hsT, fun t ht => ?_⟩
  by_cases hts : t < s
  · exact hBefore t hts
  · apply hball
    change dist t s < ε
    rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast (le_of_not_gt hts)))]
    have ht' : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht
    linarith

private theorem local_projected_exit_null {m n : ℕ} {project : C(Ambient m, Ambient n)}
    {radius : Ambient n → ℝ} {a b : ℝ} (hRadius : Continuous radius)
    (hAC : AnnularPathAC project radius a b)
    {G S : Set (Ambient n)} {W A : Set (Ambient m)} (hG : IsOpen G) (hW : IsOpen W)
    (hS : MeasurableSet S) (hA : MeasurableSet A)
    (hAW : A ⊆ W) (hAS : A ⊆ project ⁻¹' S)
    (hWAnn : W ⊆ (radius ∘ project) ⁻¹' Ioo a b)
    (x : Ambient m) (hx : x ∈ project ⁻¹' G ∩ W) (hNull : harmonicMeasure G (project x) S = 0) :
    harmonicMeasure (project ⁻¹' G ∩ W) x A = 0 := by
  let D := project ⁻¹' G ∩ W
  have hD : IsOpen D := (hG.preimage project.continuous).inter hW
  let B (q : ℚ) : Set (Path (Ambient m)) :=
    let T := (q : ℝ).toNNReal
    (fun γ : Path (Ambient m) => (project.comp γ).restrict (Icc (0 : Time) T)) ⁻¹'
      (prefixExitEvent G S T ∩ {γ | ∀ t, radius (γ t) ∈ Icc a b})
  have hK (T : Time) : MeasurableSet
      {γ : C(Icc (0 : Time) T, Ambient n) | ∀ t, radius (γ t) ∈ Icc a b} := by
    rw [show {γ : C(Icc (0 : Time) T, Ambient n) | ∀ t, radius (γ t) ∈ Icc a b} =
      ⋂ t, {γ : C(Icc (0 : Time) T, Ambient n) | radius (γ t) ∈ Icc a b} by ext; simp]
    exact (isClosed_iInter fun t => isClosed_Icc.preimage
      (hRadius.comp (continuous_eval.comp (continuous_id.prodMk continuous_const)))).measurableSet
  have hB (q : ℚ) : euclideanWiener m x (B q) = 0 := by
    let T := (q : ℝ).toNNReal
    have hEnd := (hAC x T (Ioo_subset_Icc_self (hWAnn hx.2)))
      (prefixExitEvent_null hG hS (project x) hNull T)
    have hE := measurableSet_prefixExitEvent hG hS T
    rw [Measure.restrict_apply hE,
      Measure.map_apply (measurable_projected_prefix project T)
        (hE.inter (hK T))] at hEnd
    exact hEnd
  have hCover : exitEvent D A ⊆ ⋃ q, B q := by
    intro γ hγ
    let s := (exitTime D γ).toNNReal
    have hs : exitTime D γ = (s : ℝ≥0∞) := (ENNReal.coe_toNNReal hγ.1).symm
    obtain ⟨hBefore, hOutside⟩ := firstExit_spec hD γ hs
    have hγA : γ s ∈ A := hγ.2
    obtain ⟨q, hsT, hWindow⟩ := exists_rational_prefix_window hW γ
      (fun t ht => (hBefore t ht).2) (hAW hγA)
    let T := (q : ℝ).toNNReal
    let η := project.comp γ
    have hη : exitTime G η = (s : ℝ≥0∞) := firstExit_eq_of_before η
      (fun t ht => (hBefore t ht).1) (fun h => hOutside ⟨h, hAW hγA⟩)
    have hηS : exitPoint G η ∈ S := by
      rw [exitPoint, hη, ENNReal.toNNReal_coe]
      exact hAS hγA
    refine mem_iUnion.2 ⟨q, ?_, ?_⟩
    · apply (prefixExitEvent_iff hG η T).mpr
      exact ⟨hη.trans_le (ENNReal.coe_le_coe.mpr hsT.le), hηS⟩
    · intro t
      exact Ioo_subset_Icc_self (hWAnn (hWindow (t : Time) t.2.2))
  rw [harmonicMeasure_apply_eq_exitEvent x hD hA]
  exact measure_mono_null hCover (measure_iUnion_null_iff.mpr hB)

/-- In an open annular window where the new domain is the pullback of the old
one, projected lateral exits inherit the old harmonic null sets. The proof
uses local Brownian continuation and annular absolute continuity on finite
prefixes. -/
theorem projected_harmonicMeasure_restrict_ac_of_annular_path {m n : ℕ} (hn : 0 < n)
    {project : C(Ambient m, Ambient n)} {radius : Ambient n → ℝ} {a b : ℝ}
    (hRadius : Continuous radius) (hAC : AnnularPathAC project radius a b)
    {U W L : Set (Ambient m)} {G : Set (Ambient n)} {p : Ambient m} {g : Ambient n}
    (hU : IsOpen U) (hW : IsOpen W) (hG : IsOpen G) (hGc : IsPreconnected G)
    (hGF : ∀ x ∈ G, ∀ᵐ γ ∂euclideanWiener n x, exitTime G γ ≠ ⊤)
    (hp : p ∈ U) (hg : g ∈ G) (hL : MeasurableSet L) (hLW : L ⊆ W)
    (hWindow : U ∩ W = project ⁻¹' G ∩ W)
    (hWAnn : W ⊆ (radius ∘ project) ⁻¹' Ioo a b) :
    ((harmonicMeasure U p).restrict L).map project ≪ harmonicMeasure G g := by
  refine Measure.AbsolutelyContinuous.mk fun S hS hZero => ?_
  rw [Measure.map_apply project.continuous.measurable hS,
    Measure.restrict_apply (hS.preimage project.continuous.measurable)]
  have hTarget := (hS.preimage project.continuous.measurable).inter hL
  apply harmonicMeasure_local_null hU hW hTarget
    (fun _ h => hLW h.2) hp
  intro x hx
  rw [hWindow] at hx ⊢
  exact local_projected_exit_null hRadius hAC hG hW hS hTarget (fun _ h => hLW h.2)
    (fun _ h => h.1) hWAnn x hx
    (harmonicMeasure_null_of_pole hn hG hGc hS hGF hg hx.1 hZero)


/-- The sector's meridional projection in the Euclidean Wiener coordinates. -/
def sectorProject {k : ℕ} (base : Space k ≃L[ℝ] ℝ × Ambient (k + 2)) (R : ℝ) :
    C(Space (k + 1), Space k) :=
  ⟨base.symm ∘ meridional R ∘ sectorCoordinates base,
    base.symm.continuous.comp ((continuous_meridional R).comp (sectorCoordinates base).continuous)⟩

/-- The radial coordinate of a projected point, before translating by `-R`. -/
def meridionalRadius {k : ℕ} (base : Space k ≃L[ℝ] ℝ × Ambient (k + 2)) (R : ℝ)
    (x : Space k) : ℝ :=
  (base x).1 + R

theorem meridionalRadius_sectorProject {k : ℕ}
    (base : Space k ≃L[ℝ] ℝ × Ambient (k + 2)) (R : ℝ) (v : Space (k + 1)) :
    meridionalRadius base R (sectorProject base R v) =
      Real.sqrt (((sectorCoordinates base v).1.1 + R)^2 + (sectorCoordinates base v).2^2) := by
  simp [meridionalRadius, sectorProject, meridional]

/-- The inherited boundary patch projects absolutely continuously to the
ordinary old harmonic measure under the annular prefix hypothesis. -/
theorem sector_projected_harmonicMeasure_restrict_ac {k : ℕ}
    (base : Space k ≃L[ℝ] ℝ × Ambient (k + 2)) {R a b : ℝ}
    (hAC : AnnularPathAC (sectorProject base R) (meridionalRadius base R) a b)
    {U W L : Set (Space (k + 1))} {G : Set (Space k)} {p : Space (k + 1)} {g : Space k}
    (hU : IsOpen U) (hW : IsOpen W) (hG : IsOpen G) (hGc : IsPreconnected G)
    (hGF : ∀ x ∈ G, ∀ᵐ γ ∂euclideanWiener _ x, exitTime G γ ≠ ⊤)
    (hp : p ∈ U) (hg : g ∈ G) (hL : MeasurableSet L) (hLW : L ⊆ W)
    (hWindow : U ∩ W = (base.symm ∘ meridional R ∘ sectorCoordinates base) ⁻¹' G ∩ W)
    (hAnn : ∀ v ∈ W, Real.sqrt
      (((sectorCoordinates base v).1.1 + R)^2 + (sectorCoordinates base v).2^2) ∈ Ioo a b) :
    ((harmonicMeasure U p).restrict L).map
      (base.symm ∘ meridional R ∘ sectorCoordinates base) ≪ harmonicMeasure G g := by
  have hRad : Continuous (meridionalRadius base R) :=
    (continuous_fst.comp base.continuous).add continuous_const
  exact projected_harmonicMeasure_restrict_ac_of_annular_path
    (by omega) hRad hAC hU hW hG hGc hGF hp hg hL hLW hWindow (fun v hv => by
      change meridionalRadius base R (sectorProject base R v) ∈ Ioo a b
      rw [meridionalRadius_sectorProject]
      exact hAnn v hv)

/-- The score of the glued domain is the score of its isolated active root
when the annular prefix law supplies the inherited lateral comparison. -/
theorem wolff_eq_isolated_active_score_of_annular_path {k : ℕ}
    (base : Space k ≃L[ℝ] ℝ × Ambient (k + 2))
    {U V W S L F Wl : Set (Space (k + 1))} {G : Set (Space k)}
    {p q : Space (k + 1)} {g : Space k} {R a b : ℝ} {B : ℝ≥0}
    (hU : IsOpen U) (hV : IsOpen V) (hW : IsOpen W) (hG : IsOpen G)
    (hUC : IsPreconnected U) (hVC : IsPreconnected V) (hGC : IsPreconnected G)
    (hUF : ∀ x ∈ U, ∀ᵐ γ ∂euclideanWiener _ x, exitTime U γ ≠ ⊤)
    (hVF : ∀ x ∈ V, ∀ᵐ γ ∂euclideanWiener _ x, exitTime V γ ≠ ⊤)
    (hGF : ∀ x ∈ G, ∀ᵐ γ ∂euclideanWiener _ x, exitTime G γ ≠ ⊤)
    (hWindow : U ∩ W = V ∩ W) (hS : MeasurableSet S)
    (hSW : S ⊆ W) (hSU : S ⊆ Uᶜ) (hSV : S ⊆ Vᶜ) (hp : p ∈ U) (hq : q ∈ V) (hg : g ∈ G)
    (hL : MeasurableSet L) (hF : MeasurableSet F)
    (hfull : harmonicMeasure U p (S ∪ L ∪ F)ᶜ = 0)
    (hpos : ∀ v ∈ L, 0 < (sectorCoordinates base v).1.1 + R)
    (hrad : ∀ v ∈ L, Real.sqrt
      (((sectorCoordinates base v).1.1 + R)^2 + (sectorCoordinates base v).2^2) ≤ B)
    (hWl : IsOpen Wl) (hLWl : L ⊆ Wl)
    (hLateral : U ∩ Wl = (base.symm ∘ meridional R ∘ sectorCoordinates base) ⁻¹' G ∩ Wl)
    (hAnn : ∀ v ∈ Wl, Real.sqrt
      (((sectorCoordinates base v).1.1 + R)^2 + (sectorCoordinates base v).2^2) ∈ Ioo a b)
    (hAC : AnnularPathAC (sectorProject base R) (meridionalRadius base R) a b)
    (hInherited : upperHausdorffDimension (harmonicMeasure G g) + 1 ≤
      upperHausdorffDimension (harmonicMeasure V q))
    (hFlat : dimH F ≤ upperHausdorffDimension (harmonicMeasure V q))
    (hActive : upperHausdorffDimension ((harmonicMeasure V q).restrict S) =
      upperHausdorffDimension (harmonicMeasure V q)) :
    wolff U p = wolff V q := by
  have hProjected := sector_projected_harmonicMeasure_restrict_ac base hAC hU hWl hG hGC
    hGF hp hg hL hLWl hLateral hAnn
  exact wolff_eq_isolated_active_score base hU hV hW hG hUC hVC hUF hVF hWindow
    hS hSW hSU hSV hp hq hL hF hfull hpos hrad hProjected hInherited hFlat hActive

end

end ABG5
