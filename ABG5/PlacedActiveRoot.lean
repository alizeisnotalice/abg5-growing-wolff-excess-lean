module

public import ABG5.GluedBoundaryCover
public import Harmonic.ExitSimilarity
import Harmonic.HalfSpaceExit

/-!
# Placement of an outward active root

Scale the compact lower support into an open window about a point of the
old base plane, translated beyond the inherited support in the appended
direction. The similarity preserves the upper half-space and transports the
ordinary Brownian exit measure at the marked pole.
-/

@[expose] public section
namespace ABG5

open Filter Harmonic MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

noncomputable section

/-- A positive affine similarity preserves the upper Hausdorff dimension of
ordinary harmonic measure at the transformed pole. -/
theorem upperHausdorffDimension_harmonicMeasure_similarity {d : ℕ}
    (a : Ambient d) {r : ℝ} (hr : 0 < r) (L : Ambient d ≃ₗᵢ[ℝ] Ambient d)
    {D : Set (Ambient d)} (hD : IsOpen D) (q : Ambient d) :
    upperHausdorffDimension
        (harmonicMeasure (exitSimilarity a hr L '' D) (exitSimilarity a hr L q)) =
      upperHausdorffDimension (harmonicMeasure D q) := by
  let e := exitSimilarity a hr L
  let μ := harmonicMeasure D q
  have hDist (x y : Ambient d) : dist (e x) (e y) = r * dist x y := by
    change dist (a + r • L x) (a + r • L y) = _
    rw [dist_add_left, dist_smul₀, L.isometry.dist_eq, Real.norm_of_nonneg hr.le]
  have hLip : LipschitzWith r.toNNReal e := LipschitzWith.of_dist_le_mul fun x y => by
    rw [hDist, Real.coe_toNNReal _ hr.le]
  have hAnti : AntilipschitzWith r⁻¹.toNNReal e := AntilipschitzWith.of_le_mul_dist fun x y => by
    rw [hDist, Real.coe_toNNReal _ (inv_nonneg.mpr hr.le), ← mul_assoc,
      inv_mul_cancel₀ hr.ne', one_mul]
  rw [← harmonicMeasure_map_similarity a hr L hD q]
  change upperHausdorffDimension (μ.map e) = upperHausdorffDimension μ
  apply le_antisymm
  · apply le_upperHausdorffDimension
    intro S hS hFull
    have hImage : MeasurableSet (e '' S) := e.measurableEmbedding.measurableSet_image' hS
    have hZero : μ.map e (e '' S)ᶜ = 0 := by
      rw [Measure.map_apply e.measurable hImage.compl, preimage_compl, e.injective.preimage_image, hFull]
    exact (upperHausdorffDimension_le_dimH hImage hZero).trans (hLip.dimH_image_le S)
  · apply le_upperHausdorffDimension
    intro S hS hFull
    have hZero : μ (e ⁻¹' S)ᶜ = 0 := by
      rwa [← preimage_compl, ← Measure.map_apply e.measurable hS.compl]
    exact (upperHausdorffDimension_le_dimH (hS.preimage e.measurable) hZero).trans
      (hAnti.dimH_preimage_le S)

private theorem exists_positive_scale_image_subset {d : ℕ} {K W : Set (Ambient d)}
    (hK : IsCompact K) (hW : IsOpen W) {a : Ambient d} (ha : a ∈ W) :
    ∃ r : ℝ, 0 < r ∧ (fun x : Ambient d => a + r • x) '' K ⊆ W := by
  obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.1 hW a ha
  obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall 0
  let C := max M 0 + 1
  let r := ε / (2 * C)
  have hC : 0 < C := by dsimp [C]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hRatio : r * C = ε / 2 := by
    dsimp [r]
    field_simp
  refine ⟨r, hr, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  apply hBall
  have hxM : ‖x‖ ≤ M := by simpa only [Metric.mem_closedBall, dist_zero_right] using hM hx
  have hMC : M < C := (le_max_left _ _).trans_lt (lt_add_one _)
  change dist (a + r • x) a < ε
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  exact (mul_lt_mul_of_pos_left (hxM.trans_lt hMC) hr).trans (hRatio.symm ▸ half_lt_self hε)

private theorem isOpen_oldGluingBox {d : ℕ} (lower upper : Fin d → ℝ) :
    IsOpen (gluingBox lower upper) := by
  rw [show gluingBox lower upper =
    ⋂ i, (fun x : Ambient d => x.ofLp i) ⁻¹' Ioo (lower i) (upper i) by
      ext x
      simp [gluingBox]]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i)

/-- Extension of the original axis box only in the appended coordinate. -/
def extendedGluingBox {d : ℕ} (lower upper : Fin d → ℝ) (T : ℝ) : Set (Ambient (d+1)) :=
  gluingBox (Fin.snoc (α := fun _ => ℝ) lower (-T)) (Fin.snoc (α := fun _ => ℝ) upper T)

theorem mem_extendedGluingBox {d : ℕ} {lower upper : Fin d → ℝ} {T : ℝ}
    {v : Ambient (d+1)} :
    v ∈ extendedGluingBox lower upper T ↔
      dropLast v ∈ gluingBox lower upper ∧ v.ofLp (Fin.last d) ∈ Ioo (-T) T := by
  constructor
  · intro hv
    refine ⟨fun i => ?_, ?_⟩
    · change v.ofLp i.castSucc ∈ _
      simpa only [Fin.snoc_castSucc] using hv i.castSucc
    · simpa only [Fin.snoc_last] using hv (Fin.last d)
  · rintro ⟨hv, ht⟩ i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using ht
    · simpa only [Fin.snoc_castSucc, dropLast, WithLp.ofLp_toLp] using hv j

private theorem exitSimilarity_mem_gluingHalfSpace {d : ℕ} (i : Fin d) (a : Ambient d)
    {r : ℝ} (hr : 0 < r) (ha : a.ofLp i = 0) (x : Ambient d) :
    exitSimilarity a hr (LinearIsometryEquiv.refl ℝ (Ambient d)) x ∈ gluingHalfSpace i ↔
      x ∈ gluingHalfSpace i := by
  change 0 < a.ofLp i + r * x.ofLp i ↔ 0 < x.ofLp i
  rw [ha, zero_add, mul_pos_iff_of_pos_left hr]

private theorem exitSimilarity_image_gluingHalfSpace {d : ℕ} (i : Fin d) (a : Ambient d)
    {r : ℝ} (hr : 0 < r) (ha : a.ofLp i = 0) :
    exitSimilarity a hr (LinearIsometryEquiv.refl ℝ (Ambient d)) '' gluingHalfSpace i =
      gluingHalfSpace i := by
  let e := exitSimilarity a hr (LinearIsometryEquiv.refl ℝ (Ambient d))
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (exitSimilarity_mem_gluingHalfSpace i a hr ha y).2 hy
  · intro hx
    exact ⟨e.symm x, (exitSimilarity_mem_gluingHalfSpace i a hr ha (e.symm x)).1
      ((e.apply_symm_apply x).symm ▸ hx), e.apply_symm_apply x⟩

private theorem exitSimilarity_image_closed_support {d : ℕ} (i : Fin d) (a : Ambient d)
    {r : ℝ} (hr : 0 < r) (ha : a.ofLp i = 0) (A : Set (Ambient d)) :
    let e := exitSimilarity a hr (LinearIsometryEquiv.refl ℝ (Ambient d))
    e '' closure (A \ gluingHalfSpace i) = closure ((e '' A) \ gluingHalfSpace i) := by
  dsimp only
  rw [Homeomorph.image_closure, Set.image_sdiff (exitSimilarity a hr _).injective,
    exitSimilarity_image_gluingHalfSpace i a hr ha]

/-- A domain whose lower support is compact has almost surely finite exit,
uniformly in the choice of pole in the sense of holding at every pole. -/
theorem ae_finiteExit_of_compact_lower_support {d : ℕ} (vertical : Fin d)
    {A : Set (Ambient d)} (hCompact : IsCompact (closure (A \ gluingHalfSpace vertical)))
    (q : Ambient d) : ∀ᵐ γ ∂euclideanWiener d q, exitTime A γ ≠ ⊤ := by
  let height : Ambient d → ℝ := fun x => x.ofLp vertical
  have hHeight : Continuous height := PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) _
  obtain ⟨a, ha⟩ := (hCompact.image hHeight).bddBelow
  apply euclideanWiener_ae_finiteExit_of_lower_coordinate_bound q vertical (a := min a 0)
  intro x hx
  by_cases hUpper : x ∈ gluingHalfSpace vertical
  · exact (min_le_right _ _).trans (show 0 ≤ x.ofLp vertical from (show 0 < x.ofLp vertical from hUpper).le)
  · exact (min_le_left _ _).trans (ha ⟨x, subset_closure ⟨hx, hUpper⟩, rfl⟩)


/-- A nonempty original box whose vertical interval contains zero has an
explicit anchor on the base plane. -/
theorem exists_gluingBox_base_point {d : ℕ} (vertical : Fin d) (lower upper : Fin d → ℝ)
    (hIntervals : ∀ i, lower i < upper i)
    (hLower : lower vertical < 0) (hUpper : 0 < upper vertical) :
    ∃ x ∈ gluingBox lower upper, x.ofLp vertical = 0 := by
  classical
  let x : Ambient d := WithLp.toLp 2 (fun i =>
    if i = vertical then 0 else (lower i + upper i) / 2)
  refine ⟨x, ?_, by simp [x]⟩
  intro i
  by_cases hi : i = vertical
  · subst i
    exact ⟨by simpa [x] using hLower, by simpa [x] using hUpper⟩
  · have h := hIntervals i
    change (if i = vertical then 0 else (lower i + upper i)/2) ∈ Ioo (lower i) (upper i)
    rw [ite_eq_right hi]
    exact ⟨by linarith, by linarith⟩

/-- Place the outward active template by a positive homothety and a
translation parallel to the base plane. The two closed lower supports fit in
the same old-coordinate box with only the appended interval enlarged. -/
theorem exists_placed_active_root {n : ℕ} (vertical : Fin (n+1))
    (lower upper : Fin (n+1) → ℝ) {T : ℝ} {K A : Set (Ambient ((n+1)+1))}
    {x₀ : Ambient (n+1)} {q : Ambient ((n+1)+1)}
    (hx₀ : x₀ ∈ gluingBox lower upper) (hxHeight : x₀.ofLp vertical = 0)
    (hK : K ⊆ extendedGluingBox lower upper T)
    (hA : IsOpen A) (hAC : IsPreconnected A) (hq : q ∈ A)
    (hCore : gluingHalfSpace vertical.castSucc ⊆ A)
    (hCompact : IsCompact (closure (A \ gluingHalfSpace vertical.castSucc))) :
    ∃ (r : ℝ) (hr : 0 < r) (a : Ambient ((n+1)+1)) (gap T' : ℝ),
      let e := exitSimilarity a hr (LinearIsometryEquiv.refl ℝ (Ambient ((n+1)+1)))
      let A' := e '' A
      let J := closure (A' \ gluingHalfSpace vertical.castSucc)
      a.ofLp vertical.castSucc = 0 ∧ dropLast a = x₀ ∧ max T 0 < gap ∧ gap < T' ∧
      K ⊆ extendedGluingBox lower upper T' ∧ J ⊆ extendedGluingBox lower upper T' ∧
      (∀ v ∈ J, gap < v.ofLp (Fin.last (n+1))) ∧ Disjoint K J ∧ IsCompact J ∧
      IsOpen A' ∧ IsPreconnected A' ∧ e q ∈ A' ∧ gluingHalfSpace vertical.castSucc ⊆ A' ∧
      (∀ x : Ambient (n+1), planeEmbed x ∈ A' → x ∈ gluingHalfSpace vertical) ∧
      (∀ p : Ambient ((n+1)+1), ∀ᵐ γ ∂euclideanWiener _ p, exitTime A' γ ≠ ⊤) ∧
      upperHausdorffDimension (harmonicMeasure A' (e q)) =
        upperHausdorffDimension (harmonicMeasure A q) := by
  let gap := max T 0 + 1
  let a : Ambient ((n+1)+1) := WithLp.toLp 2
    (Fin.snoc (α := fun _ => ℝ) x₀.ofLp (gap + 1))
  let y : Ambient ((n+1)+1) → ℝ := fun v => v.ofLp (Fin.last (n+1))
  let W := (dropLast : Ambient ((n+1)+1) → Ambient (n+1)) ⁻¹' gluingBox lower upper ∩
    y ⁻¹' Ioi gap
  have hGap : max T 0 < gap := lt_add_one _
  have hGapT : T < gap := (le_max_left _ _).trans_lt hGap
  have hGap0 : 0 < gap := (le_max_right _ _).trans_lt hGap
  have hY : Continuous y := PiLp.continuous_apply 2 (fun _ : Fin ((n+1)+1) => ℝ) _
  have hW : IsOpen W :=
    ((isOpen_oldGluingBox lower upper).preimage (continuous_dropLast (n+1))).inter
      (isOpen_Ioi.preimage hY)
  have hAHeight : a.ofLp vertical.castSucc = 0 := by simpa [a] using hxHeight
  have hADrop : dropLast a = x₀ := by
    apply WithLp.ofLp_injective 2
    funext i
    simp [dropLast, a]
  have hALast : y a = gap + 1 := by simp [y, a]
  have haW : a ∈ W := by
    change dropLast a ∈ gluingBox lower upper ∧ gap < y a
    rw [hADrop, hALast]
    exact ⟨hx₀, lt_add_one gap⟩
  obtain ⟨r, hr, hPlace⟩ := exists_positive_scale_image_subset hCompact hW haW
  let e := exitSimilarity a hr (LinearIsometryEquiv.refl ℝ (Ambient ((n+1)+1)))
  let A' := e '' A
  let H := gluingHalfSpace vertical.castSucc
  let J := closure (A' \ H)
  have hRootImg : e '' closure (A \ H) = J :=
    exitSimilarity_image_closed_support vertical.castSucc a hr hAHeight A
  have hJ : J ⊆ W := by
    rw [← hRootImg]
    exact hPlace
  have hJCompact : IsCompact J := hRootImg ▸ hCompact.image e.continuous
  obtain ⟨b, hb⟩ := (hJCompact.image hY).bddAbove
  let T' := max b gap + 1
  have hGapT' : gap < T' := (le_max_right _ _).trans_lt (lt_add_one _)
  have hT' : T < T' := hGapT.trans hGapT'
  have hT'0 : 0 < T' := hGap0.trans hGapT'
  have hKNew : K ⊆ extendedGluingBox lower upper T' := by
    intro v hv
    obtain ⟨hBase, hLo, hHi⟩ := mem_extendedGluingBox.mp (hK hv)
    exact mem_extendedGluingBox.mpr ⟨hBase, (neg_lt_neg hT').trans hLo, hHi.trans hT'⟩
  have hJNew : J ⊆ extendedGluingBox lower upper T' := by
    intro v hv
    have hWv := hJ hv
    have hRadHi : y v < T' := (hb ⟨v, hv, rfl⟩).trans_lt
      ((le_max_left _ _).trans_lt (lt_add_one _))
    exact mem_extendedGluingBox.mpr ⟨hWv.1, (neg_lt_zero.mpr hT'0).trans
      (hGap0.trans hWv.2), hRadHi⟩
  have hDisjoint : Disjoint K J := by
    refine disjoint_left.2 fun v hKv hJv => ?_
    have hVK := (mem_extendedGluingBox.mp (hK hKv)).2.2
    have hVJ : gap < y v := (hJ hJv).2
    exact (hVJ.trans hVK).not_ge hGapT.le
  have hA'Core : H ⊆ A' := by
    calc
      H = e '' H := (exitSimilarity_image_gluingHalfSpace vertical.castSucc a hr hAHeight).symm
      _ ⊆ e '' A := image_mono hCore
  have hZeroSection : ∀ x : Ambient (n+1), planeEmbed x ∈ A' → x ∈ gluingHalfSpace vertical := by
    intro x hx
    by_contra hOutside
    have hV : planeEmbed x ∉ H := by
      intro hv
      apply hOutside
      change 0 < x.ofLp vertical
      change 0 < (planeEmbed x).ofLp vertical.castSucc at hv
      simpa only [planeEmbed, WithLp.ofLp_toLp, Fin.snoc_castSucc] using hv
    have hVJ : planeEmbed x ∈ J := subset_closure ⟨hx, hV⟩
    have hVGap : gap < y (planeEmbed x) := (hJ hVJ).2
    have hy0 : y (planeEmbed x) = 0 := by simp [y, planeEmbed]
    exact hGap0.not_ge (hy0 ▸ hVGap).le
  exact ⟨r, hr, a, gap, T', hAHeight, hADrop, hGap, hGapT', hKNew, hJNew,
    (fun _ hv => (hJ hv).2), hDisjoint, hJCompact, e.isOpenMap A hA,
    hAC.image _ e.continuous.continuousOn, ⟨q, hq, rfl⟩, hA'Core, hZeroSection,
    ae_finiteExit_of_compact_lower_support vertical.castSucc hJCompact,
    upperHausdorffDimension_harmonicMeasure_similarity a hr _ hA q⟩


theorem convex_gluingBox {d : ℕ} (lower upper : Fin d → ℝ) :
    Convex ℝ (gluingBox lower upper) := by
  rw [show gluingBox lower upper =
    ⋂ i, (fun x : Ambient d => x.ofLp i) ⁻¹' Ioo (lower i) (upper i) by
      ext x
      simp [gluingBox]]
  exact convex_iInter fun i => (convex_Ioo (lower i) (upper i)).linear_preimage
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin d => ℝ) i).toLinearMap

theorem convex_gluingHalfSpace {d : ℕ} (i : Fin d) :
    Convex ℝ (gluingHalfSpace i) :=
  (convex_Ioi (0 : ℝ)).linear_preimage
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin d => ℝ) i).toLinearMap


/-- A horizontal radial direction leaves a distinct transverse height
coordinate. The physical inherited precursor is the connected sector lift
in that chart whenever the old lower points have positive shifted radius. -/
theorem isPreconnected_inheritedPrecursor {n : ℕ} (σ : Equiv.Perm (Fin (n+1)))
    (vertical : Fin (n+1)) {G : Set (Ambient (n+1))} {R c : ℝ} (hc : 0 < c)
    (hVert : vertical ≠ σ (Fin.last n)) (hGC : IsPreconnected G)
    (hCore : gluingHalfSpace vertical ⊆ G)
    (hRad : ∀ x ∈ G, x ∉ gluingHalfSpace vertical → 0 < x.ofLp (σ (Fin.last n)) + R) :
    IsPreconnected (inheritedPrecursor σ vertical R c G) := by
  let base := permutedSectorBase σ
  let chart := sectorCoordinates base
  let old := base.symm ⁻¹' G
  have hTransverse : σ.symm vertical ≠ Fin.last n := by
    intro h
    exact hVert (by simpa using congrArg σ h)
  obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr hTransverse
  let core := gluingHalfSpace i
  have hCoord (x : Ambient (n+1)) : (base x).2.ofLp i = x.ofLp vertical := by
    change x.ofLp (σ i.castSucc) = _
    rw [hi, σ.apply_symm_apply]
  have hCoreOpen : IsOpen core :=
    isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i)
  have hCoreConn : IsConnected core := by
    refine ⟨⟨WithLp.toLp 2 (fun _ : Fin n => (1 : ℝ)), ?_⟩,
      (convex_gluingHalfSpace i).isPreconnected⟩
    change (0 : ℝ) < 1
    norm_num
  have hOldConn : IsPreconnected old := base.symm.toHomeomorph.isPreconnected_preimage.mpr hGC
  have hOldCore : univ ×ˢ core ⊆ old := by
    intro x hx
    apply hCore
    change 0 < (base.symm x).ofLp vertical
    rw [← hCoord (base.symm x), base.apply_symm_apply]
    exact hx.2
  have hOldRad : ∀ x ∈ old, x.2 ∉ core → 0 < x.1 + R := by
    intro x hx hout
    have hn : base.symm x ∉ gluingHalfSpace vertical := by
      intro h
      apply hout
      change 0 < x.2.ofLp i
      rw [← base.apply_symm_apply x, hCoord]
      exact h
    have hp := hRad (base.symm x) hx hn
    rw [← permutedSectorBase_fst σ (base.symm x), base.apply_symm_apply] at hp
    exact hp
  have hPhys :
      inheritedPrecursor σ vertical R c G = chart ⁻¹' sectorLift old core R c := by
    ext v
    change (v ∈ gluingHalfSpace vertical.castSucc ∨
      (v ∈ gluingSector σ R c ∧ permutedSectorProjection σ R v ∈ G)) ↔
      (((chart v).1 ∈ univ ×ˢ core) ∨
        ((chart v) ∈ angularSector R c ∧ base.symm (meridional R (chart v)) ∈ G))
    have hC : v ∈ gluingHalfSpace vertical.castSucc ↔ (chart v).1 ∈ univ ×ˢ core := by
      simp only [mem_prod, mem_univ, true_and]
      change 0 < v.ofLp vertical.castSucc ↔ 0 < (base (dropLast v)).2.ofLp i
      rw [hCoord]
      rfl
    rw [hC, permutedSectorProjection_apply]
    rfl
  rw [hPhys]
  exact chart.toHomeomorph.isPreconnected_preimage.mpr
    (isPreconnected_sectorLift hc hOldConn hCoreOpen hCoreConn hOldCore hOldRad)

/-- The bounded gluing retains connectedness of the two precursors when
both closed lower supports fit in the clipping box. -/
theorem isPreconnected_protectedGluing {n : ℕ} (σ : Equiv.Perm (Fin (n+1)))
    (vertical : Fin (n+1)) {R c : ℝ} {G : Set (Ambient (n+1))}
    {A : Set (Ambient ((n+1)+1))} (lower upper : Fin ((n+1)+1) → ℝ)
    (hD : IsPreconnected (inheritedPrecursor σ vertical R c G))
    (hA : IsPreconnected A) (hCore : gluingHalfSpace vertical.castSucc ⊆ A)
    (hK : closure (inheritedPrecursor σ vertical R c G \
      gluingHalfSpace vertical.castSucc) ⊆ gluingBox lower upper)
    (hJ : closure (A \ gluingHalfSpace vertical.castSucc) ⊆ gluingBox lower upper) :
    IsPreconnected (protectedGluing σ vertical R c G A lower upper) := by
  let H := gluingHalfSpace vertical.castSucc
  let D := inheritedPrecursor σ vertical R c G
  let P := gluingBox lower upper
  have hH : IsOpen H :=
    isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin ((n+1)+1) => ℝ) _)
  have hHD : H ⊆ D := fun _ h => Or.inl h
  let a : Ambient ((n+1)+1) := WithLp.toLp 2 (fun _ => 1)
  have ha : a ∈ H := by change (0 : ℝ) < 1; norm_num
  have hUnion : IsPreconnected (D ∪ A) := hD.union a (hHD ha) (hCore ha) hA
  apply isPreconnected_clip_of_core hUnion hH (isOpen_oldGluingBox lower upper)
    (fun _ h => Or.inl (hHD h)) _ ((convex_gluingHalfSpace _).inter
      (convex_gluingBox lower upper)).isPreconnected
  rintro v ⟨hv | hv, hOut⟩
  · exact hK (subset_closure ⟨hv, hOut⟩)
  · exact hJ (subset_closure ⟨hv, hOut⟩)

/-- The literal bounded protected gluing has the isolated active root's score.
The remaining comparisons are the old projected dimension plus one against
the isolated active dimension, and positivity of the isolated active excess. -/
theorem wolff_protectedGluing_eq_active {k : ℕ} (σ : Equiv.Perm (Fin (k+3)))
    (vertical : Fin (k+3)) {R c : ℝ} (hc : 0 < c)
    {G : Set (Space k)} {A : Set (Space (k+1))}
    (lower upper : Fin ((k+3)+1) → ℝ) {g : Space k} {q p : Space (k+1)}
    (hG : IsOpen G) (hA : IsOpen A)
    (hGC : IsPreconnected G) (hAC : IsPreconnected A)
    (hVert : vertical ≠ σ (Fin.last (k+2)))
    (hGCore : gluingHalfSpace vertical ⊆ G)
    (hOldRad : ∀ x ∈ G, x ∉ gluingHalfSpace vertical →
      0 < x.ofLp (σ (Fin.last (k+2))) + R)
    (hACore : gluingHalfSpace vertical.castSucc ⊆ A)
    (hGCompact : IsCompact (closure (G \ gluingHalfSpace vertical)))
    (hg : g ∈ G) (hq : q ∈ A)
    (hInherited : upperHausdorffDimension (harmonicMeasure G g) + 1 ≤
      upperHausdorffDimension (harmonicMeasure A q))
    (hExcess : ((k+3 : ℕ) : ℝ≥0∞) < upperHausdorffDimension (harmonicMeasure A q)) :
    let H := gluingHalfSpace vertical.castSucc
    let D := inheritedPrecursor σ vertical R c G
    let U := protectedGluing σ vertical R c G A lower upper
    let P := gluingBox lower upper
    let K := closure (D \ H)
    let J := closure (A \ H)
    Disjoint K J → K ⊆ P → J ⊆ P → p ∈ U → wolff U p = wolff A q := by
  dsimp only
  intro hDisj hK hJ hp
  let U := protectedGluing σ vertical R c G A lower upper
  let base := permutedSectorBase σ
  have hGF (x : Space k) (_ : x ∈ G) :
      ∀ᵐ γ ∂euclideanWiener _ x, exitTime G γ ≠ ⊤ :=
    ae_finiteExit_of_compact_lower_support vertical hGCompact x
  have hAF (x : Space (k+1)) (_ : x ∈ A) :
      ∀ᵐ γ ∂euclideanWiener _ x, exitTime A γ ≠ ⊤ :=
    ae_finiteExit_of_compact_lower_support vertical.castSucc
      (Metric.isCompact_of_isClosed_isBounded isClosed_closure
        ((isBounded_gluingBox lower upper).subset hJ)) x
  have hUF (x : Space (k+1)) (_ : x ∈ U) :
      ∀ᵐ γ ∂euclideanWiener _ x, exitTime U γ ≠ ⊤ :=
    euclideanWiener_ae_finiteExit (by omega) x
      ((isBounded_gluingBox lower upper).subset inter_subset_right)
  have hDC := isPreconnected_inheritedPrecursor σ vertical hc hVert hGC hGCore hOldRad
  have hUC := isPreconnected_protectedGluing σ vertical lower upper hDC hAC hACore hK hJ
  obtain ⟨hU, hWA, _, hWinA, _, hS, hL, hF, hSU, hSWA, hLWL, _, hPos, _⟩ :=
    protectedGluing_boundary_pieces σ vertical hc lower upper hG hA hVert
      hGCore hACore hDisj hK hJ
  obtain ⟨hCover, hProjected, hFlat⟩ :=
    protectedGluing_harmonic_boundary_cover σ vertical hc lower upper hG hA hVert
      hGCore hACore hGC hGF hg hDisj hK hJ hp
  have hActive := gluing_active_patch_dimension_eq vertical hA hq hACore hExcess
  obtain ⟨B, hRad⟩ := exists_gluingBox_radius_bound σ R lower upper
  have hProjection : (base.symm ∘ meridional R ∘ sectorCoordinates base) =
      (permutedSectorProjection σ R : Space (k+1) → Space k) :=
    funext fun x => (permutedSectorProjection_apply σ R x).symm
  refine wolff_eq_isolated_active_score base hU hA hWA hG hUC hAC hUF hAF
    hWinA hS hSWA (fun _ hv => by
      have hb := (hSU hv).2
      rwa [hU.interior_eq] at hb)
    (fun _ hv => by
      have hb := hv.1.2
      rwa [hA.interior_eq] at hb)
    hp hq hL hF hCover hPos
    (B := B) (fun v hv => ?_) (hProjection.symm ▸ hProjected) hInherited
    (hFlat.trans hExcess.le) hActive
  rw [← meridionalRadius_sectorProject base R v]
  change permutedSectorRadius σ R ((base.symm ∘ meridional R ∘ sectorCoordinates base) v) ≤ _
  rw [hProjection]
  exact hRad v (hLWL hv).1.1


/-- A single bounded placement step in fixed coordinates. The new domain has
the old clipped zero section and the original active template's score. The
conclusion retains both closed lower supports inside the chosen enlarged box. -/
theorem exists_bounded_placed_active_gluing_with_support {k : ℕ} (σ : Equiv.Perm (Fin (k+3)))
    (vertical : Fin (k+3)) {R c T : ℝ} (hc : 0 < c)
    {G : Set (Space k)} {A : Set (Space (k+1))}
    (lower upper : Fin (k+3) → ℝ) {g : Space k} {q : Space (k+1)}
    (hG : IsOpen G) (hA : IsOpen A)
    (hGC : IsPreconnected G) (hAC : IsPreconnected A)
    (hVert : vertical ≠ σ (Fin.last (k+2)))
    (hGCore : gluingHalfSpace vertical ⊆ G)
    (hACore : gluingHalfSpace vertical.castSucc ⊆ A)
    (hGCompact : IsCompact (closure (G \ gluingHalfSpace vertical)))
    (hACompact : IsCompact (closure (A \ gluingHalfSpace vertical.castSucc)))
    (hRad : ∀ x ∈ G, x ∉ gluingHalfSpace vertical →
      0 < x.ofLp (σ (Fin.last (k+2))) + R)
    (hK : closure (inheritedPrecursor σ vertical R c G \ gluingHalfSpace vertical.castSucc) ⊆
      extendedGluingBox lower upper T)
    (hLower : lower vertical < 0) (hUpper : 0 < upper vertical)
    (hg : g ∈ G) (hgBox : g ∈ gluingBox lower upper) (hq : q ∈ A)
    (hInherited : upperHausdorffDimension (harmonicMeasure G g) + 1 ≤
      upperHausdorffDimension (harmonicMeasure A q))
    (hExcess : ((k+3 : ℕ) : ℝ≥0∞) < upperHausdorffDimension (harmonicMeasure A q)) :
    ∃ (r : ℝ) (hr : 0 < r) (a : Space (k+1)) (T' : ℝ),
      let e := exitSimilarity a hr (LinearIsometryEquiv.refl ℝ (Space (k+1)))
      let lo := Fin.snoc (α := fun _ => ℝ) lower (-T')
      let hi := Fin.snoc (α := fun _ => ℝ) upper T'
      let U := protectedGluing σ vertical R c G (e '' A) lo hi
      T < T' ∧ 0 < T' ∧ IsOpen U ∧ IsPreconnected U ∧ Bornology.IsBounded U ∧
      planeEmbed g ∈ U ∧ planeEmbed ⁻¹' U = G ∩ gluingBox lower upper ∧
      wolff U (planeEmbed g) = wolff A q ∧
      closure (inheritedPrecursor σ vertical R c G \ gluingHalfSpace vertical.castSucc) ⊆
        extendedGluingBox lower upper T' ∧
      closure ((e '' A) \ gluingHalfSpace vertical.castSucc) ⊆
        extendedGluingBox lower upper T' := by
  have hIntervals (i : Fin (k+3)) : lower i < upper i :=
    (hgBox i).1.trans (hgBox i).2
  obtain ⟨x, hx, hxHeight⟩ :=
    exists_gluingBox_base_point vertical lower upper hIntervals hLower hUpper
  obtain ⟨r, hr, a, gap, T', _, _, hGap, hT', hKP, hJP, _, hDisj, _,
    hA', hA'C, hq', hCore', hZero, _, hDim⟩ :=
    exists_placed_active_root vertical lower upper hx hxHeight hK hA hAC hq hACore hACompact
  let e := exitSimilarity a hr (LinearIsometryEquiv.refl ℝ (Space (k+1)))
  let lo := Fin.snoc (α := fun _ => ℝ) lower (-T')
  let hi := Fin.snoc (α := fun _ => ℝ) upper T'
  let U := protectedGluing σ vertical R c G (e '' A) lo hi
  have hT'0 : 0 < T' := ((le_max_right T 0).trans_lt hGap).trans hT'
  have hSection : planeEmbed ⁻¹' U = G ∩ gluingBox lower upper := by
    have h := protectedGluing_zero_section σ vertical hc lo hi hGCore hRad hZero
      (by simpa only [lo, Fin.snoc_last] using neg_lt_zero.mpr hT'0)
      (by simpa only [hi, Fin.snoc_last] using hT'0)
    simpa only [U, lo, hi, Fin.snoc_castSucc] using h
  have hp : planeEmbed g ∈ U := by
    change g ∈ planeEmbed ⁻¹' U
    rw [hSection]
    exact ⟨hg, hgBox⟩
  obtain ⟨hU, _⟩ := protectedGluing_boundary_pieces σ vertical hc lo hi hG hA' hVert
    hGCore hCore' hDisj hKP hJP
  have hDC := isPreconnected_inheritedPrecursor σ vertical hc hVert hGC hGCore hRad
  have hUC := isPreconnected_protectedGluing σ vertical lo hi hDC hA'C hCore' hKP hJP
  have hWolff := wolff_protectedGluing_eq_active σ vertical hc lo hi hG hA' hGC hA'C hVert
    hGCore hRad hCore' hGCompact hg hq' (by rwa [hDim]) (by rwa [hDim]) hDisj hKP hJP hp
  refine ⟨r, hr, a, T', ((le_max_left _ _).trans_lt hGap).trans hT', hT'0, hU, hUC,
    (isBounded_gluingBox lo hi).subset inter_subset_right, hp, hSection,
    hWolff.trans (wolff_eq_of_exit_dimensions hDim), hKP, hJP⟩

/-- A single bounded placement step in fixed coordinates. The new domain has
the old clipped zero section and the original active template's score. The
inherited radius and support hypotheses come from the old compact sweep. -/
theorem exists_bounded_placed_active_gluing {k : ℕ} (σ : Equiv.Perm (Fin (k+3)))
    (vertical : Fin (k+3)) {R c T : ℝ} (hc : 0 < c)
    {G : Set (Space k)} {A : Set (Space (k+1))}
    (lower upper : Fin (k+3) → ℝ) {g : Space k} {q : Space (k+1)}
    (hG : IsOpen G) (hA : IsOpen A)
    (hGC : IsPreconnected G) (hAC : IsPreconnected A)
    (hVert : vertical ≠ σ (Fin.last (k+2)))
    (hGCore : gluingHalfSpace vertical ⊆ G)
    (hACore : gluingHalfSpace vertical.castSucc ⊆ A)
    (hGCompact : IsCompact (closure (G \ gluingHalfSpace vertical)))
    (hACompact : IsCompact (closure (A \ gluingHalfSpace vertical.castSucc)))
    (hRad : ∀ x ∈ G, x ∉ gluingHalfSpace vertical →
      0 < x.ofLp (σ (Fin.last (k+2))) + R)
    (hK : closure (inheritedPrecursor σ vertical R c G \ gluingHalfSpace vertical.castSucc) ⊆
      extendedGluingBox lower upper T)
    (hLower : lower vertical < 0) (hUpper : 0 < upper vertical)
    (hg : g ∈ G) (hgBox : g ∈ gluingBox lower upper) (hq : q ∈ A)
    (hInherited : upperHausdorffDimension (harmonicMeasure G g) + 1 ≤
      upperHausdorffDimension (harmonicMeasure A q))
    (hExcess : ((k+3 : ℕ) : ℝ≥0∞) < upperHausdorffDimension (harmonicMeasure A q)) :
    ∃ (r : ℝ) (hr : 0 < r) (a : Space (k+1)) (T' : ℝ),
      let e := exitSimilarity a hr (LinearIsometryEquiv.refl ℝ (Space (k+1)))
      let lo := Fin.snoc (α := fun _ => ℝ) lower (-T')
      let hi := Fin.snoc (α := fun _ => ℝ) upper T'
      let U := protectedGluing σ vertical R c G (e '' A) lo hi
      T < T' ∧ 0 < T' ∧ IsOpen U ∧ IsPreconnected U ∧ Bornology.IsBounded U ∧
      planeEmbed g ∈ U ∧ planeEmbed ⁻¹' U = G ∩ gluingBox lower upper ∧
      wolff U (planeEmbed g) = wolff A q := by
  obtain ⟨r, hr, a, T', hT, hTPos, hOpen, hConn, hBound, hp, hSection, hWolff, _, _⟩ :=
    exists_bounded_placed_active_gluing_with_support σ vertical hc lower upper
      hG hA hGC hAC hVert hGCore hACore hGCompact hACompact hRad hK hLower hUpper
      hg hgBox hq hInherited hExcess
  exact ⟨r, hr, a, T', hT, hTPos, hOpen, hConn, hBound, hp, hSection, hWolff⟩

end

end ABG5
