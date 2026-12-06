module

public import ABG5.OctadicResetDisplacement
public import ABG5.ResetMotionGeometry
public import Harmonic.ExitSimilarity
public import Harmonic.MeasureClassDimension
public import Harmonic.PlanarLayers

/-! Fixed-amplitude predecessors cut at their physical octadic width. -/

@[expose] public section

namespace ABG5

open Harmonic MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace ResetMotion

variable {d : ℕ} {X I : Type*} [TopologicalSpace X] (G : ResetMotion d X I)

/-- The actual old open fluid after retaining the reset words whose
physical support width is at least the unit octadic cutoff. -/
def widthCutoff (t : X) (m : ℕ) : Set (Ambient d) :=
  G.base ∪ ⋃ w ∈ {w | resetOctadicSide m ≤ G.siteWidth t w}, G.piece t w

theorem finite_widthCutoff_words (t : X) (m : ℕ) :
    {w | resetOctadicSide m ≤ G.siteWidth t w}.Finite :=
  (G.finite_large_words _ (resetOctadicSide_pos m)).subset (fun _ hw ↦ ⟨t,hw⟩)

theorem isOpen_widthCutoff (t : X) (m : ℕ) : IsOpen (G.widthCutoff t m) :=
  G.open_base.union (isOpen_iUnion (fun w ↦ isOpen_iUnion (fun _ ↦ G.open_piece t w)))

theorem widthCutoff_subset_fluid (t : X) (m : ℕ) : G.widthCutoff t m ⊆ G.fluid t := by
  intro x hx
  apply (mem_repeatedResetFluid_iff ..).2
  rcases hx with hx | hx
  · exact Or.inl hx
  · obtain ⟨w, hw⟩ := mem_iUnion.mp hx
    obtain ⟨_, hx⟩ := mem_iUnion.mp hw
    exact Or.inr ⟨w.length,w,by simpa [generationPiece] using hx⟩

/-- The support-width cutoff has the stated geometric shadow at fixed
amplitude, even when the contraction constant is larger than one eighth. -/
theorem closure_fluid_subset_widthCutoff_thickening
    (hMount : G.Mounted) (t : X) (m : ℕ) :
    closure (G.fluid t) ⊆
      cthickening (2*G.truncationConstant*resetOctadicSide m) (closure (G.widthCutoff t m)) := by
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one G.contraction_nonneg
    G.contraction_lt_one).eventually_lt_const (resetOctadicSide_pos m)).exists
  have hSub : G.truncatedFluid t k (resetOctadicSide m) ⊆ closure (G.widthCutoff t m) := by
    rintro z (hz | hz)
    · exact closure_mono subset_union_left hz
    · obtain ⟨w, hw⟩ := mem_iUnion.mp hz
      obtain ⟨hKeep, hz⟩ := mem_iUnion.mp hw
      exact closure_mono (fun x hx ↦ Or.inr (mem_iUnion.mpr ⟨w,
        mem_iUnion.mpr ⟨hKeep.2, hx⟩⟩)) hz
  refine (G.closure_fluid_subset_truncation hMount t k (resetOctadicSide m)
    (resetOctadicSide_pos m).le).trans ((cthickening_subset_of_subset _ hSub).trans ?_)
  apply cthickening_mono
  calc
    _ ≤ G.truncationConstant * (resetOctadicSide m + resetOctadicSide m) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hk.le _) G.truncationConstant_pos.le
    _ = _ := by ring

theorem placed_fluid_shadow_widthCutoff
    (hMount : G.Mounted) (t : X) (m : ℕ) (o : Ambient d) {l : ℝ} (hl : 0 < l)
    (O : Ambient d ≃ₗᵢ[ℝ] Ambient d)
    {y : Ambient d} (hy : y ∈ exitSimilarity o hl O '' G.fluid t) :
    ∃ z ∈ closure (exitSimilarity o hl O '' G.widthCutoff t m),
      dist z y ≤ (2*G.truncationConstant*l)*resetOctadicSide m := by
  obtain ⟨v,hv,rfl⟩ := hy
  have h := G.closure_fluid_subset_widthCutoff_thickening hMount t m (subset_closure hv)
  have hRadius : 0 ≤ 2*G.truncationConstant*resetOctadicSide m :=
    (mul_nonneg (mul_nonneg (by norm_num) G.truncationConstant_pos.le)
      (resetOctadicSide_pos m).le)
  rw [cthickening_eq_biUnion_closedBall _ hRadius, closure_closure] at h
  obtain ⟨u, hu⟩ := mem_iUnion.mp h
  obtain ⟨hu, hdu⟩ := mem_iUnion.mp hu
  refine ⟨exitSimilarity o hl O u, ?_, ?_⟩
  · rw [← (exitSimilarity o hl O).image_closure]
    exact ⟨u,hu,rfl⟩
  · simp only [exitSimilarity_apply, dist_add_left, dist_smul₀, O.dist_map,
      Real.norm_of_nonneg hl.le]
    have hvu := (mem_closedBall.mp hdu : dist v u ≤ _)
    rw [dist_comm] at hvu
    exact (mul_le_mul_of_nonneg_left hvu hl.le).trans_eq (by ring)

end ResetMotion

/-- The actual old cutoff exit continues to the untruncated domain with a
vanishing displacement error. The shadow preserves a fixed part of the
uniform cutoff exterior corkscrews at every tested shell. -/
theorem exists_planar_octadic_cutoff_displacement {n : ℕ} {a A L : ℝ}
    (ha : 0 < a) (hA : 0 ≤ A) (hL : 0 < L) :
    ∃ e : ℕ → ENNReal, Tendsto e atTop (𝓝 0) ∧
      ∀ {U : Set (Ambient (n+1))} (_hU : IsOpen U) (_hfin : FiniteExits U)
        (D : ℕ → Set (Ambient (n+1))) (hD : ∀ m, IsOpen (D m))
        (_hUpper : ∀ m, upperHalfSpace n ⊆ D m) {H : ℝ}
        (_hLower : ∀ m z, z ∈ D m → -H ≤ planarHeight z)
        (_hCork : ∀ m, TwoSidedPhaseBalls (D m) a)
        (_hshadow : ∀ m y, y ∈ U → ∃ z ∈ closure (D m), dist z y ≤ A * resetOctadicSide m),
        ∀ᶠ m in atTop, ∀ᵐ x ∂planarEntranceMeasure (hD m),
          harmonicMeasure U x {y | octadicCoarseSide L m < dist y x} ≤ e m := by
  obtain ⟨G, hG, θ, _, hθ, hShell⟩ := exists_planar_cutoff_displacement (n := n)
    (show 0 < a/2 by positivity)
  let C := (1+2*A/a)*L
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨count, hcount, hmesh⟩ := exists_octadic_shell_counts (A := C) hL hG
  refine ⟨fun m ↦ θ^count m, (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hθ).comp hcount, ?_⟩
  intro U hU hfin D hD hUpper H hLower hCork hshadow
  filter_upwards [hmesh] with m hm
  let r := C*(L⁻¹*resetOctadicSide m)
  have hr : 0 < r := mul_pos hC (mul_pos (inv_pos.mpr hL) (resetOctadicSide_pos m))
  have hEq : r = (1+2*A/a)*resetOctadicSide m := by
    dsimp [r, C]
    field_simp
  have hShadow : A*resetOctadicSide m ≤ a*r/2 := by
    rw [hEq]
    have hc : a*(1+2*A/a) = a+2*A := by field_simp
    nlinarith only [mul_nonneg ha.le (resetOctadicSide_pos m).le,
      congrArg (fun x : ℝ ↦ x*resetOctadicSide m) hc]
  have h := hShell (hD m) hU (hUpper m) (hLower m) hfin (B := univ)
    (count m) hr hm ?_
  · exact h.mono (fun _ hx ↦ hx (mem_univ _))
  intro x hx _ _
  apply hole_scales_of_shadow ha.le hr.le hG.le _ _ hShadow (hshadow m)
  intro j hj
  have hR : 0 < r*G^j := mul_pos hr (pow_pos (zero_lt_one.trans hG) j)
  obtain ⟨p,z,hp,hz⟩ := hCork m x hx _ hR
  have hzcenter : z ∈ ball z (a*(r*G^j)) := mem_ball_self (mul_pos ha hR)
  refine ⟨z, (mem_ball.mp (hz hzcenter).2).le, ?_⟩
  exact hz.trans (inter_subset_left.trans (compl_subset_compl.mpr subset_closure))

/-- Any fixed multiple of the intended list length has vanishing good-cell
mass when the good exponent lies strictly above the chosen list exponent. -/
theorem octadic_list_weight_tendsto_zero {L D a c : ℝ} (hL : 0 < L)
    (ha : D < a) (hc : 0 < c) (M : ℕ) :
    Tendsto (fun m ↦ (↑(M*octadicListLength L D m) : ENNReal) *
      (ENNReal.ofReal (c*octadicCoarseSide L m))^a) atTop (𝓝 0) := by
  have hh := (tendsto_octadicCoarseSide_zero hL).rpow_const (Or.inr (sub_nonneg.mpr ha.le))
  rw [Real.zero_rpow (sub_ne_zero.mpr ha.ne')] at hh
  have hu := ENNReal.tendsto_ofReal (hh.const_mul ((M:ℝ)*c^a))
  simp only [mul_zero, ENNReal.ofReal_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ ↦ bot_le) ?_
  intro m
  let s := octadicCoarseSide L m
  have hs : 0 < s := octadicCoarseSide_pos hL m
  have hu : (octadicListLength L D m : ℝ) ≤ s^(-D) :=
    Nat.floor_le (Real.rpow_nonneg hs.le _)
  change (↑(M*octadicListLength L D m) : ENNReal) * (ENNReal.ofReal (c*s))^a ≤
    ENNReal.ofReal ((M:ℝ)*c^a*s^(a-D))
  rw [← ENNReal.ofReal_natCast (M*octadicListLength L D m),
    ENNReal.ofReal_rpow_of_pos (mul_pos hc hs), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [Nat.cast_mul, Real.mul_rpow hc.le hs.le]
  calc
    _ ≤ ((M:ℝ)*s^(-D))*(c^a*s^a) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)) (by positivity)
    _ = (M:ℝ)*c^a*(s^a*s^(-D)) := by ring
    _ = _ := by rw [← Real.rpow_add hs, sub_eq_add_neg]


/-- Local finiteness and a fixed depth bound give a uniform mass bound on
the bounded predecessors' observation region. -/
private theorem uniform_predecessor_ball_mass {n : ℕ} {H R : ℝ}
    (hH : 0 ≤ H) (hR : 0 < R) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ ∀ {D : Set (Ambient (n+1))} (hD : IsOpen D)
      (_hOut : upperHalfSpace n ⊆ D) (_hLow : ∀ y ∈ D, -H ≤ planarHeight y),
      planarEntranceMeasure hD (ball 0 R) ≤ c := by
  obtain ⟨C, _, hUpper⟩ := planarFlux_upper_of_profile n
  let V := 4*R+H
  refine ⟨ENNReal.ofReal (C*(R^(n+1)/R^2)*V), ENNReal.ofReal_ne_top, ?_⟩
  intro D hD hOut hLow
  let _ := (planarEntranceMeasure_distributionalFlux hD hOut hLow).1
  have hProfile (y : Ambient (n+1)) (hy : y ∈ ball 0 (2*R)) :
      |planarFluxPotential D y| ≤ V := by
    have hy' : ‖y‖ ≤ 2*R := by simpa only [mem_ball, dist_zero_right] using (mem_ball.mp hy).le
    have hheight : |planarHeight y| ≤ ‖y‖ := by
      simpa only [planarHeight, Real.norm_eq_abs] using PiLp.norm_apply_le y (Fin.last n)
    have hmean : |meanExitHeight D y| ≤ max H ‖y‖ := by
      simpa only [Real.norm_eq_abs] using norm_meanExitHeight_le hD hOut hLow y
    have hmax : max H ‖y‖ ≤ 2*R+H := max_le (by linarith) (by linarith)
    exact (abs_sub _ _).trans (by dsimp [V]; linarith)
  have hb := hUpper hD hOut hLow 0 hR hProfile
  exact (ofReal_measureReal measure_ball_lt_top.ne).symm.trans_le (ENNReal.ofReal_le_ofReal hb)

/-- The exact local exponent of a measure is unchanged by placement at a
positive physical scale. -/
theorem ae_localDimension_map_exitSimilarity {d : ℕ}
    (μ : Measure (Ambient d)) (o : Ambient d) {l : ℝ} (hl : 0 < l)
    (O : Ambient d ≃ₗᵢ[ℝ] Ambient d) {q : ℝ}
    (h : ∀ᵐ x ∂μ, Tendsto (localDimensionQuotient μ x) (𝓝[>] 0) (𝓝 q)) :
    ∀ᵐ x ∂μ.map (exitSimilarity o hl O),
      Tendsto (localDimensionQuotient (μ.map (exitSimilarity o hl O)) x)
        (𝓝[>] 0) (𝓝 q) := by
  let f := exitSimilarity o hl O
  have hf (x y : Ambient d) : dist (f x) (f y) = l*dist x y := by
    simp only [f, exitSimilarity_apply, dist_add_left, dist_smul₀, O.dist_map,
      Real.norm_of_nonneg hl.le]
  have hball (x : Ambient d) (r : ℝ) :
      f ⁻¹' ball (f x) r = ball x (l⁻¹*r) := by
    ext y
    simp only [mem_preimage, mem_ball, hf]
    rw [mul_comm l, ← lt_div_iff₀ hl, div_eq_mul_inv, mul_comm r]
  have hc : 0 < l⁻¹ := inv_pos.mpr hl
  have hr : Tendsto (fun r : ℝ ↦ l⁻¹*r) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa only [mul_zero, id_eq] using
        (tendsto_id.const_mul l⁻¹ : Tendsto (fun r : ℝ ↦ l⁻¹*r) (𝓝 0) (𝓝 (l⁻¹*0))).mono_left
          nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hpos
      exact mul_pos hc hpos
  have hg : Tendsto (fun r : ℝ ↦ Real.log (l⁻¹*r)/Real.log r) (𝓝[>] 0) (𝓝 1) := by
    have ht := (Real.tendsto_log_nhdsGT_zero.const_div_atBot (Real.log l⁻¹)).add
      (tendsto_const_nhds (x := (1 : ℝ)))
    simp only [zero_add] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one' ℝ))] with r hr hr'
    change 0 < r at hr
    change r < 1 at hr'
    rw [Real.log_mul hc.ne' hr.ne', add_div, div_self (Real.log_neg hr hr').ne]
  rw [f.measurableEmbedding.ae_map_iff]
  filter_upwards [h] with x hx
  have ht := (hx.comp hr).mul hg
  simp only [mul_one, Function.comp_apply] at ht
  refine ht.congr' ?_
  filter_upwards [hr.eventually
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one' ℝ))),
    self_mem_nhdsWithin] with r hr' hpos
  change l⁻¹*r < 1 at hr'
  change 0 < r at hpos
  rw [localDimensionQuotient, localDimensionQuotient,
    Measure.map_apply f.measurable measurableSet_ball, hball]
  have hn := ne_of_lt (Real.log_neg (mul_pos hc hpos) hr')
  rw [← mul_div_assoc, div_mul_cancel₀ _ hn]

/-- The exact exponent transfers from the predecessor root to each
physically placed copy of that same root. -/
theorem harmonicAperture_exact_dimension_similarity {d : ℕ}
    {U A : Set (Ambient d)} (hU : IsOpen U) (hA : MeasurableSet A)
    (p o : Ambient d) {l : ℝ} (hl : 0 < l) (O : Ambient d ≃ₗᵢ[ℝ] Ambient d) {q : ℝ}
    (h : ∀ᵐ x ∂harmonicApertureMeasure U p A,
      Tendsto (localDimensionQuotient (harmonicApertureMeasure U p A) x)
        (𝓝[>] 0) (𝓝 q)) :
    let f := exitSimilarity o hl O
    ∀ᵐ x ∂harmonicApertureMeasure (f '' U) (f p) (f '' A),
      Tendsto (localDimensionQuotient
        (harmonicApertureMeasure (f '' U) (f p) (f '' A)) x) (𝓝[>] 0) (𝓝 q) := by
  let f := exitSimilarity o hl O
  have hm : (harmonicApertureMeasure U p A).map f =
      harmonicApertureMeasure (f '' U) (f p) (f '' A) := by
    unfold harmonicApertureMeasure
    rw [Measure.map_smul, harmonicMeasure_similarity_map_restrict o hl O hU hA,
      harmonicMeasure_similarity_apply_image o hl O hU hA]
    exact f.measurable.aemeasurable
  change ∀ᵐ x ∂harmonicApertureMeasure (f '' U) (f p) (f '' A),
    Tendsto (localDimensionQuotient (harmonicApertureMeasure (f '' U) (f p) (f '' A)) x)
      (𝓝[>] 0) (𝓝 q)
  rw [← hm]
  exact ae_localDimension_map_exitSimilarity (harmonicApertureMeasure U p A) o hl O h

/-- On a bounded region where the predecessor frontier lies in the active
root, the entrance flux inherits the actual finite-pole root exponent. -/
theorem predecessor_entrance_exact_dimension {n : ℕ} {U : Set (Ambient (n+1))}
    (hU : IsOpen U) (hOut : upperHalfSpace n ⊆ U) {H : ℝ}
    (hLow : ∀ x ∈ U, -H ≤ planarHeight x)
    {p : Ambient (n+1)} (hp : p ∈ upperHalfSpace n)
    {P R : Set (Ambient (n+1))} (hR : MeasurableSet R)
    (hRb : Bornology.IsBounded R) (hCarrier : R ∩ frontier U ⊆ P)
    (hP : harmonicMeasure U p P ≠ 0) {d : ℝ}
    (hd : ∀ᵐ x ∂harmonicApertureMeasure U p P,
      Tendsto (localDimensionQuotient (harmonicApertureMeasure U p P) x)
        (𝓝[>] 0) (𝓝 d)) :
    ∀ᵐ x ∂(planarEntranceMeasure hU).restrict R,
      Tendsto (localDimensionQuotient ((planarEntranceMeasure hU).restrict R) x)
        (𝓝[>] 0) (𝓝 d) := by
  let μ := planarEntranceMeasure hU
  let ν := harmonicMeasure U p
  let _ := (planarEntranceMeasure_distributionalFlux hU hOut hLow).1
  let _ : IsFiniteMeasure (μ.restrict R) := by
    refine ⟨?_⟩
    simpa only [Measure.restrict_apply_univ] using hRb.measure_lt_top (μ := μ)
  let _ : IsFiniteMeasure ν := harmonicMeasure_finite U p
  let _ : IsFiniteMeasure (harmonicApertureMeasure U p P) := by
    unfold harmonicApertureMeasure
    exact (ν.restrict P).smul_finite (ENNReal.inv_ne_top.mpr hP)
  have hAC : μ ≪ ν :=
    (harmonicMeasure_planarEntranceMeasure_absolutelyContinuous hU hOut hLow hp).2
  have hf : ∀ᵐ x ∂μ.restrict R, x ∈ P := by
    filter_upwards [ae_restrict_mem hR, (Measure.absolutelyContinuous_restrict (μ := μ)).ae_le
      (planarEntranceMeasure_ae_frontier hU hOut hLow)] with x hx hf
    exact hCarrier ⟨hx,hf⟩
  apply ae_tendsto_localDimensionQuotient_of_absolutelyContinuous _ hd
  have hRestr : μ.restrict R ≪ ν.restrict P := by
    refine Measure.AbsolutelyContinuous.mk fun T hT hn ↦ ?_
    rw [Measure.restrict_apply hT] at hn
    have hZero : μ (T ∩ P) = 0 := hAC hn
    have hLe : μ.restrict R T ≤ μ.restrict R (T ∩ P) :=
      measure_mono_ae (hf.mono fun _ hx hy ↦ ⟨hy,hx⟩)
    exact le_antisymm (hLe.trans ((Measure.restrict_le_self (s := R)) (T ∩ P) |>.trans hZero.le))
      bot_le
  exact hRestr.smul_right (ENNReal.inv_ne_zero.mpr (measure_ne_top ν P))

/-- For a mounted predecessor at a fixed amplitude, its actual width
cutoffs have vanishing isolated product list mass over any retained
bounded region. The exact root exponent is that of the full predecessor's
finite-pole aperture law. -/
theorem actual_predecessor_octadic_cutoff_product_small_lists
    {n : ℕ} {X I : Type*} [TopologicalSpace X]
    (G : ResetMotion (n+1) X I) (hMount : G.Mounted) (u : X)
    (o : Ambient (n+1)) {l : ℝ} (hl : 0 < l)
    (O : Ambient (n+1) ≃ₗᵢ[ℝ] Ambient (n+1))
    {a H L R₀ : ℝ} (ha : 0 < a) (hH : 0 ≤ H) (hL : 0 < L) (hR₀ : 0 < R₀)
    (hOut : ∀ m, upperHalfSpace n ⊆ exitSimilarity o hl O '' G.widthCutoff u m)
    (hLow : ∀ x ∈ exitSimilarity o hl O '' G.fluid u, -H ≤ planarHeight x)
    (hCork : ∀ m, TwoSidedPhaseBalls (exitSimilarity o hl O '' G.widthCutoff u m) a)
    {p : Ambient (n+1)} (hp : p ∈ upperHalfSpace n)
    {P R : Set (Ambient (n+1))} (hR : MeasurableSet R) (hRb : Bornology.IsBounded R)
    (hCarrier : R ∩ frontier (exitSimilarity o hl O '' G.fluid u) ⊆ P)
    (hP : harmonicMeasure (exitSimilarity o hl O '' G.fluid u) p P ≠ 0)
    {d : ℝ≥0}
    (hd : ∀ᵐ x ∂harmonicApertureMeasure (exitSimilarity o hl O '' G.fluid u) p P,
      Tendsto (localDimensionQuotient
        (harmonicApertureMeasure (exitSimilarity o hl O '' G.fluid u) p P) x)
        (𝓝[>] 0) (𝓝 (d : ℝ)))
    (B : ℕ → Set (Ambient (n+1))) (hB : ∀ m, MeasurableSet (B m))
    (hBb : ∀ m, B m ⊆ ball 0 R₀)
    (hclear : ∀ᶠ m in atTop, ∀ x ∈ B m, closedBall x (octadicCoarseSide L m) ⊆ R)
    (b₀ b₁ : ℝ) {D : ℝ} (hD : D < (d : ℝ)+1) (N : ℕ)
    {ε : ENNReal} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ S : Finset (Grid ((n+1)+1)),
      S.card ≤ N * octadicListLength L D m →
      capPlanarEntranceMeasure
        (((exitSimilarity o hl O).isOpenMap _ (G.isOpen_widthCutoff u m)).preimage
          (continuous_dropLast (n+1)))
        (cellEvent (octadicCoarseSide L m) S ∩
          splitPoint ⁻¹' (B m ×ˢ Ioo b₀ b₁)) < ε := by
  let f := exitSimilarity o hl O
  let U := f '' G.fluid u
  let V (m : ℕ) := f '' G.widthCutoff u m
  have hU : IsOpen U := f.isOpenMap _ (G.open_fluid u)
  have hV (m : ℕ) : IsOpen (V m) := f.isOpenMap _ (G.isOpen_widthCutoff u m)
  have hSub (m : ℕ) : V m ⊆ U := image_mono (G.widthCutoff_subset_fluid u m)
  have hUpper : upperHalfSpace n ⊆ U := (hOut 0).trans (hSub 0)
  have hVLow (m : ℕ) (x : Ambient (n+1)) (hx : x ∈ V m) : -H ≤ planarHeight x :=
    hLow x (hSub m hx)
  have hfin : FiniteExits U := finiteExits_of_lower_coordinate (Fin.last n) hLow
  let _ := (planarEntranceMeasure_distributionalFlux hU hUpper hLow).1
  let _ (m : ℕ) := (planarEntranceMeasure_distributionalFlux (hV m) (hOut m) (hVLow m)).1
  let _ : IsFiniteMeasure ((planarEntranceMeasure hU).restrict R) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      hRb.measure_lt_top (μ := planarEntranceMeasure hU)⟩
  have hd' := predecessor_entrance_exact_dimension hU hUpper hLow hp hR hRb hCarrier hP hd
  obtain ⟨q₀, hq₀, hq₁⟩ := exists_between (max_lt hD (by positivity : 0 < (d:ℝ)+1))
  let q : ℝ≥0 := ⟨q₀, (le_max_right D 0).trans hq₀.le⟩
  have hq : D < (q : ℝ) := (le_max_left D 0).trans_lt hq₀
  obtain ⟨δ, hδ, hMove⟩ := exists_planar_octadic_cutoff_displacement
    (n := n) ha (A := 2*G.truncationConstant*l)
    (mul_nonneg (mul_nonneg (by norm_num) G.truncationConstant_pos.le) hl.le) hL
  have hDisp := hMove hU hfin V hV hOut hVLow hCork
    (fun m _ hy ↦ G.placed_fluid_shadow_widthCutoff hMount u m o hl O hy)
  have hMove' : ∀ᶠ m in atTop, ∀ᵐ x ∂planarEntranceMeasure (hV m), x ∈ B m →
      harmonicMeasure U x {y | octadicCoarseSide L m < dist y x} ≤ δ m :=
    hDisp.mono (fun _ hm ↦ hm.mono (fun _ hx _ ↦ hx))
  obtain ⟨C, hC, hMass⟩ := uniform_predecessor_ball_mass (n := n) hH hR₀
  have hvol : volume (Ioo b₀ b₁) ≠ ∞ := by simp [Real.volume_Ioo]
  have herr : Tendsto (fun m ↦ volume (Ioo b₀ b₁) *
      (δ m * planarEntranceMeasure (hV m) (B m))) atTop (𝓝 0) := by
    have hlim := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const hδ (Or.inr hC)) (Or.inr hvol)
    simp only [zero_mul, mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le) ?_
    intro m
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl
      ((measure_mono (hBb m)).trans (hMass (hV m) (hOut m) (hVLow m))))
  exact cap_planar_cutoff_grid_lists_eventually hU hfin V hV hSub B hB hR hd'
    b₀ b₁ (q := q) hq₁ _ (octadicCoarseSide_pos hL) (tendsto_octadicCoarseSide_zero hL) _
    (octadic_list_weight_tendsto_zero hL hq (by positivity) N) δ hMove' hclear herr hε


private theorem octadic_capSwap_dist {n : ℕ} (x y : Ambient ((n+1)+1)) :
    dist (capVerticalSwap n x) (capVerticalSwap n y) = dist x y := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  exact Fintype.sum_equiv (Equiv.swap (Fin.last (n+1)) (Fin.last n).castSucc) _ _
    (fun _ ↦ rfl)

private theorem octadic_capSwap_ball {n : ℕ} {z x : Ambient ((n+1)+1)} {r : ℝ} :
    capVerticalSwap n z ∈ ball x r ↔ z ∈ ball (capVerticalSwap n x) r := by
  rw [mem_ball, mem_ball, ← octadic_capSwap_dist z _, capVerticalSwap_involutive]

private theorem octadic_product_slice_dist {d : ℕ} (z : Ambient (d+1)) (y : Ambient d) :
    dist (horizontalLayer (z.ofLp (Fin.last d)) y) z = dist y (Harmonic.dropLast z) := by
  have hz : horizontalLayer (z.ofLp (Fin.last d)) (Harmonic.dropLast z) = z :=
    (splitLinear d).left_inv z
  nth_rw 1 [← hz]
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_castSucc]
  simp [horizontalLayer, Harmonic.dropLast]

universe u v

/-- The frozen-cap list enlargement is chosen before the pitch and its
microcell index type. The placed predecessor dimensions and pure flux
loss conditions are those of the actual cutoff arrays. -/
theorem uniform_frozen_cap_octadic_predecessor_small_lists_before_pitch_uniform_index
    {n : ℕ} {X I : Type*} [TopologicalSpace X]
    (G : ResetMotion (n+1) X I) (hMount : G.Mounted) (u : X)
    {p : Ambient (n+1)} {A : Set (Ambient (n+1))} (hA : MeasurableSet A)
    (hRoot : harmonicMeasure (G.fluid u) p A ≠ 0) {d : ℝ≥0}
    (hDim : ∀ᵐ x ∂harmonicApertureMeasure (G.fluid u) p A,
      Tendsto (localDimensionQuotient (harmonicApertureMeasure (G.fluid u) p A) x)
        (𝓝[>] 0) (𝓝 (d : ℝ)))
    {a C K M τ b : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hb : 0 < b) :
    ∃ Λ : ℝ, 1 < Λ ∧
      ∀ {ι : Type u} {L : ℝ}, 0 < L →
      ∀ {J : Type v} [Fintype J] {H R s t : ℝ}, 0 < H → 0 ≤ R → 0 < s → s ≤ t →
      ∀ (F : ℕ → FrozenCapArray n ι a C) (i : J → ι)
        (o : J → Ambient (n+1)) (l : J → ℝ) (hl : ∀ j, 0 < l j)
        (O : J → Ambient (n+1) ≃ₗᵢ[ℝ] Ambient (n+1)),
        let f (j : J) := exitSimilarity (o j) (hl j) (O j)
        let U (j : J) := f j '' G.fluid u
        let V (m : ℕ) (j : J) := f j '' G.widthCutoff u m
        (_hMatch : ∀ m j, (F m).middleProductBase (i j) = V m j) →
        (_hp : ∀ j, f j p ∈ upperHalfSpace n) →
        (_hOut : ∀ m j, upperHalfSpace n ⊆ V m j) →
        (_hLow : ∀ j z, z ∈ U j → -H ≤ planarHeight z) →
        (_hCork : ∀ m j, TwoSidedPhaseBalls (V m j) b) →
        (_hF : ∀ m, OutwardPhaseModels (n+1) K M τ (capVerticalSwap n ⁻¹' (F m).domain)) →
        (_hP : ∀ m j, OutwardPhaseModels (n+1) K M τ (planarProductDomain (V m j))) →
        (_hFloor : ∀ m z, z ∈ capVerticalSwap n ⁻¹' (F m).domain → -H ≤ planarHeight z) →
        ∀ (P : J → Set (Ambient (n+1))) (_hPmeas : ∀ j, MeasurableSet (P j))
          (_hPbounded : ∀ j, Bornology.IsBounded (P j))
          (_hCarrier : ∀ j, P j ∩ frontier (U j) ⊆ f j '' A)
          (x : ℕ → J → Ambient ((n+1)+1)) (r : ℕ → J → ℝ)
          (_hx : ∀ m j, x m j ∈ frontier (capVerticalSwap n ⁻¹' (F m).domain))
          (_hxR : ∀ m j, ‖x m j‖ ≤ R) (_hr : ∀ m j, s ≤ r m j ∧ r m j ≤ t)
          (_hWindow : ∀ m j z, capVerticalSwap n z ∈ ball (x m j) (Λ*r m j) →
            let y := z.ofLp (Fin.last (n+1))
            (F m).width ≤ y - (F m).lo ∧ (F m).width ≤ (F m).hi - y ∧
              Harmonic.dropLast (Harmonic.dropLast z) ∈ (F m).footprint y (i j))
          (_hProj : ∀ m j z, capVerticalSwap n z ∈ ball (x m j) (Λ*r m j) →
            Harmonic.dropLast z ∈ P j)
          (B E : ℕ → Set (Ambient ((n+1)+1)))
          (_hCover : ∀ m, B m \ E m ⊆ ⋃ j, frozenMiddleWindow (F m) (x m j) (r m j))
          {D : ℝ} (_hD : D < (d : ℝ)+1) (N : ℕ)
          {δ ε : ENNReal} (_hδ : δ < ε)
          (_hDiscard : ∀ᶠ m in atTop, capPlanarEntranceMeasure (F m).isOpen_domain (E m) ≤ δ),
        ∀ᶠ m in atTop, ∀ S : Finset (Grid ((n+1)+1)), S.card ≤ N*octadicListLength L D m →
          capPlanarEntranceMeasure (F m).isOpen_domain (B m ∩ cellEvent (octadicCoarseSide L m) S) < ε := by
  obtain ⟨Λ, hΛ, hSmall⟩ := uniform_physical_frozen_cap_small_lists_after_window_uniform_index
    (n := n) (a := a) (C := C) hK hM hτ hτK
  refine ⟨Λ, hΛ, ?_⟩
  intro ι L hL J _ H R s t hH hR hs hst F i o l hl O f U V hMatch hp hOut hLow hCork hF hP hFloor
    P hPmeas hPbounded hCarrier x r hx hxR hr hWindow hProj B E hCover D hD N δ ε hδ hDiscard
  have hProduct (m : ℕ) (j : J) : OutwardPhaseModels (n+1) K M τ
      (planarProductDomain ((F m).middleProductBase (i j))) := hMatch m j ▸ hP m j
  have hProdFloor (m : ℕ) (j : J) (z : Ambient ((n+1)+1))
      (hz : z ∈ planarProductDomain ((F m).middleProductBase (i j))) : -H ≤ planarHeight z := by
    have hv : Harmonic.dropLast (capVerticalSwap n z) ∈ V m j := by
      rw [← hMatch]
      exact hz
    have hh := hLow j _ (image_mono (G.widthCutoff_subset_fluid u m) hv)
    change -H ≤ z.ofLp ((Equiv.swap (Fin.last (n+1)) (Fin.last n).castSucc)
      (Fin.last n).castSucc) at hh
    rwa [Equiv.swap_apply_right] at hh
  refine hSmall hH hR hs hst F i hF hProduct hFloor hProdFloor x r hx hxR hr hWindow B E hCover
    (octadicCoarseSide L) (fun m ↦ N*octadicListLength L D m) ?_ hδ hDiscard
  intro j e he
  let c (m : ℕ) := capVerticalSwap n (x m j)
  let B₀ (m : ℕ) := ball (Harmonic.dropLast (c m)) (r m j/2)
  let T := R+t+1
  have ht := hs.trans_le hst
  have hT : 0 < T := by dsimp [T]; linarith
  have hNorm (m : ℕ) : ‖c m‖ ≤ R := by
    have h0 : capVerticalSwap n (0 : Ambient ((n+1)+1)) = 0 := rfl
    have hh := octadic_capSwap_dist (x m j) 0
    rw [h0, dist_zero_right, dist_zero_right] at hh
    exact hh.trans_le (hxR m j)
  have hBb (m : ℕ) : B₀ m ⊆ ball 0 T := by
    intro y hy
    have hDrop := dropLast_dist_le (c m) 0
    have h0 : Harmonic.dropLast (0 : Ambient ((n+1)+1)) = 0 := rfl
    change dist (Harmonic.dropLast (c m)) (Harmonic.dropLast (0 : Ambient ((n+1)+1))) ≤
      dist (c m) 0 at hDrop
    rw [h0, dist_zero_right, dist_zero_right] at hDrop
    have hTri := dist_triangle y (Harmonic.dropLast (c m)) 0
    rw [dist_zero_right, dist_zero_right] at hTri
    rw [mem_ball, dist_zero_right]
    dsimp [T]
    linarith [mem_ball.mp hy, hDrop, hNorm m, (hr m j).2]
  have hClear : ∀ᶠ m in atTop, ∀ x ∈ B₀ m, closedBall x (octadicCoarseSide L m) ⊆ P j := by
    filter_upwards [(tendsto_octadicCoarseSide_zero hL).eventually_lt_const (half_pos hs)]
      with m hm y hy z hz
    let w := horizontalLayer ((c m).ofLp (Fin.last (n+1))) z
    have hDist : dist w (c m) < Λ*r m j := by
      rw [octadic_product_slice_dist]
      have hTri := dist_triangle z y (Harmonic.dropLast (c m))
      nlinarith only [hTri, mem_ball.mp hy, mem_closedBall.mp hz, hm, (hr m j).1,
        mul_lt_mul_of_pos_right hΛ (hs.trans_le (hr m j).1)]
    have hw := hProj m j w (octadic_capSwap_ball.mpr hDist)
    simpa only [w, dropLast_horizontalLayer] using hw
  have hPlaced := harmonicAperture_exact_dimension_similarity (G.open_fluid u) hA p
    (o j) (hl j) (O j) hDim
  have hMass : harmonicMeasure (U j) (f j p) (f j '' A) ≠ 0 := by
    simpa only [U, f, harmonicMeasure_similarity_apply_image (o j) (hl j) (O j) (G.open_fluid u) hA]
      using hRoot
  have hLocal := actual_predecessor_octadic_cutoff_product_small_lists G hMount u
    (o j) (hl j) (O j) hb hH.le hL hT (fun m ↦ hOut m j)
    (hLow j) (fun m ↦ hCork m j) (hp j) (hPmeas j) (hPbounded j) (hCarrier j)
    hMass hPlaced B₀ (fun _ ↦ measurableSet_ball) hBb hClear (-T) T hD N he
  filter_upwards [hLocal] with m hm S hS
  have hMeasure {D V : Set (Ambient (n+1))} (h : D = V) (hD : IsOpen D) (hV : IsOpen V) :
      capPlanarEntranceMeasure (hD.preimage (continuous_dropLast (n+1))) =
        capPlanarEntranceMeasure (hV.preimage (continuous_dropLast (n+1))) := by
    subst V
    rfl
  rw [hMeasure (hMatch m j) ((F m).isOpen_middleProductBase (i j))
    ((f j).isOpenMap _ (G.isOpen_widthCutoff u m))]
  refine (measure_mono (inter_subset_inter_right _ ?_)).trans_lt (hm S hS)
  intro z hz
  have hBall : dist z (c m) < r m j/2 := mem_ball.mp (octadic_capSwap_ball.mp hz.2)
  have hDrop := dropLast_dist_le z (c m)
  have hzHeight : |z.ofLp (Fin.last (n+1))| ≤ ‖z‖ := PiLp.norm_apply_le z _
  have hTri := dist_triangle z (c m) 0
  rw [dist_zero_right, dist_zero_right] at hTri
  refine ⟨mem_ball.mpr (hDrop.trans_lt hBall), abs_lt.mp ?_⟩
  change |z.ofLp (Fin.last (n+1))| < T
  dsimp [T]
  linarith [hNorm m, (hr m j).2]

/-- The actual frozen cap with mounted width-cutoff predecessors has
vanishing retained grid lists below the predecessor root dimension plus
one. Each retained ball's enlargement fits in the same full-amplitude cell
and projects into a bounded region carried by its placed predecessor root. -/
theorem uniform_frozen_cap_octadic_predecessor_small_lists_before_pitch
    {n : ℕ} {X I ι : Type*} [TopologicalSpace X]
    (G : ResetMotion (n+1) X I) (hMount : G.Mounted) (u : X)
    {p : Ambient (n+1)} {A : Set (Ambient (n+1))} (hA : MeasurableSet A)
    (hRoot : harmonicMeasure (G.fluid u) p A ≠ 0) {d : ℝ≥0}
    (hDim : ∀ᵐ x ∂harmonicApertureMeasure (G.fluid u) p A,
      Tendsto (localDimensionQuotient (harmonicApertureMeasure (G.fluid u) p A) x)
        (𝓝[>] 0) (𝓝 (d : ℝ)))
    {a C K M τ b : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hb : 0 < b) :
    ∃ Λ : ℝ, 1 < Λ ∧
      ∀ {L : ℝ}, 0 < L →
      ∀ {J : Type*} [Fintype J] {H R s t : ℝ}, 0 < H → 0 ≤ R → 0 < s → s ≤ t →
      ∀ (F : ℕ → FrozenCapArray n ι a C) (i : J → ι)
        (o : J → Ambient (n+1)) (l : J → ℝ) (hl : ∀ j, 0 < l j)
        (O : J → Ambient (n+1) ≃ₗᵢ[ℝ] Ambient (n+1)),
        let f (j : J) := exitSimilarity (o j) (hl j) (O j)
        let U (j : J) := f j '' G.fluid u
        let V (m : ℕ) (j : J) := f j '' G.widthCutoff u m
        (_hMatch : ∀ m j, (F m).middleProductBase (i j) = V m j) →
        (_hp : ∀ j, f j p ∈ upperHalfSpace n) →
        (_hOut : ∀ m j, upperHalfSpace n ⊆ V m j) →
        (_hLow : ∀ j z, z ∈ U j → -H ≤ planarHeight z) →
        (_hCork : ∀ m j, TwoSidedPhaseBalls (V m j) b) →
        (_hF : ∀ m, OutwardPhaseModels (n+1) K M τ (capVerticalSwap n ⁻¹' (F m).domain)) →
        (_hP : ∀ m j, OutwardPhaseModels (n+1) K M τ (planarProductDomain (V m j))) →
        (_hFloor : ∀ m z, z ∈ capVerticalSwap n ⁻¹' (F m).domain → -H ≤ planarHeight z) →
        ∀ (P : J → Set (Ambient (n+1))) (_hPmeas : ∀ j, MeasurableSet (P j))
          (_hPbounded : ∀ j, Bornology.IsBounded (P j))
          (_hCarrier : ∀ j, P j ∩ frontier (U j) ⊆ f j '' A)
          (x : ℕ → J → Ambient ((n+1)+1)) (r : ℕ → J → ℝ)
          (_hx : ∀ m j, x m j ∈ frontier (capVerticalSwap n ⁻¹' (F m).domain))
          (_hxR : ∀ m j, ‖x m j‖ ≤ R) (_hr : ∀ m j, s ≤ r m j ∧ r m j ≤ t)
          (_hWindow : ∀ m j z, capVerticalSwap n z ∈ ball (x m j) (Λ*r m j) →
            let y := z.ofLp (Fin.last (n+1))
            (F m).width ≤ y - (F m).lo ∧ (F m).width ≤ (F m).hi - y ∧
              Harmonic.dropLast (Harmonic.dropLast z) ∈ (F m).footprint y (i j))
          (_hProj : ∀ m j z, capVerticalSwap n z ∈ ball (x m j) (Λ*r m j) →
            Harmonic.dropLast z ∈ P j)
          (B E : ℕ → Set (Ambient ((n+1)+1)))
          (_hCover : ∀ m, B m \ E m ⊆ ⋃ j, frozenMiddleWindow (F m) (x m j) (r m j))
          {D : ℝ} (_hD : D < (d : ℝ)+1) (N : ℕ)
          {δ ε : ENNReal} (_hδ : δ < ε)
          (_hDiscard : ∀ᶠ m in atTop, capPlanarEntranceMeasure (F m).isOpen_domain (E m) ≤ δ),
        ∀ᶠ m in atTop, ∀ S : Finset (Grid ((n+1)+1)), S.card ≤ N*octadicListLength L D m →
          capPlanarEntranceMeasure (F m).isOpen_domain (B m ∩ cellEvent (octadicCoarseSide L m) S) < ε := by
  obtain ⟨Λ,hΛ,h⟩ := uniform_frozen_cap_octadic_predecessor_small_lists_before_pitch_uniform_index
    (a := a) (C := C) G hMount u hA hRoot hDim hK hM hτ hτK hb
  exact ⟨Λ,hΛ,h (ι := ι)⟩


theorem uniform_frozen_cap_octadic_predecessor_small_lists
    {n : ℕ} {X I ι : Type*} [TopologicalSpace X]
    (G : ResetMotion (n+1) X I) (hMount : G.Mounted) (u : X)
    {p : Ambient (n+1)} {A : Set (Ambient (n+1))} (hA : MeasurableSet A)
    (hRoot : harmonicMeasure (G.fluid u) p A ≠ 0) {d : ℝ≥0}
    (hDim : ∀ᵐ x ∂harmonicApertureMeasure (G.fluid u) p A,
      Tendsto (localDimensionQuotient (harmonicApertureMeasure (G.fluid u) p A) x)
        (𝓝[>] 0) (𝓝 (d : ℝ)))
    {a C K M τ L b : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hL : 0 < L) (hb : 0 < b) :
    ∃ Λ : ℝ, 1 < Λ ∧
      ∀ {J : Type*} [Fintype J] {H R s t : ℝ}, 0 < H → 0 ≤ R → 0 < s → s ≤ t →
      ∀ (F : ℕ → FrozenCapArray n ι a C) (i : J → ι)
        (o : J → Ambient (n+1)) (l : J → ℝ) (hl : ∀ j, 0 < l j)
        (O : J → Ambient (n+1) ≃ₗᵢ[ℝ] Ambient (n+1)),
        let f (j : J) := exitSimilarity (o j) (hl j) (O j)
        let U (j : J) := f j '' G.fluid u
        let V (m : ℕ) (j : J) := f j '' G.widthCutoff u m
        (_hMatch : ∀ m j, (F m).middleProductBase (i j) = V m j) →
        (_hp : ∀ j, f j p ∈ upperHalfSpace n) →
        (_hOut : ∀ m j, upperHalfSpace n ⊆ V m j) →
        (_hLow : ∀ j z, z ∈ U j → -H ≤ planarHeight z) →
        (_hCork : ∀ m j, TwoSidedPhaseBalls (V m j) b) →
        (_hF : ∀ m, OutwardPhaseModels (n+1) K M τ (capVerticalSwap n ⁻¹' (F m).domain)) →
        (_hP : ∀ m j, OutwardPhaseModels (n+1) K M τ (planarProductDomain (V m j))) →
        (_hFloor : ∀ m z, z ∈ capVerticalSwap n ⁻¹' (F m).domain → -H ≤ planarHeight z) →
        ∀ (P : J → Set (Ambient (n+1))) (_hPmeas : ∀ j, MeasurableSet (P j))
          (_hPbounded : ∀ j, Bornology.IsBounded (P j))
          (_hCarrier : ∀ j, P j ∩ frontier (U j) ⊆ f j '' A)
          (x : ℕ → J → Ambient ((n+1)+1)) (r : ℕ → J → ℝ)
          (_hx : ∀ m j, x m j ∈ frontier (capVerticalSwap n ⁻¹' (F m).domain))
          (_hxR : ∀ m j, ‖x m j‖ ≤ R) (_hr : ∀ m j, s ≤ r m j ∧ r m j ≤ t)
          (_hWindow : ∀ m j z, capVerticalSwap n z ∈ ball (x m j) (Λ*r m j) →
            let y := z.ofLp (Fin.last (n+1))
            (F m).width ≤ y - (F m).lo ∧ (F m).width ≤ (F m).hi - y ∧
              Harmonic.dropLast (Harmonic.dropLast z) ∈ (F m).footprint y (i j))
          (_hProj : ∀ m j z, capVerticalSwap n z ∈ ball (x m j) (Λ*r m j) →
            Harmonic.dropLast z ∈ P j)
          (B E : ℕ → Set (Ambient ((n+1)+1)))
          (_hCover : ∀ m, B m \ E m ⊆ ⋃ j, frozenMiddleWindow (F m) (x m j) (r m j))
          {D : ℝ} (_hD : D < (d : ℝ)+1) (N : ℕ)
          {δ ε : ENNReal} (_hδ : δ < ε)
          (_hDiscard : ∀ᶠ m in atTop, capPlanarEntranceMeasure (F m).isOpen_domain (E m) ≤ δ),
        ∀ᶠ m in atTop, ∀ S : Finset (Grid ((n+1)+1)), S.card ≤ N*octadicListLength L D m →
          capPlanarEntranceMeasure (F m).isOpen_domain (B m ∩ cellEvent (octadicCoarseSide L m) S) < ε := by
  obtain ⟨Λ, hΛ, h⟩ := uniform_frozen_cap_octadic_predecessor_small_lists_before_pitch
    (ι := ι) (a := a) (C := C) G hMount u hA hRoot hDim hK hM hτ hτK hb
  exact ⟨Λ, hΛ, h hL⟩

end

end ABG5
