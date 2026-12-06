module

public import ABG5.NormalWitnessRootError
public import ABG5.G26AffinePrototype
public import ABG5.CenteredAttenuationWorldAddress
import Mathlib.Tactic

@[expose] public section

namespace ABG5

open Filter Harmonic Metric Set
open scoped Topology

noncomputable section

/-- Summing the mounted normal displacement starting after the root keeps
the attenuation factor even when the first clock widths themselves do
not scale with attenuation. -/
theorem ResetMotion.shadow_frozen_root_of_first_width
    {n : ℕ} {X I : Type*} [TopologicalSpace X]
    (G : ResetMotion n X I) (hMount : G.Mounted) (t : X) {s : ℝ}
    (hs : 0 ≤ s) (hWidth : ∀ i, G.ratio t i ≤ s)
    {y : Ambient n} (hy : y ∈ closure (G.fluid t)) :
    ∃ z ∈ closure (G.base ∪ G.piece t []),
      dist y z ≤ G.amplitude t * (G.heightBound/(1-G.contraction)) * s := by
  let R := resetStage G.base (G.generationPiece t)
  let D (j : ℕ) := R (j+1)
  have hBase (j : ℕ) : G.base ⊆ R j := by
    induction j with
    | zero => exact subset_rfl
    | succ j ih => exact ih.trans subset_union_left
  have hGen (j : ℕ) (w : List I) (hw : w.length < j) : G.piece t w ⊆ R j := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases he : w.length = j
      · intro y hy
        exact Or.inr (mem_iUnion.mpr ⟨w, by simpa only [ResetMotion.generationPiece, he, ite_true] using hy⟩)
      · exact (ih (by omega)).trans subset_union_left
  have hD₀ : D 0 = G.base ∪ G.piece t [] := by
    ext z
    change z ∈ G.base ∪ (⋃ w, G.generationPiece t 0 w) ↔ _
    simp only [mem_union,mem_iUnion,ResetMotion.generationPiece]
    refine or_congr_right ⟨?_,?_⟩
    · rintro ⟨w,hw⟩
      cases w with
      | nil => simpa using hw
      | cons _ _ => simp at hw
    · intro h
      exact ⟨[],by simpa using h⟩
  have hUnion : G.fluid t ⊆ ⋃ j, D j := by
    intro z hz
    rw [G.fluid_eq_motionDomain] at hz
    rcases hz with hz | hz
    · exact mem_iUnion.mpr ⟨0,hBase 1 hz⟩
    · obtain ⟨w,hw⟩ := mem_iUnion.mp hz
      exact mem_iUnion.mpr ⟨w.length,hGen (w.length+1) w (by omega) hw⟩
  have hx := (G.amplitude_bounds t).1
  have hH : 0 ≤ G.amplitude t * G.heightBound * s := by positivity [G.heightBound_nonneg]
  have hStep (j : ℕ) (v : Ambient n) (hv : v ∈ D (j+1)) :
      ∃ f ∈ closure (D j), dist v f ≤
        (G.amplitude t * G.heightBound * s) * G.contraction^j := by
    rcases hv with hv | hv
    · exact ⟨v,subset_closure hv,by rw [dist_self]; positivity [G.contraction_nonneg]⟩
    · obtain ⟨w,hw⟩ := mem_iUnion.mp hv
      by_cases hDepth : w.length = j+1
      · have hw' : v ∈ G.piece t w := by simpa only [ResetMotion.generationPiece,hDepth,ite_true] using hw
        obtain ⟨hPos,z,hz,rfl⟩ := (G.mem_piece_iff t w v).mp hw'
        have hAnc : G.ancestorFluid t w ⊆ D j := by
          rintro f (hf | hf)
          · exact hBase (j+1) hf
          · obtain ⟨p,hp⟩ := mem_iUnion.mp hf
            obtain ⟨hp,hf⟩ := mem_iUnion.mp hp
            obtain ⟨u,hu,he⟩ := hp
            have hPosLen : 0 < u.length := List.length_pos_iff.mpr hu
            have hLen := congrArg List.length he
            rw [List.length_append,hDepth] at hLen
            exact hGen (j+1) p (by omega) hf
        refine ⟨G.wordMap t w (G.amplitude t • G.foot z),
          closure_mono hAnc (hMount t w z hz hPos),?_⟩
        rw [G.wordMap_dist,dist_smul₀,Real.norm_of_nonneg hx]
        have hW : G.siteWidth t w ≤ s*G.contraction^j := by
          cases w with
          | nil => simp at hDepth
          | cons i p =>
            have hP : p.length = j := by simpa using hDepth
            rw [G.siteWidth_cons,← hP]
            exact mul_le_mul (hWidth i) (G.siteWidth_bounds t p).2
              (G.siteWidth_bounds t p).1 hs
        calc
          _ ≤ (s*G.contraction^j)*(G.amplitude t*G.heightBound) :=
            mul_le_mul hW (mul_le_mul_of_nonneg_left (G.foot_bound z hz) hx)
              (by positivity) (by positivity [G.contraction_nonneg])
          _ = _ := by ring
      · simp [ResetMotion.generationPiece,hDepth] at hw
  obtain ⟨z,hz,hDist⟩ := generation_shadow D (G.base_nonempty.mono (hBase 1))
    hH G.contraction_nonneg G.contraction_lt_one hStep y (closure_mono hUnion hy)
  rw [hD₀] at hz
  refine ⟨z,hz,?_⟩
  rw [dist_comm]
  exact hDist.trans_eq (by ring)

namespace NormalWitness

local notation "Amplitude" => Icc (0 : ℝ) 1

theorem phase_of_nested_shadow {d : ℕ} {D F : Set (Ambient (d+1))}
    {a ρ E s : ℝ} {i₀ : Fin d} (ha : 0 ≤ a) (hρ : 0 < ρ) (hs : 0 ≤ s)
    (hOut : F ⊆ D) (hNear : ∀ y ∈ closure D, ∃ z ∈ closure F, dist y z ≤ s)
    (hError : (1+a)*s < E) (hRoom : E+s ≤ windowRadius ρ)
    (hF : ∀ j, ∀ z ∈ ball (panelCenter a ρ i₀ j) (affineRadius ρ),
      z ∈ F ↔ 0 < panelLinear a j (z-panelCenter a ρ i₀ j))
    (j : Option (Fin d)) :
    BilateralPhaseComparison D F (ball (panelCenter a ρ i₀ j) (windowRadius ρ)) E := by
  have hse : s ≤ E := (le_mul_of_one_le_left hs (by linarith)).trans hError.le
  have he : 0 ≤ E := hs.trans hse
  refine ⟨?_,?_,?_,?_⟩
  · intro y _ hy
    obtain ⟨z,hz,hd⟩ := hNear y hy
    exact ⟨z,hz,hd.trans hse⟩
  · intro y _ hy
    exact ⟨y,closure_mono hOut hy,by simpa using he⟩
  · intro y _ hy
    exact ⟨y,fun h ↦ hy (hOut h),by simpa using he⟩
  · intro y hy hyF
    let c := panelCenter a ρ i₀ j
    let u := y-E • verticalUnit d
    have hBig : affineRadius ρ = 2*windowRadius ρ := by unfold affineRadius windowRadius; ring
    have hR : 0 < windowRadius ρ := by unfold windowRadius; positivity
    have hyAf : y ∈ ball c (affineRadius ρ) := ball_subset_ball (by rw [hBig]; linarith) hy
    have hyL : panelLinear a j (y-c) ≤ 0 :=
      le_of_not_gt (fun h ↦ hyF ((hF j y hyAf).mpr h))
    have huDist : dist y u = E := by
      rw [dist_eq_norm,show y-u = E • verticalUnit d by dsimp [u]; abel,
        norm_smul,norm_verticalUnit,mul_one,Real.norm_of_nonneg he]
    refine ⟨u,?_,huDist.le⟩
    intro hu
    obtain ⟨z,hz,huz⟩ := hNear u (subset_closure hu)
    have hzAf : z ∈ ball c (affineRadius ρ) := by
      apply mem_ball.mpr
      linarith [dist_triangle z u c,dist_triangle u y c,mem_ball.mp hy,dist_comm z u,dist_comm u y]
    have hzL := closure_panel_nonnegative (hF j) hzAf hz
    change 0 ≤ panelLinear a j (z-c) at hzL
    have huL : panelLinear a j (u-c) = panelLinear a j (y-c)-E := by
      simp only [u,map_sub,map_smul,panelLinear_verticalUnit,smul_eq_mul,mul_one]
      ring
    have hd := panelLinear_dist_bound ha j (z-c) (u-c)
    rw [dist_sub_right,dist_comm z u,huL] at hd
    have hle := (le_abs_self _).trans (hd.trans (mul_le_mul_of_nonneg_left huz (by positivity)))
    linarith only [hle,hzL,hyL,hError]

private theorem point_in_affine_witness_bounds {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (i₀ : Fin d) (i : Option (Fin d)) {z : Ambient (d+1)}
    (hz : z ∈ ball (panelCenter (1/2) ρ i₀ i) (affineRadius ρ)) :
    (∀ k : Fin d, |z k.castSucc| < (9/4)*ρ) ∧ |z (Fin.last d)| < ρ/2 := by
  let p := panelCenter (1/2) ρ i₀ i
  have hClose (k : Fin (d+1)) : |z k-p k| < ρ/4 := by
    have h := PiLp.dist_apply_le z p k
    rw [Real.dist_eq] at h
    exact h.trans_lt (mem_ball.mp hz)
  have hXY (k : Fin d) : |p k.castSucc| ≤ 2*ρ := by
    cases i with
    | none =>
      change |(horizontalLayer 0 (EuclideanSpace.single i₀ (2*ρ))) k.castSucc| ≤ _
      simp only [horizontalLayer,WithLp.ofLp_toLp,Fin.snoc_castSucc,EuclideanSpace.single,PiLp.single_apply]
      split_ifs <;> simp [abs_of_nonneg hρ.le,show 0 ≤ 2*ρ by positivity]
    | some j =>
      change |(horizontalLayer (-(1/2*ρ/2)) (EuclideanSpace.single j (ρ/2))) k.castSucc| ≤ _
      simp only [horizontalLayer,WithLp.ofLp_toLp,Fin.snoc_castSucc,EuclideanSpace.single,PiLp.single_apply]
      split_ifs
      · rw [abs_of_nonneg (by positivity : 0 ≤ ρ/2)]
        linarith
      · simp [hρ.le]
  have hZ : |p (Fin.last d)| ≤ ρ/4 := by
    cases i <;> simp only [p,panelCenter,horizontalLayer_height,abs_zero,abs_neg]
    · positivity
    · rw [abs_of_nonneg (by positivity : 0 ≤ (1/2:ℝ)*ρ/2)]
      linarith
  have hAbs (k : Fin (d+1)) : |z k| ≤ |z k-p k|+|p k| := by
    simpa only [sub_add_cancel] using abs_add_le (z k-p k) (p k)
  exact ⟨fun k ↦ by linarith [hAbs k.castSucc,hXY k,hClose k.castSucc],
    by linarith [hAbs (Fin.last d),hClose (Fin.last d)]⟩

/-- The literal frozen collar remains affine throughout the larger balls
needed for the displacement comparison. The panel centers and pitch are
the ones of `withG26Witness_panel`. -/
theorem FrozenCapArray.withG26Witness_mem_affine
    {n : ℕ} {I : Type*} {A C l c : ℝ} (F : FrozenCapArray n I A C) (hl : 0 < l)
    (hCollar : g26WitnessCenter n c (Fin.last n)+3*(l/16) ≤ F.lo)
    (i₀ : Fin (n+1)) (i : Option (Fin (n+1))) {z : Ambient (n+1+1)}
    (hz : z ∈ ball (panelCenter (1/2) (l/16) i₀ i) (affineRadius (l/16))) :
    resetFrameBasePoint (g26WitnessCenter n c)+z ∈ F.withG26Witness l c ↔
      0 < panelLinear (1/2) i (z-panelCenter (1/2) (l/16) i₀ i) := by
  let e := IsometryEquiv.addLeft (resetFrameBasePoint (g26WitnessCenter n c))
  have hρ : 0 < l/16 := by positivity
  have hN := (point_in_affine_witness_bounds hρ i₀ i hz).1 (Fin.last n)
  have hLeft : (dropLast (e z)) (Fin.last n) ≤ F.lo := by
    change (resetFrameBasePoint (g26WitnessCenter n c)+z) (Fin.last n).castSucc ≤ F.lo
    rw [PiLp.add_apply]
    simp only [resetFrameBasePoint,Fin.snoc_castSucc]
    linarith [le_abs_self (z (Fin.last n).castSucc)]
  change e z ∈ capVerticalSwap n ⁻¹' F.domain ∪ e '' fluid (1/2) (l/16) ↔ _
  rw [mem_union,F.phase_flat_left _ hLeft,e.injective.mem_set_image,← fluid_iff_panel hρ (1/2) i₀ i hz]
  refine or_iff_right_of_imp fun h ↦ ?_
  change 0 < (resetFrameBasePoint (g26WitnessCenter n c)+z) (Fin.last (n+1)) at h
  simp only [PiLp.add_apply,resetFrameBasePoint,Fin.snoc_last,zero_add] at h
  exact (negativeTent_height_bounds (by norm_num : (0:ℝ) ≤ 1/2) hρ.le (baseCoords z)).2.trans_lt h

/-- The original pitch-sized window, placed by the actual attenuation
homothety; no change in the pitch or tent plane is made. -/
def g26WitnessChart (n : ℕ) (c : ℝ) {x : ℝ} (hx : 0 < x) :
    Ambient (n+1+1) ≃ₜ Ambient (n+1+1) :=
  exitSimilarity (x • resetFrameBasePoint (g26WitnessCenter n c)) hx
    (LinearIsometryEquiv.refl ℝ _)

theorem g26WitnessChart_apply (n : ℕ) (c : ℝ) {x : ℝ} (hx : 0 < x) (z : Ambient (n+1+1)) :
    g26WitnessChart n c hx z = x • (resetFrameBasePoint (g26WitnessCenter n c)+z) := by
  rw [g26WitnessChart,exitSimilarity_apply,LinearIsometryEquiv.coe_refl,id_eq,smul_add]

private theorem g26WitnessChart_dist (n : ℕ) (c : ℝ) {x : ℝ} (hx : 0 < x) (z y : Ambient (n+1+1)) :
    dist (g26WitnessChart n c hx z) (g26WitnessChart n c hx y) = x*dist z y := by
  rw [g26WitnessChart_apply,g26WitnessChart_apply,dist_smul₀,dist_add_left,Real.norm_of_nonneg hx.le]

theorem g26WitnessChart_affineBall_subset_aperture {n : ℕ} {l c b x : ℝ}
    (hl : 0 < l) (hlc : l ≤ c) (hc : c ≤ 1/4) (hb : 0 < b) (hFit : l < b*c)
    (hx : 0 < x) (hx₁ : x ≤ 1) (i₀ : Fin (n+1)) (i : Option (Fin (n+1))) :
    ball (panelCenter (1/2) (l/16) i₀ i) (affineRadius (l/16)) ⊆
      g26WitnessChart n c hx ⁻¹' resetDoublePyramid (sweepUnitBase (n+1)) b := by
  intro z hz
  have hρ : 0 < l/16 := by positivity
  have h := point_in_affine_witness_bounds hρ i₀ i hz
  let w := resetFrameBasePoint (g26WitnessCenter n c)+z
  have hc₀ : 0 < c := hl.trans_le hlc
  have hCenter (j : Fin (n+1)) : |g26WitnessCenter n c j| ≤ 1/2-c/2 := by
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · rw [g26WitnessCenter,horizontalLayer_height,abs_of_nonpos (by linarith)]
      linarith
    · change |Fin.snoc (α := fun _ : Fin (n+1) ↦ ℝ) (0 : Ambient n).ofLp
        (-(1/2)+c/2) k.castSucc| ≤ _
      rw [Fin.snoc_castSucc,PiLp.zero_apply,abs_zero]
      linarith
  have hHoriz (j : Fin (n+1)) : |w j.castSucc| ≤ 1/2-c/4 := by
    change |(resetFrameBasePoint (g26WitnessCenter n c)+z) j.castSucc| ≤ _
    rw [PiLp.add_apply]
    simp only [resetFrameBasePoint,Fin.snoc_castSucc]
    exact (abs_add_le _ _).trans (by linarith [hCenter j,h.1 j])
  have hVert : |w (Fin.last (n+1))| < l/32 := by
    have hv : |z (Fin.last (n+1))| < l/32 := by linarith only [h.2]
    simpa [w,PiLp.add_apply,resetFrameBasePoint,Fin.snoc_last] using hv
  rw [mem_preimage,g26WitnessChart_apply,sweepUnitPyramid_mem_iff (Nat.succ_pos _) hb]
  intro j
  simp only [PiLp.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hx]
  have hzB := (mul_le_of_le_one_left (abs_nonneg (w (Fin.last (n+1)))) hx₁).trans_lt hVert
  have hAw := (mul_le_of_le_one_left (abs_nonneg (w j.castSucc)) hx₁).trans (hHoriz j)
  exact hzB.trans ((by linarith : l/32 < b*(c/4)).trans_le
    (mul_le_mul_of_nonneg_left (by linarith only [hAw]) hb.le))

/-- In the actual moving root, the normalized witness phase is exactly
the translated frozen G26 phase, before adding descendants. -/
theorem g26WitnessChart_root_phase
    {n : ℕ} {X I J : Type*} [TopologicalSpace X] {A C B l c : ℝ}
    (F : FrozenCapArray n J A C) (G : ResetMotion (n+1+1) X I) (t : X)
    (hBase : G.base = upperHalfSpace (n+1))
    (hPr : G.prototype = g26CenteredCap (F.withG26Witness l c) B)
    (hCap : upperHalfSpace (n+1) ∪ g26CenteredCap (F.withG26Witness l c) B = F.withG26Witness l c)
    (hx : 0 < G.amplitude t) (z : Ambient (n+1+1)) :
    g26WitnessChart n c hx z ∈ G.base ∪ G.piece t [] ↔
      resetFrameBasePoint (g26WitnessCenter n c)+z ∈ F.withG26Witness l c := by
  let w := resetFrameBasePoint (g26WitnessCenter n c)+z
  have hUp : G.amplitude t • w ∈ upperHalfSpace (n+1) ↔ w ∈ upperHalfSpace (n+1) := by
    change 0 < (G.amplitude t • w) (Fin.last (n+1)) ↔ _
    rw [PiLp.smul_apply,smul_eq_mul,mul_pos_iff_of_pos_left hx]
    rfl
  have hPiece : G.amplitude t • w ∈ G.piece t [] ↔ w ∈ G.prototype := by
    rw [G.mem_piece_iff]
    simp only [ResetMotion.physicalWidth,ResetMotion.siteWidth_nil,one_mul,hx,true_and,
      ResetMotion.wordMap]
    exact ⟨fun ⟨y,hy,he⟩ ↦ smul_right_injective _ hx.ne' he ▸ hy,
      fun hy ↦ ⟨w,hy,rfl⟩⟩
  rw [g26WitnessChart_apply,hBase,mem_union,← hCap,mem_union,← hPr]
  exact or_congr hUp hPiece

theorem frontier_agrees_in_open {d : ℕ} {D F P : Set (Ambient (d+1))}
    (hP : IsOpen P) (hEq : D ∩ P = F ∩ P) :
    frontier D ∩ P = frontier F ∩ P := by
  rw [← frontier_inter_open_inter hP,hEq,frontier_inter_open_inter hP]

theorem WindowBands.transfer_on {d : ℕ} {S S' P : Set (Ambient (d+1))}
    {a ρ δ : ℝ} {i₀ : Fin d} (hρ : 0 < ρ)
    (h : WindowBands a ρ i₀ S P δ) (he : S' ∩ P = S ∩ P) :
    WindowBands a ρ i₀ S' P δ := by
  have hSmall : windowRadius ρ/4 ≤ windowRadius ρ := by unfold windowRadius; linarith
  refine ⟨h.windows,?_,?_⟩
  · intro j
    obtain ⟨z,hz,hzW⟩ := h.companions j
    exact ⟨z,(show z ∈ S' ∩ P from he ▸ ⟨hz,h.windows j (ball_subset_ball hSmall hzW)⟩).1,hzW⟩
  · intro j z hz
    exact h.slab j z ⟨(show z ∈ S ∩ P from he ▸ ⟨hz.1,h.windows j hz.2⟩).1,hz.2⟩

/-- The actual centered G26 motion has all the independent slab tests
at all sufficiently deep cutoffs. The threshold uses the literal pitch
and a uniform bound for the mounted normal tail, before choosing the
positive attenuation. The same tests hold in every positive-width word. -/
theorem eventually_g26_adjusted_root_and_word_slabs
    {n : ℕ} {J : Type*} {A C B l c b η H : ℝ}
    (hl : 0 < l) (hlc : l ≤ c) (hc : c ≤ 1/4) (hb : 0 < b) (hFit : l < b*c)
    (hH : 0 < H) (q : ℕ) (i₀ : Fin (n+1))
    (F : ℕ → FrozenCapArray n J A C)
    (hCollar : ∀ m, g26WitnessCenter n c (Fin.last n)+3*(l/16) ≤ (F m).lo)
    (hCap : ∀ m, upperHalfSpace (n+1) ∪ g26CenteredCap ((F m).withG26Witness l c) B =
      (F m).withG26Witness l c)
    {I : ℕ → Type*} (G : (m : ℕ) → ResetMotion (n+1+1) Amplitude (I m))
    (hBase : ∀ m, (G m).base = upperHalfSpace (n+1))
    (hPr : ∀ m, (G m).prototype = g26CenteredCap ((F m).withG26Witness l c) B)
    (hAmp : ∀ m x, (G m).amplitude x = x.val)
    (hMount : ∀ m, (G m).Mounted)
    (hBound : ∀ m, (G m).heightBound/(1-(G m).contraction) ≤ H)
    (hWidth : ∀ m x i, (G m).ratio x i ≤ resetOctadicSide (q+m))
    (hLayout : ∀ m x, (G m).CenteredFirstGeneration x b η) :
    ∃ m₀, ∀ m ≥ m₀, ∀ (x : Amplitude) (hx : 0 < x.val),
      let e := g26WitnessChart n c hx
      let W := resetDoublePyramid (sweepUnitBase (n+1)) b
      let ρ := l/16
      let E : ℝ := (8*(1+1/2))*H*resetOctadicSide (q+m)
      let δ := (1+1/2)*E
      2*δ < segmentTime (n+1) ρ ∧ 4*δ < (1/2)*segmentTime (n+1) ρ ∧
      WindowBands (1/2) ρ i₀ (e ⁻¹' frontier ((G m).fluid x)) (e ⁻¹' W) δ ∧
      ∀ (w : List (I m)) (hw : 0 < (G m).siteWidth x w),
        WindowBands (1/2) ρ i₀
          ((e.trans ((G m).wordSimilarity x w hw)) ⁻¹' frontier ((G m).fluid x))
          (e ⁻¹' W) δ := by
  let ρ := l/16
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  obtain ⟨m₀,hDepth⟩ := exists_witness_octadic_depth (n+1) (a := (1/2:ℝ)) (ρ := ρ)
    (l := 1) (by norm_num) hρ hH one_pos
  refine ⟨m₀,?_⟩
  intro m hm x hx e W ρ' E δ
  let g := G m
  let s := resetOctadicSide (q+m)
  have hs : 0 < s := resetOctadicSide_pos _
  have hE : 0 ≤ E := by dsimp [E]; positivity
  obtain ⟨_,hRoom,hSmall,hThin₁,hThin₂⟩ := hDepth (q+m) (by omega)
  simp only [terminalBlockSide,one_mul] at hRoom hSmall hThin₁ hThin₂
  let D := e ⁻¹' g.fluid x
  let U := e ⁻¹' (g.base ∪ g.piece x [])
  have hWindows (j : Option (Fin (n+1))) :
      ball (panelCenter (1/2) ρ i₀ j) (windowRadius ρ) ⊆ e ⁻¹' W := by
    have hR : windowRadius ρ ≤ affineRadius ρ := by unfold windowRadius affineRadius; linarith
    exact (ball_subset_ball hR).trans
      (g26WitnessChart_affineBall_subset_aperture hl hlc hc hb hFit hx x.property.2 i₀ j)
  have hFrozen (j : Option (Fin (n+1))) (z : Ambient (n+1+1))
      (hz : z ∈ ball (panelCenter (1/2) ρ i₀ j) (affineRadius ρ)) :
      z ∈ U ↔ 0 < panelLinear (1/2) j (z-panelCenter (1/2) ρ i₀ j) := by
    have hAmpPos : 0 < g.amplitude x := by rw [show g.amplitude x = x.val from hAmp m x]; exact hx
    have heq : e z = g26WitnessChart n c hAmpPos z := by
      change g26WitnessChart n c hx z = _
      rw [g26WitnessChart_apply,g26WitnessChart_apply,show g.amplitude x = x.val from hAmp m x]
    change e z ∈ g.base ∪ g.piece x [] ↔ _
    rw [heq]
    exact (g26WitnessChart_root_phase (F m) g x (hBase m) (hPr m) (hCap m) hAmpPos z).trans
      (FrozenCapArray.withG26Witness_mem_affine (F m) hl (hCollar m) i₀ j hz)
  have hUD : U ⊆ D := by
    intro z hz
    change e z ∈ g.base ∪ g.piece x [] at hz
    change e z ∈ g.fluid x
    rw [g.fluid_eq_motionDomain]
    exact hz.elim Or.inl (fun hz ↦ Or.inr (mem_iUnion.mpr ⟨[],hz⟩))
  have hNear (z : Ambient (n+1+1)) (hz : z ∈ closure D) :
      ∃ w ∈ closure U, dist z w ≤ H*s := by
    have hz' : e z ∈ closure (g.fluid x) := by
      change z ∈ closure (e ⁻¹' g.fluid x) at hz
      rwa [← e.preimage_closure] at hz
    obtain ⟨y, hy, hd⟩ := g.shadow_frozen_root_of_first_width (hMount m) x hs.le (hWidth m x) hz'
    have hy' : e.symm y ∈ closure U := by
      change e.symm y ∈ closure (e ⁻¹' (g.base ∪ g.piece x []))
      rw [← e.preimage_closure]
      simpa only [mem_preimage,e.apply_symm_apply] using hy
    refine ⟨e.symm y,hy',?_⟩
    apply (mul_le_mul_iff_of_pos_left hx).mp
    change dist (e z) y ≤ _ at hd
    rw [← g26WitnessChart_dist n c hx z (e.symm y)]
    change dist (e z) (e (e.symm y)) ≤ _
    rw [e.apply_symm_apply]
    exact hd.trans (by
      rw [show g.amplitude x = x.val from hAmp m x]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hBound m) hs.le) hx.le)
  have hErr : (1+(1/2:ℝ))*(H*s) < E := by
    dsimp [E]
    have hp : 0 < H*s := mul_pos hH hs
    linarith only [hp]
  have hRoom' : E+H*s ≤ windowRadius ρ := by
    have hp : 0 ≤ H*s := (mul_pos hH hs).le
    dsimp [E,s] at hp ⊢
    linarith only [hRoom,hp]
  have hCmp := phase_of_nested_shadow (a := (1/2:ℝ)) (by norm_num) hρ
    (mul_pos hH hs).le hUD hNear hErr hRoom' hFrozen
  have hBands := windowBands_of_phase_comparison (by norm_num : (0:ℝ) ≤ 1/2) hρ hE
    ((g.open_fluid x).preimage e.continuous) hSmall hWindows hFrozen hCmp
  have hBands' : WindowBands (1/2) ρ i₀ (e ⁻¹' frontier (g.fluid x)) (e ⁻¹' W) δ := by
    change WindowBands (1/2) ρ i₀ (frontier (e ⁻¹' g.fluid x)) (e ⁻¹' W) δ at hBands
    rw [← e.preimage_frontier] at hBands
    exact hBands
  refine ⟨hThin₁,hThin₂,hBands',?_⟩
  intro w hw
  let Q := g.wordSimilarity x w hw
  have hEq := g.fluid_word_agrees_of_first_generation x W
    ((hLayout m x).cap_subset g) ((hLayout m x).wordMap_subset g)
    ((hLayout m x).wordMap_disjoint g) ((hLayout m x).wordMap_flat g) w hw
  have hFr := frontier_agrees_in_open (isOpen_resetDoublePyramid _ _) hEq
  rw [← Q.preimage_frontier] at hFr
  apply hBands'.transfer_on hρ
  change e ⁻¹' (Q ⁻¹' frontier (g.fluid x) ∩ W) =
    e ⁻¹' (frontier (g.fluid x) ∩ W)
  rw [hFr]

#print axioms ResetMotion.shadow_frozen_root_of_first_width
#print axioms FrozenCapArray.withG26Witness_mem_affine
#print axioms eventually_g26_adjusted_root_and_word_slabs

end NormalWitness
end
end ABG5
