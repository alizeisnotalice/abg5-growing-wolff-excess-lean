module

public import ABG5.HighSeedArrayCutAtlas

/-! Finite separated physical centers in every native seed-array bin. -/

@[expose] public section

namespace ABG5.HighSeedReference

open ABG4.PhysicalMixedLayout Harmonic Metric Set

noncomputable section

variable {t : Ambient 2 → ℝ} {l c : ℝ}

/-- The finite array of actual old centered words in native bin `k`. -/
def InitialNativeWord (B : GeneratorBounds t) (l c : ℝ) (k : ℕ) :=
  InitialCell l c × {w : List (HighLabel t) //
    resetOctadicSide (k+1) < (motion B).siteWidth () w ∧
    (motion B).siteWidth () w ≤ resetOctadicSide k}

instance (B : GeneratorBounds t) (l c : ℝ) (k : ℕ) : Finite (InitialNativeWord B l c k) := by
  have hFin : {w : List (HighLabel t) | resetOctadicSide (k+1) < (motion B).siteWidth () w ∧
      (motion B).siteWidth () w ≤ resetOctadicSide k}.Finite :=
    ((motion B).finite_widthCutoff_words () (k+1)).subset (fun _ h => h.1.le)
  let _ := hFin.to_subtype
  unfold InitialNativeWord
  infer_instance

def initialNativeCenter (B : GeneratorBounds t) (hl : 0 < l)
    (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool)
    {k : ℕ} (u : InitialNativeWord B l c k) : Ambient 3 :=
  initialPlacement hl u.1 (σ u.1) (flip u.1) ((motion B).wordMap () u.2.1 0)

theorem native_word_ball_in_unit_support (B : GeneratorBounds t) (w : List (HighLabel t)) :
    ball ((motion B).wordMap () w 0) ((motion B).siteWidth () w*(1/20)) ⊆
      resetDoublePyramid (sweepUnitBase 2) (1/5) := by
  let H := nativeClippedMotion B
  let h := nativeClippedMotion_ratio_pos B
  let R := resetDoublePyramid (sweepUnitBase 2) (1/5)
  let E := H.placedWord () h w
  have hMap (u : List (HighLabel t)) :
      (H.placedWord () h u : Ambient 3 → Ambient 3) = (motion B).wordMap () u := by
    funext z
    simp only [H,ResetMotion.placedWord,ResetMotion.wordSimilarity_apply,nativeClippedMotion_wordMap]
  have hBall : ball (0 : Ambient 3) (1/20) ⊆ R := by
    intro z hz
    have hNorm : ‖z‖ < 1/20 := by simpa only [mem_ball,dist_zero_right] using hz
    have hCoord (i : Fin 3) : |z i| < 1/20 :=
      (show |z i| ≤ ‖z‖ from by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z i).trans_lt hNorm
    apply (sweepUnitPyramid_mem_iff (by decide : 0 < 2) (by norm_num : (0:ℝ) < 1/5) z).mpr
    intro i
    linarith [hCoord i.castSucc,hCoord (Fin.last 2)]
  have hEq : E '' ball 0 (1/20) =
      ball ((motion B).wordMap () w 0) ((motion B).siteWidth () w*(1/20)) := by
    change exitSimilarity (H.wordMap () w 0) (H.positive_word_width () h w) (H.wordTurn w) ''
      ball 0 (1/20) = _
    rw [image_ball_exitSimilarity]
    change ball (H.placedWord () h w 0) (H.siteWidth () w*(1/20)) = _
    rw [hMap w,nativeClippedMotion_width]
  rw [← hEq]
  apply (image_mono hBall).trans
  have hInside := (nativeClippedMotion_first_geometry B).1
  simp only [E,hMap]
  exact (motion B).wordMap_image_subset_aperture () R
    (fun a _ => hMap [a] ▸ hInside a) w (H.positive_word_width () h w)

/-- Each true old word bears a small physical ball inside its own open
macrocell footprint, in the exact native bin. -/
theorem initialNativeCenter_ball_subset_prism (B : GeneratorBounds t) (hl : 0 < l)
    (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool)
    {k : ℕ} (u : InitialNativeWord B l c k) :
    ball (initialNativeCenter B hl σ flip u) ((l/160)*resetOctadicSide k) ⊆
      dropLast ⁻¹' initialFootprint u.1 := by
  let E := initialPlacement hl u.1 (σ u.1) (flip u.1)
  let w := u.2.1
  let r := (motion B).siteWidth () w*(1/20)
  have hLo : (l/160)*resetOctadicSide k ≤ l*r := by
    have hh : resetOctadicSide (k+1) = (1/8:ℝ)*resetOctadicSide k := by
      simp only [resetOctadicSide,pow_succ]
      ring
    have h : (1/8:ℝ)*resetOctadicSide k < (motion B).siteWidth () w := by
      rw [← hh]
      exact u.2.2.1
    calc
      _ = l * ((1/8:ℝ)*resetOctadicSide k * (1/20)) := by ring
      _ ≤ l*r := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.le (by norm_num)) hl.le
  apply (ball_subset_ball hLo).trans
  have he : E '' ball ((motion B).wordMap () w 0) r = ball (initialNativeCenter B hl σ flip u) (l*r) :=
    image_ball_exitSimilarity _ _ hl _ _
  rw [← he]
  rintro z ⟨y,hy,rfl⟩
  have hyR := native_word_ball_in_unit_support B w hy
  have hyFoot : dropLast y ∈ sweepUnitBase 2 := by
    by_contra hh
    have hz : resetWall (sweepUnitBase 2) y = 0 := infDist_zero_of_mem hh
    change |y (Fin.last 2)| < (1/5)*resetWall (sweepUnitBase 2) y at hyR
    rw [hz,mul_zero] at hyR
    exact hyR.not_ge (abs_nonneg _)
  exact (sweepPlaced_mem_microcell_iff _ hl u.1.val (σ u.1) (flip u.1) y).mpr hyFoot

/-- Uniform separation across distinct words in the same macrocell, and
across disjoint actual installed macrocells. -/
theorem initialNativeCenter_separated (B : GeneratorBounds t) (hl : 0 < l)
    (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool)
    {k : ℕ} (u v : InitialNativeWord B l c k) (hne : u ≠ v) :
    (l/160)*resetOctadicSide k ≤
      dist (initialNativeCenter B hl σ flip u) (initialNativeCenter B hl σ flip v) := by
  obtain ⟨i,u⟩ := u
  obtain ⟨j,v⟩ := v
  by_cases hij : i = j
  · subst j
    have hw : u.1 ≠ v.1 := fun h => hne (Prod.ext rfl (Subtype.ext h))
    have h := native_widthBin_centers_separated B k hw u.2.1 u.2.2 v.2.1 v.2.2
    simp only [initialNativeCenter,initialPlacement]
    rw [dist_exitSimilarity]
    convert mul_le_mul_of_nonneg_left h hl.le using 1
    ring
  · let r := (l/160)*resetOctadicSide k
    have hr : 0 < r := by dsimp [r]; positivity [resetOctadicSide_pos k]
    by_contra! h
    let ci := initialNativeCenter B hl σ flip (show InitialNativeWord B l c k from (i,u))
    let cj := initialNativeCenter B hl σ flip (show InitialNativeWord B l c k from (j,v))
    have hB : cj ∈ ball ci r := by
      change dist cj ci < (l/160)*resetOctadicSide k
      rw [dist_comm cj ci]
      exact h
    have hI := initialNativeCenter_ball_subset_prism B hl σ flip (k := k) (i,u) hB
    have hJ := initialNativeCenter_ball_subset_prism B hl σ flip (k := k) (j,v) (mem_ball_self hr)
    exact Set.disjoint_left.mp (initialFootprint_pairwise hl hij) hI hJ

/-- The actual signed initial-array patch boundaries and parent-wall
rejections both produce the physical terminal-cut cover. Its constants
are fixed before the cutoff, and the centers have native old widths. -/
theorem exists_initialArray_properDepth_cut_cover (B : GeneratorBounds t) (hl : 0 < l)
    {r L A b η : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1/4) (hr : 0 < r) (hrc : r ≤ c/16)
    (hL : 0 < L) (hA : 0 < A) (hb : 0 < b) (hη : 0 ≤ η) (hηR : η < 1/4)
    (hWitnessAffine : FiniteAffineSet (tunableCollarWitness c r))
    (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool) :
    ∃ J₀ J : Type, ∃ _ : Fintype J₀, ∃ _ : Fintype J,
      ∃ fixed : J₀ → TerminalAffineCut 3, ∃ cut : J → TerminalAffineCut 3,
      ∃ D E : ℝ, 0 < D ∧ 0 < E ∧
        ∀ {C : Type*} {m minLevel : ℕ} {chart : C → TiltedTerminalChart 2},
          (∀ i, (chart i).physicalPatch ⊆
            frontier (initialArray B hl (tunableCollarWitness c r) σ flip m) ∩ closedThinPyramid 0 1 η) →
          (∀ i z, z ∈ frontier (chart i).patch →
            (chart i).pose (resetFrameBasePoint z) ∈ initialRootAperture →
            ¬ HasFlatGerm (initialArray B hl (tunableCollarWitness c r) σ flip m)
              ((chart i).pose (resetFrameBasePoint z))) →
          ∀ s : TiltedTerminalSite chart (sweepUnitBase 2) (IsometryEquiv.refl _) A minLevel,
            minLevel < s.1.2.1 → s.width ≤ terminalBlockSide L⁻¹ m →
            ∀ x ∈ s.support b, x ∈ initialRootAperture →
              (∃ j, x ∈ entryTube (fixed j).points (D*s.width) ∧ x ∈ ball 0 5) ∨
              ∃ (k : ℕ) (u : InitialNativeWord B l c k), k ≤ m ∧
                dist x (initialNativeCenter B hl σ flip u) < E*terminalBlockSide L⁻¹ k ∧
                ∃ j, x ∈ entryTube (initialPlacement hl u.1 (σ u.1) (flip u.1) ''
                  ((nativeClippedMotion B).placedWord () (nativeClippedMotion_ratio_pos B) u.2.1 ''
                    (cut j).points)) (D*s.width) := by
  classical
  obtain ⟨J₀,J,hJ₀,hJ,fixed,cut,hRecord⟩ :=
    exists_initialArray_native_nonflat_recording B hl hc hc₁ hr hrc hWitnessAffine σ flip
  let C₀ := 8*(A+Real.sqrt 2)
  let D := b+(1+η)*C₀
  let E := D+5*l*L
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  let fixed' : J₀ ⊕ (Fin 2 × Bool) → TerminalAffineCut 3 := Sum.elim fixed initialTerminalRimCut
  refine ⟨J₀ ⊕ (Fin 2 × Bool),J,inferInstance,hJ,fixed',cut,D,E,hD,hE,?_⟩
  intro C m minLevel chart hPatch hNo s hDeep hWidth x hx hxRoot
  rcases initialTerminal_near_patch_boundary_or_rim hA hb hη
    (fun i _ hz => (hPatch i hz).2) s hDeep hx with hNear | hRim
  · obtain ⟨v,hv,hDist⟩ := hNear
    let z := (chart s.1.1).pose (resetFrameBasePoint v)
    have hzCl : z ∈ closure (chart s.1.1).physicalPatch :=
      image_closure_subset_closure_image
        ((chart s.1.1).pose.continuous.comp isometry_planeEmbed.continuous)
        ⟨v,frontier_subset_closure hv,rfl⟩
    have hCoeff : b+C₀ ≤ D := by
      dsimp [D]
      nlinarith [mul_nonneg hη hC₀.le]
    have hBound : dist x z < D*s.width :=
      hDist.trans_le (mul_le_mul_of_nonneg_right hCoeff (resetOctadicSide_pos _).le)
    by_cases hzR : z ∈ initialRootAperture
    · have hzF := closure_minimal (fun y hy => (hPatch s.1.1 hy).1) isClosed_frontier hzCl
      rcases hRecord m z hzR hzF (hNo s.1.1 v hv hzR) with hStatic | hActive
      · obtain ⟨j,hj⟩ := hStatic
        exact Or.inl ⟨.inl j,(infDist_le_dist_of_mem hj).trans_lt hBound,initialRootAperture_bounded hxRoot⟩
      · obtain ⟨i,w,k,hk,hLo,hHi,hRad,j,hj⟩ := hActive
        let u : InitialNativeWord B l c k := (i,⟨w,hLo,hHi⟩)
        refine Or.inr ⟨k,u,hk,?_,j,(infDist_le_dist_of_mem hj).trans_lt hBound⟩
        have hk' : resetOctadicSide m ≤ resetOctadicSide k := by
          rw [show m = k+(m-k) by omega,resetOctadicSide,pow_add]
          change (8:ℝ)⁻¹^k*(8:ℝ)⁻¹^(m-k) ≤ (8:ℝ)⁻¹^k
          exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
        have hWidth' : s.width ≤ terminalBlockSide L⁻¹ k :=
          hWidth.trans (mul_le_mul_of_nonneg_left hk' (inv_nonneg.mpr hL.le))
        let center := initialNativeCenter B hl σ flip u
        have hCenter : dist z center ≤ 5*l*resetOctadicSide k := hRad
        calc
          _ ≤ dist x z + dist z center := dist_triangle x z center
          _ < D*s.width + 5*l*resetOctadicSide k := add_lt_add_of_lt_of_le hBound hCenter
          _ ≤ E*terminalBlockSide L⁻¹ k := by
            have hd := mul_le_mul_of_nonneg_left hWidth' hD.le
            have he : E*terminalBlockSide L⁻¹ k =
                D*terminalBlockSide L⁻¹ k + 5*l*resetOctadicSide k := by
              dsimp [E,terminalBlockSide]
              field_simp
            rw [he]
            exact add_le_add hd le_rfl
    · have hzThin := closure_minimal (fun y hy => (hPatch s.1.1 hy).2)
        (isClosed_closedThinPyramid 0 1 η) hzCl
      obtain ⟨e,he⟩ := mem_iUnion.mp (initialRoot_thin_outside_aperture_subset_rim hηR ⟨hzThin,hzR⟩)
      exact Or.inl ⟨.inr e,(infDist_le_dist_of_mem he).trans_lt hBound,initialRootAperture_bounded hxRoot⟩
  · obtain ⟨e,he⟩ := hRim
    exact Or.inl ⟨.inr e,he,initialRootAperture_bounded hxRoot⟩

end

end ABG5.HighSeedReference
