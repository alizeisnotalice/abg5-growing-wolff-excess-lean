module

public import ABG5.HighSeedNativeCutAtlas
public import ABG5.HighSeedTunableDiscard

/-! Localized physical cut provenance for the whole old three-dimensional array. -/

@[expose] public section

namespace ABG5.HighSeedReference

open ABG4.PhysicalMixedLayout Harmonic Metric Set

noncomputable section

variable {t : Ambient 2 → ℝ} {l c : ℝ}

private def closedInitialFootprint (i : InitialCell l c) : Set (Ambient 2) :=
  {z | ∀ k, |z k - sweepLatticeCenter (g26LatticeOrigin 2) l i.val k| ≤ l/2}

private theorem isClosed_closedInitialFootprint (i : InitialCell l c) :
    IsClosed (closedInitialFootprint i) := by
  change IsClosed {z : Ambient 2 | ∀ k,
    |z k - sweepLatticeCenter (g26LatticeOrigin 2) l i.val k| ≤ l/2}
  rw [show {z : Ambient 2 | ∀ k,
    |z k - sweepLatticeCenter (g26LatticeOrigin 2) l i.val k| ≤ l/2} =
      ⋂ k : Fin 2, {z : Ambient 2 |
        |z k - sweepLatticeCenter (g26LatticeOrigin 2) l i.val k| ≤ l/2} by ext z; simp]
  exact isClosed_iInter fun k => isClosed_le
    ((PiLp.continuous_apply 2 _ k).sub continuous_const).abs continuous_const

private theorem initialFootprint_subset_closed (i : InitialCell l c) :
    initialFootprint i ⊆ closedInitialFootprint i :=
  fun _ h k => (h k).le

private theorem closedInitialFootprint_not_collar (hl : 0 < l)
    (i : InitialCell l c) {x : Ambient 2} (hx : x ∈ closedInitialFootprint i) :
    x ∉ initialCollar c := by
  rintro ⟨_,hNear⟩
  obtain ⟨k,hk⟩ := mem_iUnion.mp hNear
  have ⟨hi,hj⟩ := (mem_g26CellIndices.mp i.property) k
  have hA : c/l ≤ (i.val k:ℝ) := (Int.le_ceil (c/l)).trans (by exact_mod_cast hi)
  have hB : (i.val k:ℝ)+1 ≤ (1-c)/l := by
    have h' : i.val k+1 ≤ ⌊(1-c)/l⌋ := by unfold g26LastCell at hj; omega
    have hh : (i.val k:ℝ)+1 ≤ (⌊(1-c)/l⌋ : ℝ) := by exact_mod_cast h'
    exact hh.trans (Int.floor_le _)
  have hA' := (div_le_iff₀ hl).mp hA
  have hB' := (le_div_iff₀ hl).mp hB
  have hz := hx k
  change |x k - (-(1/2:ℝ)+((i.val k:ℝ)+1/2)*l)| ≤ l/2 at hz
  change 1/2-c < |x k| at hk
  have hAbs : |x k| ≤ 1/2-c := by
    rw [abs_le] at hz ⊢
    constructor <;> nlinarith
  exact hk.not_ge hAbs

private def initialMacrocellRimCut (i : InitialCell l c) (e : Fin 2 × Bool) :
    TerminalAffineCut 3 :=
  ⟨pyramidWallDirection e.1, pyramidWallOrigin (initialCenter i) l e.1 e.2,
    pyramidWallDirection_codim e.1⟩

private theorem initialArray_macrocell_rim
    (B : GeneratorBounds t) (hl : 0 < l) {r : ℝ}
    (hc : 0 < c) (hc₁ : c ≤ 1/4) (hr : 0 < r) (hrc : r ≤ c/16)
    (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool)
    (m : ℕ) (i : InitialCell l c) {z : Ambient 3}
    (hz : z ∈ frontier (initialArray B hl (tunableCollarWitness c r) σ flip m))
    (hClosed : dropLast z ∈ closedInitialFootprint i) (hOpen : dropLast z ∉ initialFootprint i) :
    ∃ e, z ∈ (initialMacrocellRimCut i e).points := by
  have hh := tunableInitialArray_closed_cell_thin B hl hc hc₁ hr hrc σ flip m i hz
    (closedInitialFootprint_not_collar hl i hClosed) hClosed
  have hNot : ¬ ∀ j, |dropLast z j-sweepLatticeCenter (g26LatticeOrigin 2) l i.val j| < l/2 :=
    hOpen
  obtain ⟨j,hj⟩ := not_forall.mp hNot
  have hEq := le_antisymm (hClosed j) (le_of_not_gt hj)
  have hCoord : |z j.castSucc - initialCenter i j.castSucc| = l/2 := by
    rw [initialCenter_coord]
    exact hEq
  have hGap : pyramidWallGap (initialCenter i) l j z = 0 := by
    rw [pyramidWallGap,hCoord,sub_self]
  have hHeight := (hh j).2
  rw [hGap,mul_zero] at hHeight
  have h0 : z (Fin.last 2) = initialCenter i (Fin.last 2) := by
    change |z (Fin.last 2) - initialCenter i (Fin.last 2)| ≤ 0 at hHeight
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hHeight (abs_nonneg _)))
  let e := decide (0 ≤ z j.castSucc - initialCenter i j.castSucc)
  refine ⟨(j,e),?_⟩
  change z ∈ pyramidWallEdge (initialCenter i) l j e
  rw [mem_pyramidWallEdge_iff]
  refine ⟨?_,h0⟩
  by_cases h : 0 ≤ z j.castSucc - initialCenter i j.castSucc
  · rw [abs_of_nonneg h] at hCoord
    simp only [e,decide_eq_true h,ite_true]
    linarith
  · rw [abs_of_nonpos (le_of_not_ge h)] at hCoord
    simp only [e,decide_eq_false h,Bool.false_eq_true,ite_false]
    linarith

/-- All nonflat points of the literal tunable high array are either on
a fixed collar or macrocell seam, or on an active native old chart cut.
The native recording center and its old octadic width are in the
actual placed macrocell coordinates. -/
theorem exists_initialArray_native_nonflat_recording (B : GeneratorBounds t) (hl : 0 < l)
    {r : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1/4) (hr : 0 < r) (hrc : r ≤ c/16)
    (hWitnessAffine : FiniteAffineSet (tunableCollarWitness c r))
    (σ : InitialCell l c → Equiv.Perm (Fin 2)) (flip : InitialCell l c → Fin 2 → Bool) :
    ∃ J₀ J : Type, ∃ _ : Fintype J₀, ∃ _ : Fintype J,
      ∃ fixed : J₀ → TerminalAffineCut 3, ∃ cut : J → TerminalAffineCut 3,
        ∀ m (z : Ambient 3), z ∈ initialRootAperture →
          z ∈ frontier (initialArray B hl (tunableCollarWitness c r) σ flip m) →
          (¬ HasFlatGerm (initialArray B hl (tunableCollarWitness c r) σ flip m) z) →
          (∃ j, z ∈ (fixed j).points) ∨
          ∃ (i : InitialCell l c) (w : List (HighLabel t)) (k : ℕ), k ≤ m ∧
            resetOctadicSide (k+1) < (motion B).siteWidth () w ∧
            (motion B).siteWidth () w ≤ resetOctadicSide k ∧
            dist z (initialPlacement hl i (σ i) (flip i) ((motion B).wordMap () w 0)) ≤
              5*l*resetOctadicSide k ∧
            ∃ j, z ∈ initialPlacement hl i (σ i) (flip i) ''
              ((nativeClippedMotion B).placedWord () (nativeClippedMotion_ratio_pos B) w '' (cut j).points) := by
  classical
  let W := tunableCollarWitness c r
  let F := initialArray B hl W σ flip
  have hUnif := tunableCollarWitness_uniform c r
  have hExt : HasExteriorCorkscrews W :=
    hasExteriorCorkscrews_of_twoSidedPhaseBalls (by norm_num : (0:ℝ) < 1/8) hUnif.corkscrews
  obtain ⟨s,T,hSig⟩ := hWitnessAffine.exists_terminalSignRealization
  obtain ⟨chart,_,_,_,hCover,hSide⟩ := exists_tiltedTerminal_atlas (by decide : 0 < 2)
    hSig hUnif.isOpen hExt (isOpen_rootDoublePyramid (0 : Ambient 3) 1 (1/4))
    (Metric.isBounded_ball.subset initialRootAperture_bounded)
  obtain ⟨J,hJ,cut,hNative⟩ := exists_native_widthCutoff_nonflat_recording B
  let J₀ := TerminalSeamIndex T ⊕ (InitialCell l c × (Fin 2 × Bool))
  let fixed : J₀ → TerminalAffineCut 3 := Sum.elim (terminalSeam T) (fun p => initialMacrocellRimCut p.1 p.2)
  refine ⟨J₀,J,Fintype.ofFinite J₀,hJ,fixed,cut,?_⟩
  intro m z hzR hz hNonflat
  by_cases hIn : ∃ i : InitialCell l c, dropLast z ∈ initialFootprint i
  · obtain ⟨i,hi⟩ := hIn
    let E := initialPlacement hl i (σ i) (flip i)
    let V := dropLast ⁻¹' initialFootprint i
    have hV : IsOpen V := (isOpen_sweepMicrocell _ _ _).preimage (continuous_dropLast 2)
    have hEq : F m ∩ V = (E '' (motion B).widthCutoff () m) ∩ V :=
      initialArray_inter_prism B hl
        (fun _ hz => (tunableCollarWitness_support_and_depth hc hc₁ hr hrc hz).1)
        σ flip m i
    have hzF : z ∈ frontier (E '' (motion B).widthCutoff () m) := by
      have he : frontier (F m) ∩ V = frontier (E '' (motion B).widthCutoff () m) ∩ V := by
        rw [← frontier_inter_open_inter hV,hEq,frontier_inter_open_inter hV]
      exact (he ▸ (show z ∈ frontier (F m) ∩ V from ⟨hz,hi⟩)).1
    obtain ⟨x,rfl⟩ := E.surjective z
    rw [← E.image_frontier] at hzF
    have hxF := E.injective.mem_set_image.mp hzF
    have hxFoot := (sweepPlaced_mem_microcell_iff _ hl i.val (σ i) (flip i) x).mp hi
    have hxR' := sweep_frontier_over_unitBase_in_root ((motion B).isOpen_widthCutoff () m)
      (show upperHalfSpace 2 ⊆ (motion B).widthCutoff () m from subset_union_left)
      (by norm_num : (0:ℝ) ≤ 1/10) (by norm_num : (1/10:ℝ) < 1/5)
      (fun x hx => wall_depth B x ((motion B).widthCutoff_subset_fluid () m hx)) ⟨hxFoot,hxF⟩
    have hxR : x ∈ resetDoublePyramid (sweepUnitBase 2) (1/5) := by
      apply (sweepUnitPyramid_mem_iff (by decide : 0 < 2) (by norm_num : (0:ℝ) < 1/5) x).mpr
      simpa [rootDoublePyramid,pyramidHeight,pyramidWallGap] using hxR'
    have hNo : ¬ HasFlatGerm ((motion B).widthCutoff () m) x := by
      intro hf
      have hp := hf.exitSimilarity_image (initialCenter i) hl (sweepSignedOrientation (σ i) (flip i))
      exact hNonflat (hp.of_local_agreement hV hi hEq)
    obtain ⟨w,k,hk,hLo,hHi,hNear,j,hj⟩ := hNative m x hxF hxR hNo
    refine Or.inr ⟨i,w,k,hk,hLo,hHi,?_,j,x,hj,rfl⟩
    change dist (exitSimilarity (initialCenter i) hl (sweepSignedOrientation (σ i) (flip i)) x)
      (exitSimilarity (initialCenter i) hl (sweepSignedOrientation (σ i) (flip i)) ((motion B).wordMap () w 0)) ≤ _
    rw [dist_exitSimilarity]
    linarith [mul_le_mul_of_nonneg_left hNear hl.le]
  · by_cases hClosure : ∃ i : InitialCell l c, dropLast z ∈ closedInitialFootprint i
    · obtain ⟨i,hi⟩ := hClosure
      obtain ⟨e,he⟩ := initialArray_macrocell_rim B hl hc hc₁ hr hrc σ flip m i hz hi
        (fun hij => hIn ⟨i,hij⟩)
      exact Or.inl ⟨.inr (i,e),he⟩
    · let U := (⋃ i : InitialCell l c, dropLast ⁻¹' closedInitialFootprint i)ᶜ
      have hU : IsOpen U := (isClosed_iUnion_of_finite (fun i =>
        (isClosed_closedInitialFootprint i).preimage (continuous_dropLast 2))).isOpen_compl
      have hzU : z ∈ U := fun hp => by
        obtain ⟨i,hi⟩ := mem_iUnion.mp hp
        exact hClosure ⟨i,hi⟩
      have hEq : F m ∩ U = W ∩ U := by
        ext y
        constructor
        · rintro ⟨hy,hyU⟩
          refine ⟨?_,hyU⟩
          by_contra hNot
          rcases hy with hyW | hyF
          · exact hNot hyW
          · obtain ⟨i,hi⟩ := mem_iUnion.mp hyF
            have hUp : y ∉ upperHalfSpace 2 := fun hp =>
              hNot (tunableCollarWitness_upper c r hr.le hp)
            have hFoot := (initialCut_support_and_depth B hl i (σ i) (flip i) m ⟨hi,hUp⟩).1
            exact hyU (mem_iUnion_of_mem i (initialFootprint_subset_closed i hFoot))
        · exact fun h => ⟨Or.inl h.1,h.2⟩
      have hzW : z ∈ frontier W := by
        have he : frontier (F m) ∩ U = frontier W ∩ U := by
          rw [← frontier_inter_open_inter hU,hEq,frontier_inter_open_inter hU]
        exact (he ▸ (show z ∈ frontier (F m) ∩ U from ⟨hz,hzU⟩)).1
      have hEdge : z ∈ ⋃ j, (terminalSeam T j).points := by
        by_contra hNo
        have hReg : z ∈ ⋃ i, (chart i).physicalPatch := hCover.symm ▸ ⟨⟨hzW,hzR⟩,hNo⟩
        obtain ⟨i,hi⟩ := mem_iUnion.mp hReg
        obtain ⟨V,hV,hPatch,hHalf⟩ := hSide i
        exact hNonflat ((hasFlatGerm_of_signed_chart hV hPatch hHalf hi).of_local_agreement hU hzU hEq)
      obtain ⟨j,hj⟩ := mem_iUnion.mp hEdge
      exact Or.inl ⟨.inl j,hj⟩

end

end ABG5.HighSeedReference
