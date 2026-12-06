module

public import ABG5.G26NativeCutAtlas
public import ABG5.G26NativeMiddleRecords
public import ABG5.G26PositiveBranchNonflat
public import ABG5.G26NativeOverlapRemoval

/-! Finite physical records in the open affine parts of the G26 sweep. -/

@[expose] public section

namespace ABG5

open Harmonic Metric Set

noncomputable section

/-- An overlap bound at twice the recording side gives an overlap bound
at every fixed enlarged radius on the very same physical centers. -/
theorem exists_native_overlap_enlargement {d : ℕ} {Index : ℕ → ℕ → Type*}
    [∀ m e, Finite (Index m e)] {s : ℕ → ℝ} (hs : ∀ e, 0 < s e)
    (center : ∀ m e, Index m e → Ambient d) (Q : ℕ)
    (hQ : ∀ m e x, ({i : Index m e | x ∈ ball (center m e i) (2*s e)} : Set _).ncard ≤ Q)
    {R : ℝ} (_hR : 0 < R) :
    ∃ Q' : ℕ, ∀ m e x, ({i : Index m e | x ∈ ball (center m e i) (2*(R*s e))} : Set _).ncard ≤ Q' := by
  classical
  have hSub : closedBall (0 : Ambient d) (2*R) ⊆ ⋃ y : Ambient d, ball y 1 :=
    fun y _ ↦ mem_iUnion.mpr ⟨y,mem_ball_self one_pos⟩
  obtain ⟨T,hT⟩ := (isCompact_closedBall (0 : Ambient d) (2*R)).elim_finite_subcover
    (fun y : Ambient d ↦ ball y 1) (fun _ ↦ isOpen_ball) hSub
  refine ⟨T.card*Q,fun m e x ↦ ?_⟩
  let A (y : Ambient d) := {i : Index m e | x+s e • y ∈ ball (center m e i) (2*s e)}
  have hBig : {i : Index m e | x ∈ ball (center m e i) (2*(R*s e))} ⊆ ⋃ y ∈ T, A y := by
    intro i hi
    let v := (s e)⁻¹ • (center m e i-x)
    have hv : v ∈ closedBall (0 : Ambient d) (2*R) := by
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hs e)),
        ← dist_eq_norm,inv_mul_eq_div,div_le_iff₀ (hs e),dist_comm]
      exact (mem_ball.mp hi).le.trans (by ring_nf; rfl)
    obtain ⟨y,hy,hvY⟩ := mem_iUnion₂.mp (hT hv)
    have hMove : center m e i-(x+s e • y) = s e • (v-y) := by
      rw [smul_sub,smul_smul,mul_inv_cancel₀ (hs e).ne',one_smul]
      abel
    refine mem_iUnion₂.mpr ⟨y,hy,?_⟩
    change dist (x+s e • y) (center m e i) < 2*s e
    rw [dist_comm,dist_eq_norm,hMove,norm_smul,Real.norm_eq_abs,abs_of_pos (hs e),← dist_eq_norm]
    have hvD : dist v y < 1 := mem_ball.mp hvY
    nlinarith [mul_lt_mul_of_pos_left hvD (hs e)]
  calc
    _ ≤ (⋃ y ∈ T, A y).ncard := Set.ncard_le_ncard hBig (Set.toFinite _)
    _ ≤ ∑ y ∈ T, (A y).ncard := T.set_ncard_biUnion_le A
    _ ≤ ∑ _y ∈ T, Q := Finset.sum_le_sum (fun y _ ↦ hQ m e (x+s e • y))
    _ = T.card*Q := by simp

theorem native_wordCenter_norm_le {n : ℕ} {X J : Type*} [TopologicalSpace X]
    (G : ResetMotion (n+1) X J) (u : X) (h : ∀ j, 0 < G.ratio u j)
    (hn : 0 < n) {b : ℝ} (hb : 0 < b)
    (hInside : ∀ j, G.placedWord u h [j] '' resetDoublePyramid (sweepUnitBase n) b ⊆
      resetDoublePyramid (sweepUnitBase n) b) (w : List J) :
    ‖G.wordMap u w 0‖ ≤ ((n:ℝ)+2)*(1+b) := by
  let P := resetDoublePyramid (sweepUnitBase n) b
  have h0 : (0 : Ambient (n+1)) ∈ P := by
    apply (sweepUnitPyramid_mem_iff hn hb 0).mpr
    intro i
    simp only [PiLp.zero_apply,abs_zero,sub_zero]
    positivity
  have hw : G.placedWord u h w 0 ∈ P := by
    induction w with
    | nil =>
        rw [ResetMotion.placedWord,G.wordSimilarity_apply]
        exact h0
    | cons j w ih =>
        change G.placedWord u h ([j]++w) 0 ∈ P
        rw [G.placedWord_append]
        exact hInside j (mem_image_of_mem _ ih)
  rw [ResetMotion.placedWord,G.wordSimilarity_apply] at hw
  have hIn := closedThinPyramid_subset_ball hn one_pos hb.le (unitResetDoublePyramid_subset_closedThin hb hw)
  simpa only [mem_ball,dist_zero_right,mul_one] using (mem_ball.mp hIn).le

theorem native_norm_horizontalLayer_le {d : ℕ} (t : ℝ) (z : Ambient d) :
    ‖horizontalLayer t z‖ ≤ ‖z‖+|t| := by
  have hSq : ‖horizontalLayer t z‖^2 = ‖z‖^2+|t|^2 := by
    rw [← dist_zero_right (horizontalLayer t z),EuclideanSpace.dist_sq_eq,Fin.sum_univ_castSucc,
      ← dist_zero_right z,EuclideanSpace.dist_sq_eq]
    simp [horizontalLayer,Fin.snoc_castSucc,Fin.snoc_last]
  nlinarith [norm_nonneg (horizontalLayer t z),norm_nonneg z,abs_nonneg t,
    mul_nonneg (norm_nonneg z) (abs_nonneg t)]

theorem native_capSwap_norm {n : ℕ} (z : Ambient (n+1+1)) :
    ‖g26NativeCapSwapIso n z‖ = ‖z‖ := by
  have h0 : g26NativeCapSwapIso n (0 : Ambient (n+1+1)) = 0 := by
    simp [g26NativeCapSwapIso]
  simpa only [h0,dist_zero_right] using (g26NativeCapSwapIso n).dist_eq z 0

/-- Transport the actual ordinary-patch records to the centered
last-vertical root, keeping their exact radius and overlap. -/
def G26NativeCutAtlas.of_ordinary {k : ℕ} {l : ℝ} (hl : 0 < l)
    (Index : ℕ → ℕ → Type) (hFin : ∀ m e, Fintype (Index m e))
    (center : ∀ m e, Index m e → Space (k+1))
    (cut : ∀ m e, Index m e → TerminalAffineCut (k+1+3))
    (C : ℝ) (hC : ∀ m e i, ‖center m e i‖ ≤ C)
    (Q : ℕ) (hQ : ∀ m e x,
      ({i : Index m e | x ∈ ball (center m e i) (2*terminalBlockSide l e)} : Set _).ncard ≤ Q) :
    G26NativeCutAtlas k l where
  Index := Index
  finite := hFin
  center m e i := g26NativeCapSwapIso (k+2) (center m e i)
  cut m e i := (cut m e i).isometricImage (g26NativeCapSwapIso (k+2))
  centerBound := C
  norm_center_le m e i := (native_capSwap_norm _).trans_le (hC m e i)
  overlap R hR := by
    let S := g26NativeCapSwapIso (k+2)
    let _ : ∀ m e, Fintype (Index m e) := hFin
    obtain ⟨Q',hQ'⟩ := exists_native_overlap_enlargement (terminalBlockSide_pos hl) center Q hQ hR
    refine ⟨Q',fun m e x ↦ ?_⟩
    have hSet : {i : Index m e | x ∈ ball (S (center m e i)) (2*(R*terminalBlockSide l e))} =
        {i : Index m e | S.symm x ∈ ball (center m e i) (2*(R*terminalBlockSide l e))} := by
      ext i
      change dist x (S (center m e i)) < _ ↔ dist (S.symm x) (center m e i) < _
      rw [← S.dist_eq (S.symm x) (center m e i),S.apply_symm_apply]
    change {i : Index m e | x ∈ ball (S (center m e i)) (2*(R*terminalBlockSide l e))}.ncard ≤ Q'
    rw [hSet]
    exact hQ' m e (S.symm x)

/-- The true native tip cut after an optional ramp reflection and the
literal last-vertical change of coordinates. -/
def g26TransportedRampTipCut (n : ℕ) (E : Ambient (n+1+1) ≃ᵢ Ambient (n+1+1))
    (tip : ℝ) : TerminalAffineCut (n+1+1) :=
  ((⟨pyramidWallDirection (Fin.last n), pyramidWallOrigin (horizontalLayer tip 0) 0 (Fin.last n) true,
    pyramidWallDirection_codim (Fin.last n)⟩ : TerminalAffineCut (n+1+1)).isometricImage E).isometricImage
      (g26NativeCapSwapIso n)

theorem g26TransportedRampTipCut_infDist (n : ℕ) (E : Ambient (n+1+1) ≃ᵢ Ambient (n+1+1))
    (tip : ℝ) (z : Ambient (n+1+1)) :
    infDist (g26NativeCapSwapIso n (E z)) (g26TransportedRampTipCut n E tip).points =
      infDist z (terminalCapTipPlane tip) := by
  rw [g26TransportedRampTipCut,TerminalAffineCut.points_isometricImage,
    TerminalAffineCut.points_isometricImage,Metric.infDist_image (g26NativeCapSwapIso n).isometry,
    Metric.infDist_image E.isometry]
  rfl

theorem g26TransportedRampTipCut_refl_points (n : ℕ) (tip : ℝ) :
    (g26TransportedRampTipCut n (IsometryEquiv.refl _) tip).points = (g26CenteredTipCut n tip).points := by
  rw [g26TransportedRampTipCut,g26CenteredTipCut,TerminalAffineCut.points_isometricImage,
    TerminalAffineCut.points_isometricImage,TerminalAffineCut.points_isometricImage]
  change g26NativeCapSwapIso n '' (id '' terminalCapTipPlane tip) = _
  rw [image_id]
  rfl

private theorem nativeRampReflection_eq_layer {d : ℕ} (z : Ambient (d+1)) :
    nativeRampReflection d z = horizontalLayer (-z (Fin.last d)) (dropLast z) := by
  have hSplit : horizontalLayer (z (Fin.last d)) (dropLast z) = z := by
    apply WithLp.ofLp_injective 2
    funext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [horizontalLayer,dropLast,Fin.snoc_castSucc]
  nth_rw 1 [← hSplit]
  exact nativeRampReflection_horizontalLayer _ _

theorem g26TransportedRampTipCut_reflect_points (n : ℕ) (tip : ℝ) :
    (g26TransportedRampTipCut n (nativeRampReflection (n+1)) (-tip)).points = (g26CenteredTipCut n tip).points := by
  rw [g26TransportedRampTipCut,g26CenteredTipCut,TerminalAffineCut.points_isometricImage,
    TerminalAffineCut.points_isometricImage,TerminalAffineCut.points_isometricImage]
  have hReflect : nativeRampReflection (n+1) '' terminalCapTipPlane (-tip) = terminalCapTipPlane tip := by
    ext x
    obtain ⟨v,rfl⟩ := (nativeRampReflection (n+1)).surjective x
    rw [(nativeRampReflection (n+1)).injective.mem_set_image,nativeRampReflection_eq_layer,
      terminalCapTipPlane,terminalCapTipPlane,mem_pyramidWallEdge_iff,mem_pyramidWallEdge_iff]
    simp [horizontalLayer,dropLast,Fin.snoc_castSucc,Fin.snoc_last,neg_eq_iff_eq_neg]
  change g26NativeCapSwapIso n '' (nativeRampReflection (n+1) '' terminalCapTipPlane (-tip)) =
    g26NativeCapSwapIso n '' terminalCapTipPlane tip
  rw [hReflect]

private theorem exists_native_ramp_band {l W tip y : ℝ} (hl : 0 < l) (hW : 0 < W)
    (hp : 0 < (y-tip)/(W*l)) (hp₁ : (y-tip)/(W*l) ≤ 1) :
    ∃ a, y ∈ terminalRampBand tip W l a := by
  have hLim : Filter.Tendsto resetOctadicSide Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨m,hm⟩ := (hLim.eventually_lt_const hp).exists
  obtain ⟨a,ha,_⟩ := exists_unique_activation_width_bin hm.le hp₁
  exact ⟨a,(mem_terminalRampBand_iff hl hW a).mpr ha.2⟩

private theorem nativeRamp_record_center_norm {n : ℕ} {X J : Type*} [TopologicalSpace X]
    {G : ResetMotion (n+1) X J} {u : X} {l c : ℝ} {m e : ℕ} {N : Fin (e+1) → ℕ}
    (q : G26NativeRampRecord G u l c m e N) (t : (Σ a, Fin (N a)) → ℝ) {tip W A D : ℝ}
    (hl : 0 < l) (hW : 0 < W) (hD : 0 ≤ D)
    (σ : g26CellIndices n l c → Equiv.Perm (Fin n)) (flip : g26CellIndices n l c → Fin n → Bool)
    (ht : t q.1.1 ∈ terminalRampBand tip W l (q.1.1.1 : ℕ))
    (hCell : ‖sweepPredecessorCenter (g26LatticeOrigin n) l q.1.2.1‖ ≤ A)
    (hWord : ‖G.wordMap u q.1.2.2 0‖ ≤ D) :
    ‖q.center t tip W σ flip‖ ≤ A+l*D+(|tip|+W*l) := by
  let p := (t q.1.1-tip)/(W*l)
  have hp' := (mem_terminalRampBand_iff hl hW _).mp ht
  have hp : 0 < p := (resetOctadicSide_pos _).trans hp'.1
  have hp₁ : p ≤ 1 := hp'.2.trans (pow_le_one₀ (by norm_num) (by norm_num))
  have hT : |t q.1.1| ≤ |tip|+W*l := by
    have hpEq : t q.1.1 = tip+(W*l)*p := by dsimp [p]; field_simp [hl.ne',hW.ne']; ring
    rw [hpEq]
    calc
      _ ≤ |tip|+|(W*l)*p| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg hW.le hl.le) hp.le)]
        exact add_le_add le_rfl (mul_le_of_le_one_right (mul_nonneg hW.le hl.le) hp₁)
  let v := sweepPredecessorCenter (g26LatticeOrigin n) l q.1.2.1 +
    (l*p) • sweepSignedOrientation (σ q.1.2.1) (flip q.1.2.1) (G.wordMap u q.1.2.2 0)
  change ‖horizontalLayer (t q.1.1) v‖ ≤ _
  have hv : ‖v‖ ≤ A+l*D := by
    refine (norm_add_le _ _).trans (add_le_add hCell ?_)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (mul_pos hl hp),LinearIsometryEquiv.norm_map]
    exact (mul_le_mul_of_nonneg_left hWord (mul_nonneg hl.le hp.le)).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hl.le hp₁) hD)
  exact (native_norm_horizontalLayer_le _ _).trans (add_le_add hv hT)

/-- A finite native ramp atlas with the actual early-cut or genuine
late-tip alternative. `E` is the identity on the rising ramp and the
transverse reflection on the falling ramp. -/
theorem exists_g26_open_ramp_cut_atlas {k : ℕ} {X J Edge : Type} [TopologicalSpace X] [Fintype Edge]
    (G : ResetMotion (k+3) X J) (u : X) (h : ∀ j, 0 < G.ratio u j)
    (hq : G.contraction ≤ 1/8) {bP : ℝ} (hbP : 0 < bP)
    (hPiece : G.piece u [] ⊆ resetDoublePyramid (sweepUnitBase (k+2)) bP)
    (hInside : ∀ j, G.placedWord u h [j] '' resetDoublePyramid (sweepUnitBase (k+2)) bP ⊆
      resetDoublePyramid (sweepUnitBase (k+2)) bP)
    (hDis : Pairwise fun j j' ↦ Disjoint (G.placedWord u h [j] '' resetDoublePyramid (sweepUnitBase (k+2)) bP)
      (G.placedWord u h [j'] '' resetDoublePyramid (sweepUnitBase (k+2)) bP))
    (hFlat : ∀ j z, z ∈ resetDoublePyramid (sweepUnitBase (k+2)) bP →
      (G.placedWord u h [j] z ∈ G.base ∪ G.piece u [] ↔ z ∈ G.base))
    {tip W l : ℝ} (hl : 0 < l) (hW : (8:ℝ)/7 ≤ W) (c : ℝ)
    (σ : g26CellIndices (k+2) l c → Equiv.Perm (Fin (k+2)))
    (flip : g26CellIndices (k+2) l c → Fin (k+2) → Bool)
    (oldCut : Edge → TerminalAffineCut (k+3))
    (E : Space (k+1) ≃ᵢ Space (k+1)) (hE : E 0 = 0)
    {D H : ℝ} (hD : 0 ≤ D) (hH : 0 ≤ H) :
    let R := ((k+2:ℕ):ℝ)+2
    let Rc := R*(1+bP)
    ∃ A : G26NativeCutAtlas k l,
      ∀ m j a (i : g26CellIndices (k+2) l c) (w : List J) (edge : Edge) {y : ℝ} {v : Ambient (k+3)},
        resetOctadicSide m ≤ G.siteWidth u w →
        a ≤ m → resetOctadicSide (a+1) < G.siteWidth u w → G.siteWidth u w ≤ resetOctadicSide a →
        v ∈ ((oldCut edge).placedWordImage G u h w).points →
        dist v (G.wordMap u w 0) ≤ D*G.siteWidth u w →
        |v (Fin.last (k+2))| ≤ H →
        0 < (y-tip)/(W*l) → (y-tip)/(W*l) ≤ 1 →
        let z := g26NativeCapSwapIso (k+2) (E (horizontalLayer y
          (sweepPredecessorCenter (g26LatticeOrigin (k+2)) l i +
            (l*((y-tip)/(W*l))) • sweepSignedOrientation (σ i) (flip i) v)))
        (∃ e ≤ m+j/2, ∃ q : A.Index m e, z ∈ (A.cut m e q).points ∧
          z ∈ ball (A.center m e q) ((D+(1+Rc/W)/2+1)*terminalBlockSide l e)) ∨
        infDist z (g26TransportedRampTipCut (k+2) E tip).points ≤ (H+W)*terminalBlockSide l (j/2) := by
  intro R Rc
  classical
  have hn : 0 < k+2 := by omega
  have hW' : 0 < W := by linarith
  have hRc : 0 ≤ Rc := by dsimp [Rc,R]; positivity
  obtain ⟨Q,hData⟩ := exists_g26_native_ramp_record_overlap (Edge := Edge)
    G u h hn hq hbP hPiece hInside hDis hFlat (tip := tip) hl hW c (R := 2) zero_le_two σ flip
  choose N t hCover hIn hOverlap using hData
  obtain ⟨C,hC,hCell⟩ := (Set.finite_range
    (fun i : g26CellIndices (k+2) l c ↦ sweepPredecessorCenter (g26LatticeOrigin (k+2)) l i)).isBounded.exists_pos_norm_le
  let J (m e : ℕ) := G26NativeRampRecord G u l c m e (N e) × Edge
  let center (m e : ℕ) (q : J m e) := q.1.center (t e) tip W σ flip
  let cut (m e : ℕ) (q : J m e) := q.1.cut ((oldCut q.2).placedWordImage G u h q.1.1.2.2) tip W σ flip
  have hNorm (m e : ℕ) (q : J m e) : ‖E (center m e q)‖ ≤ C+l*Rc+(|tip|+W*l) := by
    have hf := nativeRamp_record_center_norm q.1 (t e) hl hW' hRc σ flip
      (hIn e q.1.1.1) (hCell _ (Set.mem_range_self q.1.1.2.1))
      (native_wordCenter_norm_le G u h hn hbP hInside q.1.1.2.2)
    have he := E.dist_eq (center m e q) 0
    rw [hE,dist_zero_right,dist_zero_right] at he
    exact he.trans_le hf
  have hOvl (m e : ℕ) (x : Space (k+1)) :
      {q : J m e | x ∈ ball (E (center m e q)) (2*terminalBlockSide l e)}.ncard ≤ Q*Fintype.card Edge := by
    have hSet : {q : J m e | x ∈ ball (E (center m e q)) (2*terminalBlockSide l e)} =
        {q : J m e | E.symm x ∈ ball (center m e q) (2*terminalBlockSide l e)} := by
      ext q
      change dist x (E (center m e q)) < _ ↔ dist (E.symm x) (center m e q) < _
      rw [← E.dist_eq (E.symm x) (center m e q),E.apply_symm_apply]
    rw [hSet]
    exact hOverlap e m (E.symm x)
  let A := G26NativeCutAtlas.of_ordinary hl J (fun m e ↦ Fintype.ofFinite (J m e))
    (fun m e q ↦ E (center m e q)) (fun m e q ↦ (cut m e q).isometricImage E) _ hNorm _ hOvl
  refine ⟨A,?_⟩
  intro m j a i w edge y v hRet hAm hBin₁ hBin₂ hv hDist hHeight hp hp₁ z
  obtain ⟨age,hBand⟩ := exists_native_ramp_band hl hW' hp hp₁
  let e := age+a
  by_cases hEarly : e ≤ m+j/2
  · left
    let a' : Fin (e+1) := ⟨age,by dsimp [e]; omega⟩
    obtain ⟨seg,hSeg⟩ := hCover e a' y hBand
    have haEq : e-(a':ℕ) = a := by dsimp [e,a']; omega
    let q : G26NativeRampRecord G u l c m e (N e) := ⟨(⟨a',seg⟩,i,w),hRet,haEq.symm ▸ hBin₁,haEq.symm ▸ hBin₂⟩
    let q' : J m e := (q,edge)
    have hCut := q.mem_cut ((oldCut edge).placedWordImage G u h w) hl hW' σ flip y hv (tip := tip)
    have hBall := q.mem_recording_ball (t e) hl hW' hD hRc σ flip hBand hSeg
      (native_wordCenter_norm_le G u h hn hbP hInside w) hDist
    refine ⟨e,hEarly,q',?_,?_⟩
    · change z ∈ ((cut m e q').isometricImage E |>.isometricImage (g26NativeCapSwapIso (k+2))).points
      rw [TerminalAffineCut.points_isometricImage,TerminalAffineCut.points_isometricImage]
      exact mem_image_of_mem _ (mem_image_of_mem _ hCut)
    · change z ∈ ball (g26NativeCapSwapIso (k+2) (E (center m e q'))) _
      rw [mem_ball,(g26NativeCapSwapIso (k+2)).dist_eq,E.dist_eq]
      exact mem_ball.mp hBall
  · right
    have hv' : |(sweepSignedOrientation (σ i) (flip i) v) (Fin.last (k+2))| ≤ H := by
      simpa only [sweepSignedOrientation_height] using hHeight
    have hf := fine_ramp_cut_near_tip hl hW' hH hAm (lt_of_not_ge hEarly)
      (show (sweepPredecessorCenter (g26LatticeOrigin (k+2)) l i) (Fin.last (k+2)) = 0 from horizontalLayer_height _ _)
      hv' hp.le ((mem_terminalRampBand_iff hl hW' _).mp hBand).2
    change infDist (g26NativeCapSwapIso (k+2) (E _)) _ ≤ _
    rw [g26TransportedRampTipCut_infDist]
    exact hf

/-- The middle branch uses age zero, so every genuine native seam there
is recorded at its retained old width bin, with no fine-tip case. -/
theorem exists_g26_open_middle_cut_atlas {k : ℕ} {X J Edge : Type} [TopologicalSpace X] [Fintype Edge]
    (G : ResetMotion (k+3) X J) (u : X) (h : ∀ j, 0 < G.ratio u j)
    (hq : G.contraction ≤ 1/8) {bP : ℝ} (hbP : 0 < bP)
    (hPiece : G.piece u [] ⊆ resetDoublePyramid (sweepUnitBase (k+2)) bP)
    (hInside : ∀ j, G.placedWord u h [j] '' resetDoublePyramid (sweepUnitBase (k+2)) bP ⊆
      resetDoublePyramid (sweepUnitBase (k+2)) bP)
    (hDis : Pairwise fun j j' ↦ Disjoint (G.placedWord u h [j] '' resetDoublePyramid (sweepUnitBase (k+2)) bP)
      (G.placedWord u h [j'] '' resetDoublePyramid (sweepUnitBase (k+2)) bP))
    (hFlat : ∀ j z, z ∈ resetDoublePyramid (sweepUnitBase (k+2)) bP →
      (G.placedWord u h [j] z ∈ G.base ∪ G.piece u [] ↔ z ∈ G.base))
    {lo hi l : ℝ} (hl : 0 < l) (hLength : l ≤ hi-lo) (c : ℝ)
    (σ : g26CellIndices (k+2) l c → Equiv.Perm (Fin (k+2)))
    (flip : g26CellIndices (k+2) l c → Fin (k+2) → Bool)
    (oldCut : Edge → TerminalAffineCut (k+3)) {D : ℝ} (hD : 0 ≤ D) :
    ∃ A : G26NativeCutAtlas k l,
      ∀ m a (i : g26CellIndices (k+2) l c) (w : List J) (edge : Edge) {y : ℝ} {v : Ambient (k+3)},
        resetOctadicSide m ≤ G.siteWidth u w →
        resetOctadicSide (a+1) < G.siteWidth u w → G.siteWidth u w ≤ resetOctadicSide a →
        v ∈ ((oldCut edge).placedWordImage G u h w).points →
        dist v (G.wordMap u w 0) ≤ D*G.siteWidth u w →
        y ∈ Ioc lo hi →
        let z := g26NativeCapSwapIso (k+2) (horizontalLayer y
          (sweepPredecessorCenter (g26LatticeOrigin (k+2)) l i + l • sweepSignedOrientation (σ i) (flip i) v))
        ∃ q : A.Index m a, z ∈ (A.cut m a q).points ∧
          z ∈ ball (A.center m a q) ((D+1)*terminalBlockSide l a) := by
  classical
  have hn : 0 < k+2 := by omega
  let Rc := (((k+2:ℕ):ℝ)+2)*(1+bP)
  obtain ⟨Q,hData⟩ := exists_g26_native_middle_record_overlap (Edge := Edge)
    G u h hn hq hbP hPiece hInside hDis hFlat hl hLength c (R := 2) zero_le_two σ flip
  choose N t hCover hIn hOverlap using hData
  obtain ⟨C,hC,hCell⟩ := (Set.finite_range
    (fun i : g26CellIndices (k+2) l c ↦ sweepPredecessorCenter (g26LatticeOrigin (k+2)) l i)).isBounded.exists_pos_norm_le
  let J (m e : ℕ) := G26NativeMiddleRecord G u l c m e (N e) × Edge
  let center (m e : ℕ) (q : J m e) := q.1.center (t e) σ flip
  let cut (m e : ℕ) (q : J m e) := q.1.cut ((oldCut q.2).placedWordImage G u h q.1.1.2.2) σ flip
  have hNorm (m e : ℕ) (q : J m e) : ‖center m e q‖ ≤ C+l*Rc+max |lo| |hi| := by
    let i := q.1.1.2.1
    let w := q.1.1.2.2
    let y := t e q.1.1.1
    let v := sweepPredecessorCenter (g26LatticeOrigin (k+2)) l i +
      l • sweepSignedOrientation (σ i) (flip i) (G.wordMap u w 0)
    have hy : y ∈ Ioo lo hi := hIn e q.1.1.1
    have hyAbs : |y| ≤ max |lo| |hi| := by
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le lo,le_max_left |lo| |hi|,hy.1],
        hy.2.le.trans ((le_abs_self hi).trans (le_max_right _ _))⟩
    have hv : ‖v‖ ≤ C+l*Rc := by
      refine (norm_add_le _ _).trans (add_le_add (hCell _ (Set.mem_range_self i)) ?_)
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hl,LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_left (native_wordCenter_norm_le G u h hn hbP hInside w) hl.le
    exact (native_norm_horizontalLayer_le y v).trans (add_le_add hv hyAbs)
  let A := G26NativeCutAtlas.of_ordinary hl J (fun m e ↦ Fintype.ofFinite (J m e)) center cut _ hNorm
    (Q*Fintype.card Edge) (fun m e x ↦ hOverlap e m x)
  refine ⟨A,?_⟩
  intro m a i w edge y v hRet hBin₁ hBin₂ hv hDist hy z
  obtain ⟨seg,hSeg⟩ := hCover a y hy
  let q : G26NativeMiddleRecord G u l c m a (N a) := ⟨(seg,i,w),hRet,hBin₁,hBin₂⟩
  let q' : J m a := (q,edge)
  have h := q.mem_record ((oldCut edge).placedWordImage G u h w) (t a) hl hD σ flip hSeg hv hDist
  refine ⟨q',?_,?_⟩
  · change z ∈ ((cut m a q').isometricImage (g26NativeCapSwapIso (k+2))).points
    rw [TerminalAffineCut.points_isometricImage]
    exact mem_image_of_mem _ h.1
  · change z ∈ ball (g26NativeCapSwapIso (k+2) (center m a q')) _
    rw [mem_ball,(g26NativeCapSwapIso (k+2)).dist_eq]
    exact mem_ball.mp h.2

end

end ABG5
