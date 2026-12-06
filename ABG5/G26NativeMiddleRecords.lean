module

public import ABG5.G26NativeSweepCuts

/-! Actual native seam recordings on the plateau of the swept cap. -/

@[expose] public section

namespace ABG5

open Harmonic Metric Set

noncomputable section

/-- A plateau interval at least as long as the pitch can use the
age-zero transverse mesh at every effective recording level. -/
theorem exists_g26_middle_midpoints {l lo hi : ℝ} (hl : 0 < l) (hLength : l ≤ hi-lo) (e : ℕ) :
    ∃ (N : ℕ) (t : Fin N → ℝ),
      (∀ y ∈ Ioc lo hi, ∃ j, |y-t j| ≤ terminalBlockSide l e/2) ∧
      (∀ j, t j ∈ Ioo lo hi) ∧
      ∀ i j, i ≠ j → terminalBlockSide l e/2 ≤ |t i-t j| := by
  let W := (8:ℝ)/7*((hi-lo)/l)
  let tip := lo-W*l/8
  have hRatio : 1 ≤ (hi-lo)/l := (le_div_iff₀ hl).mpr (by simpa using hLength)
  have hW : (8:ℝ)/7 ≤ W := le_mul_of_one_le_right (by norm_num) hRatio
  have hLeft : tip+W*terminalBlockSide l (0+1) = lo := by
    simp [tip,terminalBlockSide,resetOctadicSide]
    ring
  have hRight : tip+W*terminalBlockSide l 0 = hi := by
    simp [tip,W,terminalBlockSide,resetOctadicSide]
    field_simp [hl.ne']
    ring
  obtain ⟨N,s,_,hsLower,hsUpper,hEnd,hCover,hSep⟩ :=
    exists_terminalRampBand_midpoints (tip := tip) hl hW 0 e
  let t (j : Fin N) := lo+((j:ℝ)+1/2)*s
  have hs : 0 < s := (half_pos (terminalBlockSide_pos hl (0+e))).trans_le hsLower
  change tip+W*terminalBlockSide l (0+1)+(N:ℝ)*s = tip+W*terminalBlockSide l 0 at hEnd
  rw [hLeft,hRight] at hEnd
  refine ⟨N,t,?_,?_,?_⟩
  · intro y hy
    have hy' : y ∈ terminalRampBand tip W l 0 := by
      change y ∈ Ioc (tip+W*terminalBlockSide l (0+1)) (tip+W*terminalBlockSide l 0)
      rwa [hLeft,hRight]
    obtain ⟨j,hj⟩ := hCover y hy'
    change |y-(tip+W*terminalBlockSide l (0+1)+((j:ℝ)+1/2)*s)| ≤ s/2 at hj
    rw [hLeft] at hj
    refine ⟨j,hj.trans ?_⟩
    simpa only [Nat.zero_add] using (div_le_div_of_nonneg_right hsUpper (by norm_num : (0:ℝ) ≤ 2))
  · intro j
    have hJ : (j:ℝ)+1 ≤ N := by exact_mod_cast j.isLt
    have hPos : 0 < (j:ℝ)+1/2 := by positivity
    have hLt : (j:ℝ)+1/2 < N := by linarith
    exact ⟨lt_add_of_pos_right lo (mul_pos hPos hs), by
      change lo+((j:ℝ)+1/2)*s < hi
      rw [← hEnd]
      linarith only [mul_lt_mul_of_pos_right hLt hs]⟩
  · intro i j hij
    have h := hSep i j hij
    change terminalBlockSide l (0+e)/2 ≤
      |(tip+W*terminalBlockSide l (0+1)+((i:ℝ)+1/2)*s)-
        (tip+W*terminalBlockSide l (0+1)+((j:ℝ)+1/2)*s)| at h
    rwa [hLeft,Nat.zero_add] at h

/-- The plateau has only age zero in the transverse coordinate. Its
old word lies in the width bin of the effective recording level. -/
def G26NativeMiddleRecord {n : ℕ} {X J : Type*} [TopologicalSpace X]
    (G : ResetMotion (n+1) X J) (u : X) (l c : ℝ) (m e N : ℕ) :=
  {q : Fin N × (g26CellIndices n l c) × List J //
    resetOctadicSide m ≤ G.siteWidth u q.2.2 ∧
      resetOctadicSide (e+1) < G.siteWidth u q.2.2 ∧ G.siteWidth u q.2.2 ≤ resetOctadicSide e}

instance {n : ℕ} {X J : Type*} [TopologicalSpace X]
    (G : ResetMotion (n+1) X J) (u : X) (l c : ℝ) (m e N : ℕ) :
    Finite (G26NativeMiddleRecord G u l c m e N) := by
  let A := {v : List J | resetOctadicSide m ≤ G.siteWidth u v}
  have hA : A.Finite := G.finite_widthCutoff_words u m
  let _ : Finite A := hA.to_subtype
  let f (q : G26NativeMiddleRecord G u l c m e N) :
      Fin N × (g26CellIndices n l c) × A := ⟨q.1.1,q.1.2.1,⟨q.1.2.2,q.2.1⟩⟩
  refine Finite.of_injective f fun p q h ↦ Subtype.ext ?_
  have hSeg := congrArg Prod.fst h
  have hCell := congrArg (fun t ↦ t.2.1) h
  have hWord := congrArg (fun t ↦ (t.2.2 : List J)) h
  exact Prod.ext hSeg (Prod.ext hCell hWord)

/-- Literal center of a plateau record at its corresponding midpoint. -/
def G26NativeMiddleRecord.center {n : ℕ} {X J : Type*} [TopologicalSpace X]
    {G : ResetMotion (n+1) X J} {u : X} {l c : ℝ} {m e N : ℕ}
    (t : Fin N → ℝ)
    (σ : g26CellIndices n l c → Equiv.Perm (Fin n)) (flip : g26CellIndices n l c → Fin n → Bool)
    (q : G26NativeMiddleRecord G u l c m e N) : Ambient (n+1+1) :=
  let j := q.1.2.1
  horizontalLayer (t q.1.1) (sweepPredecessorCenter (g26LatticeOrigin n) l j +
    l • sweepSignedOrientation (σ j) (flip j) (G.wordMap u q.1.2.2 0))

/-- The actual tilted plateau records have uniform levelwise overlap,
again multiplied only by the fixed number of native edge types. -/
theorem exists_g26_native_middle_record_overlap {n : ℕ} {X J Edge : Type*} [TopologicalSpace X] [Fintype Edge]
    (G : ResetMotion (n+1) X J) (u : X) (h : ∀ j, 0 < G.ratio u j)
    (hn : 0 < n) (hq : G.contraction ≤ 1/8) {bP : ℝ} (hbP : 0 < bP)
    (hPiece : G.piece u [] ⊆ resetDoublePyramid (sweepUnitBase n) bP)
    (hInside : ∀ j, G.placedWord u h [j] '' resetDoublePyramid (sweepUnitBase n) bP ⊆
      resetDoublePyramid (sweepUnitBase n) bP)
    (hDis : Pairwise fun j k ↦ Disjoint (G.placedWord u h [j] '' resetDoublePyramid (sweepUnitBase n) bP)
      (G.placedWord u h [k] '' resetDoublePyramid (sweepUnitBase n) bP))
    (hFlat : ∀ j z, z ∈ resetDoublePyramid (sweepUnitBase n) bP →
      (G.placedWord u h [j] z ∈ G.base ∪ G.piece u [] ↔ z ∈ G.base))
    {l lo hi : ℝ} (hl : 0 < l) (hLength : l ≤ hi-lo) (c : ℝ) {R : ℝ} (hR : 0 ≤ R)
    (σ : g26CellIndices n l c → Equiv.Perm (Fin n)) (flip : g26CellIndices n l c → Fin n → Bool) :
    ∃ Q : ℕ, ∀ e, ∃ (N : ℕ) (t : Fin N → ℝ),
      (∀ y ∈ Ioc lo hi, ∃ j, |y-t j| ≤ terminalBlockSide l e/2) ∧
      (∀ j, t j ∈ Ioo lo hi) ∧
      ∀ m x, ({q : G26NativeMiddleRecord G u l c m e N × Edge |
        x ∈ ball (q.1.center t σ flip) (R*terminalBlockSide l e)} : Set _).ncard ≤
        Q*Fintype.card Edge := by
  let δ := min 1 bP/4/64
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let δ' := min δ (1/2)
  have hδ' : 0 < δ' := lt_min hδ (by norm_num)
  obtain ⟨Q,hOvl⟩ := exists_recording_ball_overlap_bound (n+1+1) hδ' hR
  refine ⟨Q,fun e ↦ ?_⟩
  obtain ⟨N,t,hCover,hIn,hSep⟩ := exists_g26_middle_midpoints hl hLength e
  refine ⟨N,t,hCover,hIn,fun m ↦ ?_⟩
  let F := G26NativeMiddleRecord G u l c m e N
  let _ : Fintype F := Fintype.ofFinite F
  let index (q : F) := q.1.1
  let oldCenter (q : F) := dropLast (q.center t σ flip)
  have hs := terminalBlockSide_pos hl e
  have hTrans (i j : Fin N) (hne : i ≠ j) : δ'*terminalBlockSide l e ≤ |t i-t j| := by
    have h := mul_le_mul_of_nonneg_right (min_le_right δ (1/2)) hs.le
    rw [one_div_mul_eq_div] at h
    exact h.trans (hSep i j hne)
  have hBase (i j : F) (hne : i ≠ j) (hSame : index i = index j) :
      δ'*terminalBlockSide l e ≤ dist (oldCenter i) (oldCenter j) := by
    apply (mul_le_mul_of_nonneg_right (min_le_left δ (1/2)) hs.le).trans
    have hPair : i.1.2 ≠ j.1.2 := fun h ↦ hne (Subtype.ext (Prod.ext hSame h))
    have hh := g26_actual_slice_word_centers_separated G u h hn hq hbP hPiece hInside hDis hFlat
      hl (by norm_num : (0:ℝ)<1) le_rfl (a := 0)
      (by norm_num [resetOctadicSide]) c σ flip i.1.2.1 j.1.2.1 i.1.2.2 j.1.2.2 i.2.2 j.2.2 hPair
    have hDrop (q : F) : oldCenter q = sweepPredecessorCenter (g26LatticeOrigin n) l q.1.2.1 +
        l • sweepSignedOrientation (σ q.1.2.1) (flip q.1.2.1) (G.wordMap u q.1.2.2 0) :=
      dropLast_horizontalLayer _ _
    rw [hDrop,hDrop]
    simpa only [Nat.zero_add,exitSimilarity_apply,mul_one] using hh
  have hCenter (q : F) : horizontalLayer (t (index q)) (oldCenter q) = q.center t σ flip := by
    unfold oldCenter G26NativeMiddleRecord.center
    rw [show dropLast (horizontalLayer (t (index q)) _) = _ from dropLast_horizontalLayer _ _]
  have hBound (x : Ambient (n+1+1)) :
      ({q : F | x ∈ ball (q.center t σ flip) (R*terminalBlockSide l e)} : Set F).ncard ≤ Q := by
    simpa only [hCenter] using hOvl (fun q ↦ horizontalLayer (t (index q)) (oldCenter q)) hs
      (swept_recording_centers_separated index t oldCenter hTrans hBase) x
  exact recording_overlap_with_edge_types (fun q : F ↦ q.center t σ flip) _ Q hBound

/-- The actual constant-amplitude extension of a native seam. -/
def G26NativeMiddleRecord.cut {n : ℕ} {X J : Type*} [TopologicalSpace X]
    {G : ResetMotion (n+1) X J} {u : X} {l c : ℝ} {m e N : ℕ}
    (q : G26NativeMiddleRecord G u l c m e N) (C : TerminalAffineCut (n+1))
    (σ : g26CellIndices n l c → Equiv.Perm (Fin n)) (flip : g26CellIndices n l c → Fin n → Bool) :
    TerminalAffineCut (n+1+1) :=
  let j := q.1.2.1
  let Q := sweepSignedOrientation (σ j) (flip j)
  (C.map Q.toLinearEquiv 0).affineSweep (sweepPredecessorCenter (g26LatticeOrigin n) l j) 0 l

private theorem nativeMiddle_dist_le {d : ℕ} (y t : ℝ) (v w : Ambient d) :
    dist (horizontalLayer y v) (horizontalLayer t w) ≤ dist v w+|y-t| := by
  have hSq : dist (horizontalLayer y v) (horizontalLayer t w)^2 = dist v w^2 + |y-t|^2 := by
    rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_castSucc,EuclideanSpace.dist_sq_eq]
    simp [horizontalLayer,Fin.snoc_castSucc,Fin.snoc_last,Real.dist_eq]
  nlinarith [dist_nonneg (x := horizontalLayer y v) (y := horizontalLayer t w),
    dist_nonneg (x := v) (y := w),abs_nonneg (y-t),
    mul_nonneg (dist_nonneg (x := v) (y := w)) (abs_nonneg (y-t))]

/-- On the plateau, a true native seam point lies on its actual
codimension-two cut and within the ball of its chosen segment. -/
theorem G26NativeMiddleRecord.mem_record {n : ℕ} {X J : Type*} [TopologicalSpace X]
    {G : ResetMotion (n+1) X J} {u : X} {l c : ℝ} {m e N : ℕ}
    (q : G26NativeMiddleRecord G u l c m e N) (C : TerminalAffineCut (n+1))
    (t : Fin N → ℝ) (hl : 0 < l) {D : ℝ} (hD : 0 ≤ D)
    (σ : g26CellIndices n l c → Equiv.Perm (Fin n)) (flip : g26CellIndices n l c → Fin n → Bool)
    {y : ℝ} (ht : |y-t q.1.1| ≤ terminalBlockSide l e/2)
    {v : Ambient (n+1)} (hv : v ∈ C.points)
    (hDist : dist v (G.wordMap u q.1.2.2 0) ≤ D*G.siteWidth u q.1.2.2) :
    let j := q.1.2.1
    horizontalLayer y (sweepPredecessorCenter (g26LatticeOrigin n) l j +
      l • sweepSignedOrientation (σ j) (flip j) v) ∈
      (q.cut C σ flip).points ∩ ball (q.center t σ flip) ((D+1)*terminalBlockSide l e) := by
  intro j
  let Q := sweepSignedOrientation (σ j) (flip j)
  let A := sweepPredecessorCenter (g26LatticeOrigin n) l j
  refine ⟨?_,?_⟩
  · have hv' : Q v ∈ (C.map Q.toLinearEquiv 0).points := by
      rw [TerminalAffineCut.points_map]
      exact ⟨v,hv,by simp only [zero_add,LinearIsometryEquiv.coe_toLinearEquiv]⟩
    have hCut := (C.map Q.toLinearEquiv 0).mem_affineSweep A 0 l y hv'
    change horizontalLayer y (A+l • Q v) ∈ ((C.map Q.toLinearEquiv 0).affineSweep A 0 l).points
    simpa only [zero_mul,zero_add] using hCut
  · let w := G.wordMap u q.1.2.2 0
    have hD' : dist v w ≤ D*resetOctadicSide e :=
      hDist.trans (mul_le_mul_of_nonneg_left q.2.2.2 hD)
    have hScale : dist (A+l • Q v) (A+l • Q w) = l*dist v w := by
      rw [dist_add_left,dist_smul₀,Real.norm_of_nonneg hl.le,Q.dist_map]
    apply mem_ball.mpr
    change dist (horizontalLayer y (A+l • Q v)) (horizontalLayer (t q.1.1) (A+l • Q w)) < _
    calc
      _ ≤ dist (A+l • Q v) (A+l • Q w)+|y-t q.1.1| := nativeMiddle_dist_le ..
      _ ≤ l*(D*resetOctadicSide e)+terminalBlockSide l e/2 := by
        rw [hScale]
        exact add_le_add (mul_le_mul_of_nonneg_left hD' hl.le) ht
      _ < (D+1)*terminalBlockSide l e := by
        have hSide := terminalBlockSide_pos hl e
        rw [terminalBlockSide] at hSide ⊢
        nlinarith

end

end ABG5
