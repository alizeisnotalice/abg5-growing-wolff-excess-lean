module

public import ABG5.G26ActualSweepFrontier
public import ABG5.G26NativeMiddleRecords
public import ABG5.G26NativeOldAtlas
public import ABG5.G26SweptPatchFrontier

/-! Native facet records at the two unit-amplitude junctions of the actual G26 cap. -/

@[expose] public section

namespace ABG5

open Harmonic Metric Set

noncomputable section

/-- `false` is the rising/plateau junction and `true` is the plateau/falling junction. -/
def g26JunctionHeight (side : Bool) (lo hi width : ℝ) : ℝ :=
  if side then hi-width else lo+width

theorem capAmplitude_g26JunctionHeight {lo hi width : ℝ} (hw : 0 < width)
    (hm : lo+width ≤ hi-width) (side : Bool) :
    capAmplitude lo hi width (g26JunctionHeight side lo hi width) = 1 := by
  cases side <;> apply capAmplitude_eq_one_of_middle hw <;> simp [g26JunctionHeight] <;> linarith

/-- One fixed junction height uses the old-word level alone and no transverse subdivision. -/
abbrev G26NativeJunctionRecord {n : ℕ} {X J : Type*} [TopologicalSpace X]
    (G : ResetMotion (n+1) X J) (u : X) (l c : ℝ) (m e : ℕ) :=
  G26NativeMiddleRecord G u l c m e 1

private theorem junction_dist_same_height {d : ℕ} (y : ℝ) (v w : Ambient d) :
    dist (horizontalLayer y v) (horizontalLayer y w) = dist v w := by
  rw [EuclideanSpace.dist_eq,EuclideanSpace.dist_eq,Fin.sum_univ_castSucc]
  simp [horizontalLayer,Fin.snoc_castSucc,Fin.snoc_last]

/-- Use the actual transported predecessor word center, at the exact junction height. -/
def G26NativeJunctionRecord.junctionCenter {n : ℕ} {X J : Type*} [TopologicalSpace X]
    {G : ResetMotion (n+1) X J} {u : X} {l c : ℝ} {m e : ℕ}
    (q : G26NativeJunctionRecord G u l c m e) (y : ℝ)
    (σ : g26CellIndices n l c → Equiv.Perm (Fin n)) (flip : g26CellIndices n l c → Fin n → Bool) :
    Ambient (n+1+1) := G26NativeMiddleRecord.center (fun _ ↦ y) σ flip q

def junctionLinear {d : ℕ} (L : Ambient d ≃ₗ[ℝ] Ambient d) :
    Ambient (d+1) ≃ₗ[ℝ] Ambient (d+1) :=
  (splitLinear d).trans ((L.prodCongr (LinearEquiv.refl ℝ ℝ)).trans (splitLinear d).symm)

private theorem junctionLinear_horizontalLayer {d : ℕ} (L : Ambient d ≃ₗ[ℝ] Ambient d)
    (t : ℝ) (x : Ambient d) : junctionLinear L (horizontalLayer t x) = horizontalLayer t (L x) := by
  apply (splitLinear d).injective
  have h (y : ℝ) (v : Ambient d) : splitLinear d (horizontalLayer y v) = (v,y) :=
    Prod.ext (dropLast_horizontalLayer y v) (horizontalLayer_height y v)
  simp only [junctionLinear,LinearEquiv.trans_apply,h,LinearEquiv.prodCongr_apply,
    LinearEquiv.refl_apply,LinearEquiv.apply_symm_apply]

private theorem junction_add_horizontalLayer {d : ℕ} (y t : ℝ) (v w : Ambient d) :
    horizontalLayer y v + horizontalLayer t w = horizontalLayer (y+t) (v+w) := by
  apply (splitLinear d).injective
  have h (y : ℝ) (v : Ambient d) : splitLinear d (horizontalLayer y v) = (v,y) :=
    Prod.ext (dropLast_horizontalLayer y v) (horizontalLayer_height y v)
  rw [map_add,h,h,h]
  rfl

def junctionCoordinateCut (n : ℕ) : TerminalAffineCut (n+1+1) :=
  ⟨pyramidWallDirection (Fin.last n), 0, pyramidWallDirection_codim _⟩

private theorem junctionCoordinateCut_points (n : ℕ) : (junctionCoordinateCut n).points =
    (fun v : Ambient n ↦ horizontalLayer 0 (resetFrameBasePoint v)) '' univ := by
  have hO : pyramidWallOrigin (0 : Ambient (n+1+1)) 0 (Fin.last n) true = 0 := by
    simp [pyramidWallOrigin,EuclideanSpace.single]
  have hEdge : (junctionCoordinateCut n).points = pyramidWallEdge 0 0 (Fin.last n) true := by
    rw [pyramidWallEdge,hO]
    rfl
  rw [hEdge]
  ext x
  rw [mem_pyramidWallEdge_iff]
  constructor
  · intro h
    have hx : x (Fin.last (n+1)) = 0 := by simpa using h.2
    have hv : (dropLast x) (Fin.last n) = 0 := by simpa [dropLast] using h.1
    have hOuter : horizontalLayer 0 (dropLast x) = x := by
      rw [← hx]
      exact (splitLinear (n+1)).left_inv x
    have hInner : resetFrameBasePoint (dropLast (dropLast x)) = dropLast x := by
      change horizontalLayer 0 (dropLast (dropLast x)) = dropLast x
      rw [← hv]
      exact (splitLinear n).left_inv (dropLast x)
    refine ⟨dropLast (dropLast x),mem_univ _,?_⟩
    change horizontalLayer 0 (resetFrameBasePoint (dropLast (dropLast x))) = x
    rw [hInner,hOuter]
  · rintro ⟨v,_,rfl⟩
    simp [horizontalLayer,resetFrameBasePoint,Fin.snoc_castSucc,Fin.snoc_last]

def G26NativeJunctionRecord.facetLinear {n : ℕ} {X J : Type*} [TopologicalSpace X]
    {G : ResetMotion (n+1) X J} {u : X} {l c : ℝ} {m e : ℕ}
    (q : G26NativeJunctionRecord G u l c m e) (h : ∀ j, 0 < G.ratio u j) (hl : 0 < l)
    (chart : TiltedTerminalChart n)
    (σ : g26CellIndices n l c → Equiv.Perm (Fin n)) (flip : g26CellIndices n l c → Fin n → Bool) :
    Ambient (n+1) ≃ₗ[ℝ] Ambient (n+1) :=
  let i := q.1.2.1
  let w := q.1.2.2
  let T := chart.pose.toRealAffineIsometryEquiv.linearIsometryEquiv.toLinearEquiv
  let Q := (sweepSignedOrientation (σ i) (flip i)).toLinearEquiv
  ((T.trans (G.wordTurn w).toLinearEquiv).trans Q).trans
    (LinearEquiv.smulOfNeZero (K := ℝ) (M := Ambient (n+1)) (l*G.siteWidth u w)
      (mul_pos hl (G.positive_word_width u h w)).ne')

def G26NativeJunctionRecord.facetAnchor {n : ℕ} {X J : Type*} [TopologicalSpace X]
    {G : ResetMotion (n+1) X J} {u : X} {l c : ℝ} {m e : ℕ}
    (q : G26NativeJunctionRecord G u l c m e) (chart : TiltedTerminalChart n)
    (σ : g26CellIndices n l c → Equiv.Perm (Fin n)) (flip : g26CellIndices n l c → Fin n → Bool) :
    Ambient (n+1) :=
  let i := q.1.2.1
  sweepPredecessorCenter (g26LatticeOrigin n) l i +
    l • sweepSignedOrientation (σ i) (flip i) (G.wordMap u q.1.2.2 (chart.pose 0))

private theorem G26NativeJunctionRecord.facetTransport {n : ℕ} {X J : Type*} [TopologicalSpace X]
    {G : ResetMotion (n+1) X J} {u : X} {l c : ℝ} {m e : ℕ}
    (q : G26NativeJunctionRecord G u l c m e) (h : ∀ j, 0 < G.ratio u j) (hl : 0 < l)
    (chart : TiltedTerminalChart n)
    (σ : g26CellIndices n l c → Equiv.Perm (Fin n)) (flip : g26CellIndices n l c → Fin n → Bool)
    (v : Ambient (n+1)) :
    q.facetAnchor chart σ flip + q.facetLinear h hl chart σ flip v =
      exitSimilarity (sweepPredecessorCenter (g26LatticeOrigin n) l q.1.2.1) hl
        (sweepSignedOrientation (σ q.1.2.1) (flip q.1.2.1))
        (G.placedWord u h q.1.2.2 (chart.pose v)) := by
  let i := q.1.2.1
  let w := q.1.2.2
  let T := chart.pose.toRealAffineIsometryEquiv.linearIsometryEquiv
  let Q := sweepSignedOrientation (σ i) (flip i)
  have hPose : chart.pose v = T v + chart.pose 0 := by
    have hP := chart.pose.toRealAffineIsometryEquiv.map_vadd (0 : Ambient (n+1)) v
    change chart.pose (v+0) = T v + chart.pose 0 at hP
    rwa [add_zero] at hP
  change sweepPredecessorCenter (g26LatticeOrigin n) l i + l • Q (G.wordMap u w (chart.pose 0)) +
    (l*G.siteWidth u w) • Q (G.wordTurn w (T v)) =
      sweepPredecessorCenter (g26LatticeOrigin n) l i + l • Q (G.placedWord u h w (chart.pose v))
  rw [ResetMotion.placedWord,G.wordSimilarity_apply,G.wordMap_eq u w (chart.pose 0),
    G.wordMap_eq u w (chart.pose v),hPose]
  simp only [map_add,map_smul,smul_add,smul_smul]
  abel

/-- The literal old chart plane, placed by the actual word and microcell, cut by the fixed junction height. -/
def G26NativeJunctionRecord.junctionCut {n : ℕ} {X J : Type*} [TopologicalSpace X]
    {G : ResetMotion (n+1) X J} {u : X} {l c : ℝ} {m e : ℕ}
    (q : G26NativeJunctionRecord G u l c m e) (h : ∀ j, 0 < G.ratio u j) (hl : 0 < l)
    (chart : TiltedTerminalChart n) (y : ℝ)
    (σ : g26CellIndices n l c → Equiv.Perm (Fin n)) (flip : g26CellIndices n l c → Fin n → Bool) :
    TerminalAffineCut (n+1+1) :=
  (junctionCoordinateCut n).map (junctionLinear (q.facetLinear h hl chart σ flip))
    (horizontalLayer y (q.facetAnchor chart σ flip))

theorem G26NativeJunctionRecord.junctionCut_points {n : ℕ} {X J : Type*} [TopologicalSpace X]
    {G : ResetMotion (n+1) X J} {u : X} {l c : ℝ} {m e : ℕ}
    (q : G26NativeJunctionRecord G u l c m e) (h : ∀ j, 0 < G.ratio u j) (hl : 0 < l)
    (chart : TiltedTerminalChart n) (y : ℝ)
    (σ : g26CellIndices n l c → Equiv.Perm (Fin n)) (flip : g26CellIndices n l c → Fin n → Bool) :
    let E := exitSimilarity (sweepPredecessorCenter (g26LatticeOrigin n) l q.1.2.1) hl
      (sweepSignedOrientation (σ q.1.2.1) (flip q.1.2.1))
    (q.junctionCut h hl chart y σ flip).points =
      (fun v : Ambient n ↦ horizontalLayer y (E (G.placedWord u h q.1.2.2
        (chart.pose (resetFrameBasePoint v))))) '' univ := by
  intro E
  rw [junctionCut,TerminalAffineCut.points_map,junctionCoordinateCut_points,image_image]
  congr 1
  funext v
  rw [junctionLinear_horizontalLayer,junction_add_horizontalLayer,add_zero,q.facetTransport]

/-- A marked actual predecessor facet at the junction lies in its literal cut and level ball. -/
theorem G26NativeJunctionRecord.mem_junction_record {n : ℕ} {X J : Type*} [TopologicalSpace X]
    {G : ResetMotion (n+1) X J} {u : X} {l c : ℝ} {m e : ℕ}
    (q : G26NativeJunctionRecord G u l c m e) (h : ∀ j, 0 < G.ratio u j) (hl : 0 < l)
    (chart : TiltedTerminalChart n) (y : ℝ) {D : ℝ} (hD : 0 ≤ D)
    (σ : g26CellIndices n l c → Equiv.Perm (Fin n)) (flip : g26CellIndices n l c → Fin n → Bool)
    {v : Ambient (n+1)} (hFacet : v ∈ G.placedWord u h q.1.2.2 '' chart.physicalPatch)
    (hDist : dist v (G.wordMap u q.1.2.2 0) ≤ D*G.siteWidth u q.1.2.2) :
    let E := exitSimilarity (sweepPredecessorCenter (g26LatticeOrigin n) l q.1.2.1) hl
      (sweepSignedOrientation (σ q.1.2.1) (flip q.1.2.1))
    horizontalLayer y (E v) ∈
      (q.junctionCut h hl chart y σ flip).points ∩ ball (q.junctionCenter y σ flip)
        ((D+1)*terminalBlockSide l e) := by
  intro E
  constructor
  · rw [q.junctionCut_points]
    obtain ⟨_,⟨z,_,rfl⟩,rfl⟩ := hFacet
    exact ⟨z,mem_univ _,rfl⟩
  · have hScale : dist (E v) (E (G.wordMap u q.1.2.2 0)) = l*dist v (G.wordMap u q.1.2.2 0) :=
      dist_exitSimilarity _ hl _ _ _
    apply mem_ball.mpr
    change dist (horizontalLayer y (E v)) (horizontalLayer y (E (G.wordMap u q.1.2.2 0))) < _
    rw [junction_dist_same_height,hScale]
    have hWidth : dist v (G.wordMap u q.1.2.2 0) ≤ D*resetOctadicSide e :=
      hDist.trans (mul_le_mul_of_nonneg_left q.2.2.2 hD)
    calc
      _ ≤ l*(D*resetOctadicSide e) := mul_le_mul_of_nonneg_left hWidth hl.le
      _ < (D+1)*terminalBlockSide l e := by
        rw [terminalBlockSide]
        nlinarith only [mul_pos hl (resetOctadicSide_pos e)]

/-- Balls at a fixed junction have a uniform overlap bound for every cutoff,
old-word level, and pitch. Finite chart types multiply the bound by their cardinality. -/
theorem exists_g26_native_junction_record_overlap {n : ℕ} {X J Edge : Type*}
    [TopologicalSpace X] [Fintype Edge]
    (G : ResetMotion (n+1) X J) (u : X) (h : ∀ j, 0 < G.ratio u j)
    (hn : 0 < n) (hq : G.contraction ≤ 1/8) {bP : ℝ} (hbP : 0 < bP)
    (hPiece : G.piece u [] ⊆ resetDoublePyramid (sweepUnitBase n) bP)
    (hInside : ∀ j, G.placedWord u h [j] '' resetDoublePyramid (sweepUnitBase n) bP ⊆
      resetDoublePyramid (sweepUnitBase n) bP)
    (hDis : Pairwise fun j k ↦ Disjoint (G.placedWord u h [j] '' resetDoublePyramid (sweepUnitBase n) bP)
      (G.placedWord u h [k] '' resetDoublePyramid (sweepUnitBase n) bP))
    (hFlat : ∀ j z, z ∈ resetDoublePyramid (sweepUnitBase n) bP →
      (G.placedWord u h [j] z ∈ G.base ∪ G.piece u [] ↔ z ∈ G.base))
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ Q : ℕ, ∀ {l : ℝ} (_hl : 0 < l) (c y : ℝ)
      (σ : g26CellIndices n l c → Equiv.Perm (Fin n)) (flip : g26CellIndices n l c → Fin n → Bool)
      (m e : ℕ) (x : Ambient (n+1+1)),
      ({q : G26NativeJunctionRecord G u l c m e × Edge |
        x ∈ ball (q.1.junctionCenter y σ flip) (R*terminalBlockSide l e)} : Set _).ncard ≤
        Q*Fintype.card Edge := by
  let δ := min 1 bP/4/64
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨Q,hOverlap⟩ := exists_recording_ball_overlap_bound (n+1+1) hδ hR
  refine ⟨Q,?_⟩
  intro l hl c y σ flip m e
  let F := G26NativeJunctionRecord G u l c m e
  let _ : Fintype F := Fintype.ofFinite F
  let A (p : F) := sweepPredecessorCenter (g26LatticeOrigin n) l p.1.2.1 +
    l • sweepSignedOrientation (σ p.1.2.1) (flip p.1.2.1) (G.wordMap u p.1.2.2 0)
  have hSep (p q : F) (hne : p ≠ q) : δ*terminalBlockSide l e ≤
      dist (p.junctionCenter y σ flip) (q.junctionCenter y σ flip) := by
    change δ*terminalBlockSide l e ≤ dist (horizontalLayer y (A p)) (horizontalLayer y (A q))
    rw [junction_dist_same_height]
    have hpq : p.1.2 ≠ q.1.2 := fun eq ↦ hne (Subtype.ext (Prod.ext (Subsingleton.elim _ _) eq))
    have hh := g26_actual_slice_word_centers_separated G u h hn hq hbP hPiece hInside hDis hFlat
      hl (by norm_num : (0:ℝ) < 1) le_rfl (a := 0)
      (by norm_num [resetOctadicSide]) c σ flip p.1.2.1 q.1.2.1 p.1.2.2 q.1.2.2 p.2.2 q.2.2 hpq
    simpa only [δ,A,Nat.zero_add,mul_one,exitSimilarity_apply] using hh
  exact recording_overlap_with_edge_types (fun p : F ↦ p.junctionCenter y σ flip) _ Q
    (hOverlap _ (terminalBlockSide_pos hl e) hSep)

/-- The actual native carve provides the predecessor radius needed by a junction record.
For the empty word the observation ball replaces the recursive aperture. -/
theorem ResetMotion.junction_recording_radius_of_native_carve
    {n : ℕ} {X J : Type*} [TopologicalSpace X] (G : ResetMotion (n+1) X J) (u : X)
    (h : ∀ j, 0 < G.ratio u j) (hn : 0 < n) {bP : ℝ} (hbP : 0 < bP)
    (hPiece : G.piece u [] ⊆ resetDoublePyramid (sweepUnitBase n) bP)
    (m : ℕ) (w : List J) {v : Ambient (n+1)}
    (hv : v ∈ G.nativeCutoffCarve u h (resetDoublePyramid (sweepUnitBase n) bP) m w)
    {D : ℝ} (hD : ((n:ℝ)+2)*(1+bP) ≤ D) (hRoot : w = [] → v ∈ closedBall 0 D) :
    dist v (G.wordMap u w 0) ≤ D*G.siteWidth u w := by
  cases w with
  | nil =>
    have hzero : G.wordMap u [] 0 = 0 := rfl
    have hone : G.siteWidth u [] = 1 := rfl
    rw [hzero,hone,mul_one]
    exact mem_closedBall.mp (hRoot rfl)
  | cons j w =>
    have hSupp : v ∈ G.placedWord u h (j::w) '' resetDoublePyramid (sweepUnitBase n) bP := hv.1
    exact (G.activated_word_recording_radius u h hn hbP hPiece (j::w) (Or.inr hSupp)).trans
      (mul_le_mul_of_nonneg_right hD (G.siteWidth_bounds u (j::w)).1)

/-- At either actual junction the old point is obtained at full amplitude by the inverse
signed microcell similarity. An actual retained facet is recorded at its true old-width bin. -/
theorem g26FrozenMicrocell_junction_facet_record
    {n : ℕ} {X J : Type*} [TopologicalSpace X] (G : ResetMotion (n+1) X J) (u : X)
    (h : ∀ j, 0 < G.ratio u j) {K b : ℝ} (P : SweepPredecessorGeometry G u K b)
    (hK : 1 ≤ K) (hb : 0 ≤ b) (hb₁ : b ≤ 1/8) (hn : 0 < n) (m : ℕ)
    {l : ℝ} (hl : 0 < l) (c : ℝ) {W : ℝ} (hW : 0 < W) (hRoom : 2*(W*l) ≤ 1-2*c)
    (σ : g26CellIndices n l c → Equiv.Perm (Fin n)) (flip : g26CellIndices n l c → Fin n → Bool)
    (i : g26CellIndices n l c) (side : Bool) (x : Ambient (n+1+1))
    (hx : dropLast (dropLast x) ∈ sweepMicrocell (g26LatticeOrigin n) l i)
    (w : List J) (hWidth : resetOctadicSide m ≤ G.siteWidth u w)
    (chart : TiltedTerminalChart n) {D : ℝ} (hD : 0 ≤ D) :
    let F := g26FrozenMicrocellArray G u P hK hb hb₁ hn m hl c hW σ flip
    let y := g26JunctionHeight side F.lo F.hi F.width
    let E := exitSimilarity (F.centers i) hl (sweepSignedOrientation (σ i) (flip i))
    let v := E.symm (dropLast x)
    x (Fin.last (n+1)) = y → x ∈ frontier F.domain →
      v ∈ G.placedWord u h w '' chart.physicalPatch → dist v (G.wordMap u w 0) ≤ D*G.siteWidth u w →
      capAmplitude F.lo F.hi F.width y = 1 ∧ v ∈ frontier (G.widthCutoff u m) ∧
      ∃ e ≤ m, ∃ q : G26NativeJunctionRecord G u l c m e,
        q.1.2.1 = i ∧ q.1.2.2 = w ∧ x ∈ (q.junctionCut h hl chart y σ flip).points ∩
          ball (q.junctionCenter y σ flip) ((D+1)*terminalBlockSide l e) := by
  intro F y E v hY hX hFacet hDist
  have hMid : F.lo+F.width ≤ F.hi-F.width := by
    change -(1/2)+c+W*l ≤ 1/2-c-W*l
    linarith
  have hAmp : capAmplitude F.lo F.hi F.width y = 1 :=
    capAmplitude_g26JunctionHeight F.width_pos hMid side
  have hp : 0 < capAmplitude F.lo F.hi F.width (x (Fin.last (n+1))) := by rw [hY,hAmp]; norm_num
  have hFocus := (g26FrozenMicrocell_frontier_iff_positive_slice G u P hK hb hb₁ hn m hl c hW σ flip
    i x hx hp).mp hX
  have hExit : exitSimilarity (F.centers i) (mul_pos hl hp) (sweepSignedOrientation (σ i) (flip i)) = E := by
    ext z
    simp only [exitSimilarity_apply,E,hY,hAmp,mul_one]
  rw [hExit] at hFocus
  obtain ⟨t,ht,hEq⟩ := hFocus
  have hFrontier : v ∈ frontier (G.widthCutoff u m) := by
    change E.symm (dropLast x) ∈ _
    rwa [← hEq,E.symm_apply_apply]
  obtain ⟨e,he,_⟩ := exists_unique_activation_width_bin hWidth (G.siteWidth_le_one u w)
  let q : G26NativeJunctionRecord G u l c m e := ⟨(0,i,w),hWidth,he.2⟩
  refine ⟨hAmp,hFrontier,e,he.1,q,rfl,rfl,?_⟩
  have hLift : horizontalLayer y (E v) = x := by
    change horizontalLayer y (E (E.symm (dropLast x))) = x
    rw [E.apply_symm_apply,← hY]
    exact (splitLinear (n+1)).left_inv x
  rw [← hLift]
  exact q.mem_junction_record h hl chart y hD σ flip hFacet hDist

/-- At the actual cap endpoints the transported old facet collapses into the true tip plane. -/
theorem g26FrozenMicrocell_junction_tip_plane
    {n : ℕ} {X J : Type*} [TopologicalSpace X] (G : ResetMotion (n+1) X J) (u : X)
    {K b : ℝ} (P : SweepPredecessorGeometry G u K b) (hK : 1 ≤ K) (hb : 0 ≤ b)
    (hb₁ : b ≤ 1/8) (hn : 0 < n) (m : ℕ)
    {l : ℝ} (hl : 0 < l) (c : ℝ) {W : ℝ} (hW : 0 < W)
    (σ : g26CellIndices n l c → Equiv.Perm (Fin n)) (flip : g26CellIndices n l c → Fin n → Bool)
    (i : g26CellIndices n l c) (v : Ambient (n+1)) (y : ℝ) :
    let F := g26FrozenMicrocellArray G u P hK hb hb₁ hn m hl c hW σ flip
    y = F.lo ∨ y = F.hi →
      horizontalLayer y (F.centers i + (l*capAmplitude F.lo F.hi F.width y) •
        sweepSignedOrientation (σ i) (flip i) v) ∈ terminalCapTipPlane y := by
  intro F hy
  have hP : capAmplitude F.lo F.hi F.width y = 0 := by
    unfold capAmplitude
    apply max_eq_right
    apply (min_le_left _ _).trans
    apply div_nonpos_of_nonpos_of_nonneg _ F.width_pos.le
    rcases hy with h | h
    · rw [h,sub_self]
      exact min_le_left _ _
    · rw [h,sub_self]
      exact min_le_right _ _
  exact nativeSweptPatch_tip_plane (F.centers i) l (capAmplitude F.lo F.hi F.width)
    (fun _ ↦ sweepSignedOrientation (σ i) (flip i) v) 0 y hP (F.center_height i)

#print axioms G26NativeJunctionRecord.junctionCut_points
#print axioms G26NativeJunctionRecord.mem_junction_record
#print axioms exists_g26_native_junction_record_overlap
#print axioms ResetMotion.junction_recording_radius_of_native_carve
#print axioms g26FrozenMicrocell_junction_facet_record
#print axioms g26FrozenMicrocell_junction_tip_plane

end

end ABG5
