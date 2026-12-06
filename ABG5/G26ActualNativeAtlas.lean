module

public import ABG5.G26ActualSweepFrontier
public import ABG5.G26NativeOldAtlas

/-! Native signed face coverage on the open affine branches of G26. -/

@[expose] public section

namespace ABG5

open Harmonic Metric Set

noncomputable section

/-- A physical ball at a fixed fraction of the local scaled old radius
stays inside the old chart radius. The inverse estimate is uniform in
the old word depth and the positive ramp amplitude. -/
theorem g26NativeSweptFace_old_ball_of_physical_ball
    {d : ℕ} (Q : Ambient d ≃ₗᵢ[ℝ] Ambient d) (c u v : Ambient d)
    {l α β r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (x y : Ambient (d+1))
    (hPos : 0 < l*(α*x (Fin.last d)+β))
    (hx : dropLast x = c+(l*(α*x (Fin.last d)+β)) • Q v)
    (hy : dropLast y = c+(l*(α*y (Fin.last d)+β)) • Q u)
    (hNear : dist y x < (l*(α*x (Fin.last d)+β))*r/(4*(1+|l*α| * (1+‖v‖)))) :
    dist u v < r := by
  let tx := l*(α*x (Fin.last d)+β)
  let ty := l*(α*y (Fin.last d)+β)
  let C := 1+|l*α| * (1+‖v‖)
  have hC : 0 < C := by dsimp [C]; positivity
  have hBound : C*dist y x < tx*r/4 := by
    have hNear' : dist y x < (tx*r/4)/C := by
      change dist y x < (tx*r)/(4*C) at hNear
      rwa [div_div]
    exact mul_comm (dist y x) C ▸ (lt_div_iff₀ hC).mp hNear'
  have hSlope : |tx-ty| ≤ |l*α| * dist y x := by
    have hAffine : tx-ty = (l*α)*(x (Fin.last d)-y (Fin.last d)) := by
      dsimp [tx,ty]
      ring
    rw [hAffine,abs_mul,dist_comm y x]
    exact mul_le_mul_of_nonneg_left (by
      simpa only [Real.dist_eq] using PiLp.dist_apply_le x y (Fin.last d)) (abs_nonneg _)
  have hCAbs : |l*α| ≤ C := by
    dsimp [C]
    nlinarith [mul_nonneg (abs_nonneg (l*α)) (norm_nonneg v)]
  have hCNorm : 1+|l*α| * ‖v‖ ≤ C := by
    dsimp [C]
    nlinarith [abs_nonneg (l*α)]
  have hLower : tx/2 ≤ ty := by
    have hD := (le_abs_self (tx-ty)).trans
      (hSlope.trans (mul_le_mul_of_nonneg_right hCAbs dist_nonneg))
    have hrB : tx*r ≤ tx := by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hr₁ hPos.le
    linarith
  have hty : 0 < ty := (half_pos hPos).trans_le hLower
  have hDist := g26NativeSweptFace_old_dist_le Q c u v y x hty hy hx
  apply (mul_lt_mul_iff_right₀ hty).1
  change ty*dist u v < ty*r
  calc
    _ ≤ (1+|l*α| * ‖v‖)*dist y x := hDist
    _ ≤ C*dist y x := mul_le_mul_of_nonneg_right hCNorm dist_nonneg
    _ < tx*r/4 := hBound
    _ ≤ (tx/2)*r := by
      have hQuarter : tx/4 ≤ tx/2 := by linarith
      rw [← div_mul_eq_mul_div]
      exact mul_le_mul_of_nonneg_right hQuarter hr.le
    _ ≤ ty*r := mul_le_mul_of_nonneg_right hLower hr.le

/-- The same fixed observation ball works for every old cutoff. An old
frontier point outside it has a strictly flat neighborhood. -/
theorem ResetMotion.widthCutoff_germ_outside_native_observation
    {n : ℕ} {X J : Type*} [TopologicalSpace X] (G : ResetMotion (n+1) X J) (u : X)
    {K b : ℝ} (P : SweepPredecessorGeometry G u K b) (hb : 0 ≤ b) (hn : 0 < n) (m : ℕ)
    {x : Ambient (n+1)} (hx : x ∈ frontier (G.widthCutoff u m))
    (hOut : x ∉ ball 0 ((n+2:ℝ)*(b+1)+1)) :
    ∃ V : Set (Ambient (n+1)), IsOpen V ∧ x ∈ V ∧ x (Fin.last n) = 0 ∧
      ∀ y ∈ V, y ∈ G.widthCutoff u m ↔ 0 < y (Fin.last n) := by
  let V := (closedBall (0 : Ambient (n+1)) ((n+2:ℝ)*(b+1)))ᶜ
  have hV : IsOpen V := isClosed_closedBall.isOpen_compl
  have hXV : x ∈ V := fun hx' ↦ hOut (closedBall_subset_ball (by linarith) hx')
  have hEq : G.widthCutoff u m ∩ V = upperHalfSpace n ∩ V := by
    rw [← upper_union_sweepBoundedCutoff G u m hb hn P]
    ext y
    apply and_congr_left
    intro hy
    have hNo : y ∉ sweepBoundedCutoff G u m b := fun hh ↦ hy (ball_subset_closedBall hh.2)
    exact or_iff_left hNo
  have hFront : frontier (G.widthCutoff u m) ∩ V = frontier (upperHalfSpace n) ∩ V := by
    rw [← frontier_inter_open_inter hV,hEq,frontier_inter_open_inter hV]
  have hFlat : x ∈ frontier (upperHalfSpace n) :=
    (show x ∈ frontier (upperHalfSpace n) ∩ V from hFront ▸ ⟨hx,hXV⟩).1
  have hHeight : x (Fin.last n) = 0 := by
    have hSub : frontier (upperHalfSpace n) ⊆ {z : Ambient (n+1) | 0 = z (Fin.last n)} :=
      frontier_lt_subset_eq continuous_const (PiLp.continuous_apply 2 _ _)
    exact (show 0 = x (Fin.last n) from hSub hFlat).symm
  refine ⟨V,hV,hXV,hHeight,fun y hy ↦ ?_⟩
  have h := Set.ext_iff.mp hEq y
  rwa [mem_inter_iff,mem_inter_iff,and_iff_left hy,and_iff_left hy] at h

/-- A regular marked point of the old cutoff yields an actual signed
affine germ on an open positive branch of a physical microcell. -/
theorem g26FrozenMicrocell_affine_germ_of_old_germ
    {n : ℕ} {X J : Type*} [TopologicalSpace X] (G : ResetMotion (n+1) X J) (u : X)
    {K b : ℝ} (P : SweepPredecessorGeometry G u K b)
    (hK : 1 ≤ K) (hb : 0 ≤ b) (hb₁ : b ≤ 1/8) (hn : 0 < n) (m : ℕ)
    {l : ℝ} (hl : 0 < l) (c : ℝ) {W : ℝ} (hW : 0 < W)
    (σ : g26CellIndices n l c → Equiv.Perm (Fin n)) (flip : g26CellIndices n l c → Fin n → Bool)
    (i : g26CellIndices n l c) (x : Ambient (n+1+1))
    (hx : dropLast (dropLast x) ∈ sweepMicrocell (g26LatticeOrigin n) l i)
    {w : Ambient (n+1)} {U : Set (Ambient (n+1))} (hU : IsOpen U) (hw : w ∈ U)
    {L : Ambient (n+1) →L[ℝ] ℝ} (hL : L ≠ 0)
    (hOld : ∀ v ∈ U, v ∈ G.widthCutoff u m ↔ 0 < L (v-w))
    {I : Set ℝ} (hI : IsOpen I) (hxI : x (Fin.last (n+1)) ∈ I) {α β : ℝ} :
    let F := g26FrozenMicrocellArray G u P hK hb hb₁ hn m hl c hW σ flip
    let Q := sweepSignedOrientation (σ i) (flip i)
    let p := capAmplitude F.lo F.hi F.width (x (Fin.last (n+1)))
    (∀ y ∈ I, 0 < α*y+β ∧ capAmplitude F.lo F.hi F.width y = α*y+β) →
    ∀ hp : 0 < p, dropLast x = exitSimilarity (F.centers i) (mul_pos hl hp) Q w →
    ∃ V : Set (Ambient (n+1+1)), IsOpen V ∧ x ∈ V ∧
      ∃ M : Ambient (n+1+1) →L[ℝ] ℝ, M ≠ 0 ∧
        ∀ z ∈ V, z ∈ F.domain ↔ 0 < M (z-x) := by
  intro F Q p hBranch hp hLift
  obtain ⟨hV,hPhase⟩ := g26FrozenMicrocell_native_face_window G u P hK hb hb₁ hn m hl c hW σ flip i
    L w hU hOld hI hBranch
  have hpEq := (hBranch _ hxI).2
  change p = α*x (Fin.last (n+1))+β at hpEq
  have hOldPoint : (l*(α*x (Fin.last (n+1))+β))⁻¹ • Q.symm (dropLast x-F.centers i) = w := by
    rw [← hpEq,hLift,exitSimilarity_apply,add_sub_cancel_left,map_smul,Q.symm_apply_apply,
      smul_smul,inv_mul_cancel₀ (mul_pos hl hp).ne',one_smul]
  let A := L.comp Q.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let M := A.comp (finiteAffineDrop (n+1))-(l*α*L w) • EuclideanSpace.proj (Fin.last (n+1))
  let level := A (F.centers i)+l*β*L w
  have hLevel : M x = level := by
    apply sub_eq_zero.mp
    have hTest := g26NativeSweptFace_affine_test L Q (F.centers i) w w hl hp x hpEq hLift
    change M x-level = (l*p)*L (w-w) at hTest
    simpa only [sub_self,map_zero,mul_zero] using hTest
  refine ⟨_,hV,⟨hxI,hx,?_⟩,M,g26NativeSweptFace_normal_ne_zero hL Q w l α,?_⟩
  · change (l*(α*x (Fin.last (n+1))+β))⁻¹ • Q.symm (dropLast x-F.centers i) ∈ U
    rw [hOldPoint]
    exact hw
  · intro z hz
    have h := hPhase z hz
    change z ∈ F.domain ↔ 0 < M z-level at h
    rwa [map_sub,hLevel]

/-- The actual positive open branch frontier has just three native
sources, in the exact inverse slice coordinates. The regular branch
retains a signed affine neighborhood in the physical domain. -/
theorem g26FrozenMicrocell_native_atlas_cover
    {n : ℕ} {X J C S : Type*} [TopologicalSpace X] (G : ResetMotion (n+1) X J) (u : X)
    (h : ∀ j, 0 < G.ratio u j) {K b : ℝ} (P : SweepPredecessorGeometry G u K b)
    (hK : 1 ≤ K) (hb : 0 ≤ b) (hb₁ : b ≤ 1/8) (hn : 0 < n) (m : ℕ)
    {η b₀ B₀ : ℝ} (hη : 0 < η) (hηb : η < b₀) (hWide : b₀ < B₀)
    (hPiece : G.piece u [] ⊆ resetDoublePyramid (sweepUnitBase n) η)
    (hIn : ∀ j, G.placedWord u h [j] '' resetDoublePyramid (sweepUnitBase n) b₀ ⊆
      resetDoublePyramid (sweepUnitBase n) b₀)
    (hDis : Pairwise fun j k ↦ Disjoint (G.placedWord u h [j] '' resetDoublePyramid (sweepUnitBase n) b₀)
      (G.placedWord u h [k] '' resetDoublePyramid (sweepUnitBase n) b₀))
    (hFlat : ∀ j z, z ∈ resetDoublePyramid (sweepUnitBase n) B₀ →
      (G.placedWord u h [j] z ∈ G.base ∪ G.piece u [] ↔ z ∈ upperHalfSpace n))
    (hBase : G.base = upperHalfSpace n) (R : Set (Ambient (n+1)))
    (chart : C → TiltedTerminalChart n) (seam : S → TerminalAffineCut (n+1))
    (hAtlas : ∀ z ∈ frontier (G.base ∪ G.piece u []), z ∈ R ∪ resetDoublePyramid (sweepUnitBase n) b₀ →
      (∃ a, z ∈ (chart a).physicalPatch) ∨ ∃ s, z ∈ (seam s).points)
    (hChart : ∀ a, (chart a).InsidePositive (G.base ∪ G.piece u []))
    {l : ℝ} (hl : 0 < l) (c : ℝ) {W : ℝ} (hW : 0 < W)
    (σ : g26CellIndices n l c → Equiv.Perm (Fin n)) (flip : g26CellIndices n l c → Fin n → Bool)
    (i : g26CellIndices n l c) (x : Ambient (n+1+1))
    (hx : dropLast (dropLast x) ∈ sweepMicrocell (g26LatticeOrigin n) l i)
    {I : Set ℝ} (hI : IsOpen I) (hxI : x (Fin.last (n+1)) ∈ I) {α β : ℝ} :
    let F := g26FrozenMicrocellArray G u P hK hb hb₁ hn m hl c hW σ flip
    let p := capAmplitude F.lo F.hi F.width (x (Fin.last (n+1)))
    (∀ y ∈ I, 0 < α*y+β ∧ capAmplitude F.lo F.hi F.width y = α*y+β) →
    ∀ hp : 0 < p,
      let E := exitSimilarity (F.centers i) (mul_pos hl hp) (sweepSignedOrientation (σ i) (flip i))
      let z := E.symm (dropLast x)
      x ∈ frontier F.domain → z ∈ R →
      (∃ w, resetOctadicSide m ≤ G.siteWidth u w ∧
        z ∈ G.placedWord u h w '' (⋃ k : Fin n, ⋃ s : Bool, pyramidWallEdge 0 1 k s) ∧
        z ∈ closure (G.placedWord u h w '' resetDoublePyramid (sweepUnitBase n) b₀)) ∨
      (∃ w s, resetOctadicSide m ≤ G.siteWidth u w ∧ z ∈ G.placedWord u h w '' (seam s).points) ∨
      ∃ w a, resetOctadicSide m ≤ G.siteWidth u w ∧ z ∈ G.placedWord u h w '' (chart a).physicalPatch ∧
        ∃ V : Set (Ambient (n+1+1)), IsOpen V ∧ x ∈ V ∧
          ∃ M : Ambient (n+1+1) →L[ℝ] ℝ, M ≠ 0 ∧
            ∀ y ∈ V, y ∈ F.domain ↔ 0 < M (y-x) := by
  intro F p hBranch hp E z hX hzR
  have hFocus : dropLast x ∈ E '' frontier (G.widthCutoff u m) :=
    (g26FrozenMicrocell_frontier_iff_positive_slice G u P hK hb hb₁ hn m hl c hW σ flip i x hx hp).mp hX
  obtain ⟨y,hy,he⟩ := hFocus
  have hz : z ∈ frontier (G.widthCutoff u m) := by
    change E.symm (dropLast x) ∈ frontier (G.widthCutoff u m)
    rwa [← he,E.symm_apply_apply]
  rcases G.widthCutoff_native_atlas_cover u h hn hη hηb hWide hPiece hIn hDis hFlat hBase R
    chart seam hAtlas m hz hzR with hRim | ⟨w,hw,hCarve,hFacet | hSeam⟩
  · exact Or.inl hRim
  · right; right
    obtain ⟨a,ha⟩ := hFacet
    refine ⟨w,a,hw,ha,?_⟩
    obtain ⟨V,hV,hzV,_,L,hL,hGerm⟩ :=
      G.widthCutoff_affine_germ_of_native_facet u h m w hCarve.1 hCarve.2.2.2.1 (chart a) (hChart a)
        hCarve.2.1 ha
    exact g26FrozenMicrocell_affine_germ_of_old_germ G u P hK hb hb₁ hn m hl c hW σ flip i x hx
      hV hzV hL hGerm hI hxI hBranch hp (E.apply_symm_apply _).symm
  · obtain ⟨s,hs⟩ := hSeam
    exact Or.inr (Or.inl ⟨w,s,hw,hs⟩)

end

end ABG5
