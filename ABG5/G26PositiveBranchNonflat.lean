module

public import ABG5.G26NativeNonflatProvenance

/-! Nonflat provenance from the actual witnessed root to positive native slices. -/

@[expose] public section

namespace ABG5

open Harmonic HighSeedReference Metric Set

noncomputable section

/-- Recover the literal nonzero linear test of an old oriented flat germ. -/
theorem HighSeedReference.HasFlatGerm.exists_affine_window {d : ℕ} {D : Set (Ambient (d+1))}
    {x : Ambient (d+1)} (hx : HasFlatGerm D x) :
    ∃ V : Set (Ambient (d+1)), IsOpen V ∧ x ∈ V ∧
      ∃ L : Ambient (d+1) →L[ℝ] ℝ, L ≠ 0 ∧ ∀ y ∈ V, y ∈ D ↔ 0 < L (y-x) := by
  obtain ⟨pose,hWall,r,hr,hEq⟩ := hx
  let Q := pose.symm.toRealAffineIsometryEquiv.linearIsometryEquiv
  let L : Ambient (d+1) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (Fin.last d)).comp Q.toContinuousLinearEquiv.toContinuousLinearMap
  have hL : L ≠ 0 := by
    intro hZero
    let z := EuclideanSpace.single (Fin.last d) (1:ℝ)
    have h := DFunLike.congr_fun hZero (Q.symm z)
    change (Q (Q.symm z)) (Fin.last d) = 0 at h
    rw [Q.apply_symm_apply] at h
    simp [z,EuclideanSpace.single] at h
  have hxWall : pose.symm x ∈ frontier (upperHalfSpace d) := by
    change x ∈ frontier (pose.toHomeomorph '' upperHalfSpace d) at hWall
    rw [← pose.toHomeomorph.image_frontier] at hWall
    obtain ⟨z,hz,rfl⟩ := hWall
    change pose.symm (pose z) ∈ frontier (upperHalfSpace d)
    rwa [pose.symm_apply_apply]
  have hHeight : (pose.symm x) (Fin.last d) = 0 := by
    have hh : frontier (upperHalfSpace d) ⊆ {z : Ambient (d+1) | 0 = z (Fin.last d)} :=
      frontier_lt_subset_eq continuous_const (PiLp.continuous_apply 2 _ _)
    exact (show 0 = (pose.symm x) (Fin.last d) from hh hxWall).symm
  refine ⟨ball x r,isOpen_ball,mem_ball_self hr,L,hL,fun y hy ↦ ?_⟩
  have hEval : L (y-x) = (pose.symm y) (Fin.last d) := by
    have hQ := pose.symm.toRealAffineIsometryEquiv.map_vsub y x
    change Q (y-x) = pose.symm y-pose.symm x at hQ
    change (Q (y-x)) (Fin.last d) = _
    simp only [hQ,PiLp.sub_apply,hHeight,sub_zero]
  have hLoc := Set.ext_iff.mp hEq y
  rw [mem_inter_iff,mem_inter_iff,and_iff_left hy,and_iff_left hy] at hLoc
  rw [hLoc,hEval]
  have h := pose.injective.mem_set_image (s := upperHalfSpace d) (a := pose.symm y)
  rwa [pose.apply_symm_apply] at h

/-- Orientation and flatness are preserved by rigid transport. -/
theorem HighSeedReference.HasFlatGerm.isometricImage {d : ℕ} {D : Set (Ambient (d+1))}
    {x : Ambient (d+1)} (h : HasFlatGerm D x) (e : Ambient (d+1) ≃ᵢ Ambient (d+1)) :
    HasFlatGerm (e '' D) (e x) := by
  obtain ⟨pose,hPlane,r,hr,hEq⟩ := h
  have hSide : (pose.trans e) '' upperHalfSpace d = e '' (pose '' upperHalfSpace d) := by rw [image_image]; rfl
  have hBall : e '' ball x r = ball (e x) r := by
    ext y
    obtain ⟨z,rfl⟩ := e.surjective y
    rw [e.injective.mem_set_image,mem_ball,mem_ball,e.dist_eq]
  refine ⟨pose.trans e,?_,r,hr,?_⟩
  · rw [hSide]
    change e x ∈ frontier (e.toHomeomorph '' (pose '' upperHalfSpace d))
    rw [← e.toHomeomorph.image_frontier]
    exact mem_image_of_mem e hPlane
  · rw [hSide,← hBall,← Set.image_inter e.injective,← Set.image_inter e.injective,hEq]

/-- The ordinary sweep-to-centered-coordinate isometry. -/
def g26NativeCapSwapIso (n : ℕ) : Ambient (n+1+1) ≃ᵢ Ambient (n+1+1) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (Fin.last (n+1)) (Fin.last n).castSucc)).toIsometryEquiv

theorem g26NativeCapSwapIso_apply (n : ℕ) (z : Ambient (n+1+1)) :
    g26NativeCapSwapIso n z = capVerticalSwap n z := by
  rfl

/-- A literal cap tip cut in centered last-vertical coordinates. -/
def g26CenteredTipCut (n : ℕ) (tip : ℝ) : TerminalAffineCut (n+1+1) :=
  (⟨pyramidWallDirection (Fin.last n), pyramidWallOrigin (horizontalLayer tip 0) 0 (Fin.last n) true,
    pyramidWallDirection_codim (Fin.last n)⟩ : TerminalAffineCut (n+1+1)).isometricImage
      (g26NativeCapSwapIso n)

theorem g26CenteredTipCut_points (n : ℕ) (tip : ℝ) :
    (g26CenteredTipCut n tip).points = capVerticalSwap n ⁻¹' terminalCapTipPlane tip := by
  rw [g26CenteredTipCut,TerminalAffineCut.points_isometricImage]
  change g26NativeCapSwapIso n '' terminalCapTipPlane tip = _
  ext z
  obtain ⟨v,rfl⟩ := (g26NativeCapSwapIso n).surjective z
  rw [(g26NativeCapSwapIso n).injective.mem_set_image]
  change v ∈ terminalCapTipPlane tip ↔ capVerticalSwap n (g26NativeCapSwapIso n v) ∈ terminalCapTipPlane tip
  rw [g26NativeCapSwapIso_apply,capVerticalSwap_involutive]

theorem mem_g26CenteredTipCut_iff {n : ℕ} (tip : ℝ) (z : Ambient (n+1+1)) :
    z ∈ (g26CenteredTipCut n tip).points ↔
      z (Fin.last (n+1)) = 0 ∧ (dropLast z) (Fin.last n) = tip := by
  rw [g26CenteredTipCut_points,mem_preimage,terminalCapTipPlane,mem_pyramidWallEdge_iff]
  simp [capVerticalSwap,signedPoint,horizontalLayer,dropLast,Fin.snoc_castSucc,Fin.snoc_last]

theorem g26CenteredTipCut_infDist (n : ℕ) (tip : ℝ) (z : Ambient (n+1+1)) :
    infDist z (g26CenteredTipCut n tip).points = infDist (capVerticalSwap n z) (terminalCapTipPlane tip) := by
  rw [g26CenteredTipCut,TerminalAffineCut.points_isometricImage]
  change infDist z (g26NativeCapSwapIso n '' terminalCapTipPlane tip) = _
  have hBack : g26NativeCapSwapIso n (capVerticalSwap n z) = z := by
    rw [g26NativeCapSwapIso_apply,capVerticalSwap_involutive]
  nth_rw 1 [← hBack]
  exact Metric.infDist_image (g26NativeCapSwapIso n).isometry

/-- Any genuine world nonflat point past the witness collar transports
to the ordinary sweep, preserving its frontier and nonflat properties. -/
theorem g26_world_nonflat_to_ordinarySweep {n : ℕ} {ι : Type*} {a C l c B : ℝ}
    (F : FrozenCapArray n ι a C)
    (hCollar : g26WitnessCenter n c (Fin.last n)+l/16 ≤ F.lo)
    (hExact : upperHalfSpace (n+1) ∪ g26CenteredCap (F.withG26Witness l c) B = F.withG26Witness l c)
    {x : Ambient (n+1+1)}
    (hx : x ∈ frontier (upperHalfSpace (n+1) ∪ g26WorldCap (F.withG26Witness l c) B))
    (hNo : ¬ HasFlatGerm (upperHalfSpace (n+1) ∪ g26WorldCap (F.withG26Witness l c) B) x) :
    let e := IsometryEquiv.addLeft (attenuationUnitCenter (n+1))
    let z := e.symm x
    F.lo < (dropLast z) (Fin.last n) →
      capVerticalSwap n z ∈ frontier F.domain ∧ ¬ HasFlatGerm F.domain (capVerticalSwap n z) := by
  intro e z hz
  let D := F.withG26Witness l c
  let S := g26NativeCapSwapIso n
  let V := {y : Ambient (n+1+1) | F.lo < (dropLast y) (Fin.last n)}
  have hV : IsOpen V := isOpen_lt continuous_const
    ((PiLp.continuous_apply 2 _ _).comp (continuous_dropLast (n+1)))
  have hImage : e '' D = upperHalfSpace (n+1) ∪ g26WorldCap D B := by
    have hD : upperHalfSpace (n+1) ∪ g26CenteredCap D B = D := hExact
    exact (congrArg (fun U : Set (Ambient (n+1+1)) ↦ e '' U) hD.symm).trans
      (g26WorldCap_phase_eq D B)
  have hxBack : e z = x := e.apply_symm_apply x
  have hZ : z ∈ frontier D := by
    rw [← hImage] at hx
    change x ∈ frontier (e.toHomeomorph '' D) at hx
    rw [← e.toHomeomorph.image_frontier,← hxBack] at hx
    exact e.injective.mem_set_image.mp hx
  have hNZ : ¬ HasFlatGerm D z := fun h ↦ hNo (hImage ▸ hxBack ▸ h.isometricImage e)
  have hLocal : D ∩ V = S ⁻¹' F.domain ∩ V := by
    ext y
    exact and_congr_left (fun hy ↦ F.withG26Witness_iff_sweep hCollar (le_of_lt hy))
  have hFr : frontier D ∩ V = frontier (S ⁻¹' F.domain) ∩ V := by
    rw [← frontier_inter_open_inter hV,hLocal,frontier_inter_open_inter hV]
  have hzFr := (show z ∈ frontier (S ⁻¹' F.domain) ∩ V from hFr ▸ ⟨hZ,hz⟩).1
  have hSwapImage : S '' F.domain = S ⁻¹' F.domain := by
    ext y
    obtain ⟨v,rfl⟩ := S.surjective y
    rw [S.injective.mem_set_image]
    change v ∈ F.domain ↔ S (S v) ∈ F.domain
    have hS : S (S v) = v := by
      change g26NativeCapSwapIso n (g26NativeCapSwapIso n v) = _
      simpa only [g26NativeCapSwapIso_apply] using capVerticalSwap_involutive n v
    rw [hS]
  change S z ∈ frontier F.domain ∧ ¬ HasFlatGerm F.domain (S z)
  constructor
  · change z ∈ frontier (S.toHomeomorph ⁻¹' F.domain) at hzFr
    rwa [← S.toHomeomorph.preimage_frontier] at hzFr
  · intro hY
    have hTrans := hY.isometricImage S
    have hS : S (S z) = z := by
      change g26NativeCapSwapIso n (g26NativeCapSwapIso n z) = _
      simpa only [g26NativeCapSwapIso_apply] using capVerticalSwap_involutive n z
    rw [hSwapImage,hS] at hTrans
    exact hNZ (hTrans.of_local_agreement hV hz hLocal)

/-- In any open positive affine branch, a genuine nonflat point of the
ordinary sweep has a genuinely nonflat old cutoff preimage. -/
theorem g26FrozenMicrocell_open_branch_old_nonflat
    {n : ℕ} {X J : Type*} [TopologicalSpace X] (G : ResetMotion (n+1) X J) (u : X)
    {K b : ℝ} (P : SweepPredecessorGeometry G u K b)
    (hK : 1 ≤ K) (hb : 0 ≤ b) (hb₁ : b ≤ 1/8) (hn : 0 < n) (m : ℕ)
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
      x ∈ frontier F.domain → ¬ HasFlatGerm F.domain x →
      z ∈ frontier (G.widthCutoff u m) ∧ ¬ HasFlatGerm (G.widthCutoff u m) z := by
  intro F p hBranch hp E z hxFront hxNo
  have hxSlice := (g26FrozenMicrocell_frontier_iff_positive_slice G u P hK hb hb₁ hn m hl c hW σ flip i x hx hp).mp hxFront
  have hzFront : z ∈ frontier (G.widthCutoff u m) := by
    change dropLast x ∈ E '' frontier (G.widthCutoff u m) at hxSlice
    obtain ⟨v,hv,he⟩ := hxSlice
    change E.symm (dropLast x) ∈ frontier (G.widthCutoff u m)
    rwa [← he,E.symm_apply_apply]
  refine ⟨hzFront,fun hzFlat ↦ ?_⟩
  obtain ⟨V,hV,hzV,L,hL,hTest⟩ := hzFlat.exists_affine_window
  obtain ⟨U,hU,hxU,M,hM,hLift⟩ := g26FrozenMicrocell_affine_germ_of_old_germ G u P
    hK hb hb₁ hn m hl c hW σ flip i x hx hV hzV hL hTest hI hxI hBranch hp (E.apply_symm_apply _).symm
  exact hxNo (HighSeedReference.HasFlatGerm.of_affine_window hxFront hU hxU hM hLift)

/-- The old nonflat observation radius is independent of the width
cutoff, even when the inverse physical amplitude is arbitrarily large. -/
theorem ResetMotion.nonflat_frontier_in_native_observation
    {n : ℕ} {X J : Type*} [TopologicalSpace X] (G : ResetMotion (n+1) X J) (u : X)
    {K b : ℝ} (P : SweepPredecessorGeometry G u K b) (hb : 0 ≤ b) (hn : 0 < n) (m : ℕ)
    {z : Ambient (n+1)} (hz : z ∈ frontier (G.widthCutoff u m))
    (hNo : ¬ HasFlatGerm (G.widthCutoff u m) z) : z ∈ ball 0 ((n+2:ℝ)*(b+1)+1) := by
  by_contra hOut
  obtain ⟨V,hV,hzV,hHeight,hEq⟩ := G.widthCutoff_germ_outside_native_observation u P hb hn m hz hOut
  let L : Ambient (n+1) →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last n)
  have hL : L ≠ 0 := by
    intro h
    have hZ := DFunLike.congr_fun h (EuclideanSpace.single (Fin.last n) (1:ℝ))
    simp [L,EuclideanSpace.single] at hZ
  apply hNo (HighSeedReference.HasFlatGerm.of_affine_window hz hV hzV hL ?_)
  intro y hy
  rw [hEq y hy]
  change 0 < y (Fin.last n) ↔ 0 < (y-z) (Fin.last n)
  rw [PiLp.sub_apply,hHeight,sub_zero]

end

end ABG5
