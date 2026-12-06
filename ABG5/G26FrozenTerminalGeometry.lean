module

public import ABG5.G26FrozenPrototype
public import ABG5.TiltedCentralLayout
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Signed terminal marks of the witnessed phase and their normalized site fits. -/

@[expose] public section

namespace ABG5

open Harmonic Metric Set
open scoped Pointwise

noncomputable section

variable {d n : ℕ}

namespace TiltedTerminalChart

/-- At each physical foot the frozen phase has the inside-positive germ
in the chart's Euclidean coordinates. -/
def InsidePositive (c : TiltedTerminalChart d) (D : Set (Ambient (d+1))) : Prop :=
  ∀ v ∈ c.patch, ∃ r > 0, ∀ z ∈ ball (resetFrameBasePoint v) r,
    c.pose z ∈ D ↔ 0 < z (Fin.last d)

theorem InsidePositive.inward {c : TiltedTerminalChart d} {D : Set (Ambient (d+1))}
    (hc : c.InsidePositive D) {v : Ambient d} (hv : v ∈ c.patch) :
    ∃ r > 0, ∀ t ∈ Ioo (0:ℝ) r, c.pose (down (resetFrameBasePoint v) (-t)) ∈ D := by
  obtain ⟨r,hr,h⟩ := hc v hv
  refine ⟨r,hr,fun t ht ↦ (h _ ?_).mpr ?_⟩
  · rw [mem_ball,resetFrame_normal_dist,abs_neg,abs_of_pos ht.1]
    exact ht.2
  · simpa [down_last,resetFrameBasePoint] using ht.1

theorem InsidePositive.frontier {c : TiltedTerminalChart d} {D : Set (Ambient (d+1))}
    (hc : c.InsidePositive D) : c.physicalPatch ⊆ frontier D := by
  rintro x ⟨v,hv,rfl⟩
  let p := resetFrameBasePoint v
  change c.pose p ∈ _root_.frontier D
  have hp : p (Fin.last d) = 0 := by simp [p,resetFrameBasePoint]
  obtain ⟨r,hr,h⟩ := hc v hv
  refine ⟨?_,fun hInt ↦ ?_⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    let t := min (r/2) (ε/2)
    have ht : 0 < t := lt_min (by positivity) (by positivity)
    have hDist : dist (down p (-t)) p = t := by
      rw [resetFrame_normal_dist,abs_neg,abs_of_pos ht]
    refine ⟨c.pose (down p (-t)),(h _ ?_).mpr ?_,?_⟩
    · rw [mem_ball,hDist]
      exact (min_le_left _ _).trans_lt (by linarith)
    · simpa [down_last,hp] using ht
    · rw [dist_comm,c.pose.dist_eq,hDist]
      exact (min_le_right _ _).trans_lt (by linarith)
  · have hz := (h p (mem_ball_self hr)).mp (interior_subset hInt)
    rwa [hp,lt_self_iff_false] at hz

/-- Transport a signed Euclidean chart by an ambient isometry. -/
def isometricImage (c : TiltedTerminalChart d) (e : Ambient (d+1) ≃ᵢ Ambient (d+1)) :
    TiltedTerminalChart d := { c with pose := c.pose.trans e }

theorem physicalPatch_isometricImage (c : TiltedTerminalChart d)
    (e : Ambient (d+1) ≃ᵢ Ambient (d+1)) :
    (c.isometricImage e).physicalPatch = e '' c.physicalPatch := by
  rw [physicalPatch,physicalPatch,image_image]
  rfl

theorem InsidePositive.isometricImage {c : TiltedTerminalChart d} {D : Set (Ambient (d+1))}
    (h : c.InsidePositive D) (e : Ambient (d+1) ≃ᵢ Ambient (d+1)) :
    (c.isometricImage e).InsidePositive (e '' D) := by
  intro v hv
  obtain ⟨r,hr,hl⟩ := h v hv
  refine ⟨r,hr,fun z hz ↦ ?_⟩
  change e (c.pose z) ∈ e '' D ↔ _
  rw [e.injective.mem_set_image]
  exact hl z hz

end TiltedTerminalChart

private theorem exists_orientedFrame (L : Ambient (d+1) →L[ℝ] ℝ) (hL : L ≠ 0) :
    ∃ (Q : Ambient (d+1) ≃ₗᵢ[ℝ] Ambient (d+1)) (s : ℝ), 0 < s ∧
      ∀ z, L (Q z) = s*z (Fin.last d) := by
  let u := (InnerProductSpace.toDual ℝ (Ambient (d+1))).symm L
  have hu : u ≠ 0 := by
    intro h
    apply hL
    simpa [u] using congrArg (InnerProductSpace.toDual ℝ (Ambient (d+1))) h
  have hNorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let v := ‖u‖⁻¹ • u
  have hv : ‖v‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hNorm),inv_mul_cancel₀ hNorm.ne']
  let S : Set (Fin (d+1)) := {Fin.last d}
  have hOrtho : Orthonormal ℝ (S.domRestrict (fun _ ↦ v)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subtype.ext (i.2.trans j.2.symm)
    rw [ite_eq_left hij]
    change @inner ℝ _ _ v v = 1
    rw [real_inner_self_eq_norm_mul_norm,hv,one_mul]
  obtain ⟨b,hb⟩ := hOrtho.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace_fin,Fintype.card_fin])
  have hLast := hb (Fin.last d) (mem_singleton _)
  have hu' : u = ‖u‖ • b (Fin.last d) := by
    rw [hLast,smul_smul,mul_inv_cancel₀ hNorm.ne',one_smul]
  refine ⟨b.repr.symm,‖u‖,hNorm,?_⟩
  intro z
  have hDual : @inner ℝ _ _ u (b.repr.symm z) = L (b.repr.symm z) := InnerProductSpace.toDual_symm_apply
  rw [← hDual]
  conv_lhs => rw [hu']
  rw [real_inner_smul_left,← OrthonormalBasis.repr_apply_apply,b.repr.apply_symm_apply]

private theorem norm_resetFrameBasePoint (v : Ambient d) : ‖resetFrameBasePoint v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq,Fin.sum_univ_castSucc]
  simp [resetFrameBasePoint]

/-- A signed chart on the actual sweep remains signed after the witness
is installed, provided its physical feet lie beyond the collar. -/
theorem FrozenCapArray.insidePositive_withG26Witness {ι : Type*} {a C l c : ℝ}
    (F : FrozenCapArray n ι a C) (chart : TiltedTerminalChart (n+1))
    (hCollar : g26WitnessCenter n c (Fin.last n)+l/16 ≤ F.lo)
    (hChart : chart.InsidePositive (capVerticalSwap n ⁻¹' F.domain))
    (hPos : ∀ v ∈ chart.patch, F.lo < (dropLast (chart.pose (resetFrameBasePoint v))) (Fin.last n)) :
    chart.InsidePositive (F.withG26Witness l c) := by
  intro v hv
  obtain ⟨r,hr,hInitial⟩ := hChart v hv
  let trans (z : Ambient (n+1+1)) := (dropLast (chart.pose z)) (Fin.last n)
  have hOpen : IsOpen {z | F.lo < trans z} := isOpen_lt continuous_const
    ((PiLp.continuous_apply 2 _ _).comp ((continuous_dropLast _).comp chart.pose.continuous))
  obtain ⟨s,hs,hBall⟩ := Metric.isOpen_iff.mp hOpen _ (hPos v hv)
  refine ⟨min r s,lt_min hr hs,fun z hz ↦ ?_⟩
  have hp : F.lo ≤ trans z := (show F.lo < trans z from hBall (ball_subset_ball (min_le_right _ _) hz)).le
  exact (F.withG26Witness_iff_sweep hCollar hp).trans
    (hInitial z (ball_subset_ball (min_le_left _ _) hz))

/-- The witnessed phase has actual, disjoint tilted charts centered at
every one of its prescribed affine windows. -/
theorem FrozenCapArray.exists_signed_witnessCharts {ι : Type*} {a C l c : ℝ}
    (F : FrozenCapArray n ι a C) (hl : 0 < l)
    (hCollar : g26WitnessCenter n c (Fin.last n) + 3*(l/16) ≤ F.lo)
    (i₀ : Fin (n+1)) :
    ∃ chart : Option (Fin (n+1)) → TiltedTerminalChart (n+1),
      (∀ i, (chart i).InsidePositive (F.withG26Witness l c)) ∧
      (∀ i, (chart i).patch = ball 0 (NormalWitness.windowRadius (l/16)/2)) ∧
      (∀ i, (chart i).pose 0 = resetFrameBasePoint (g26WitnessCenter n c) +
        NormalWitness.panelCenter (1/2) (l/16) i₀ i) ∧
      (∀ i z, z ∈ (chart i).physicalPatch → (dropLast z) (Fin.last n) < F.lo) ∧
      Pairwise fun i j ↦ Disjoint (chart i).physicalPatch (chart j).physicalPatch := by
  have hlp : 0 < l/16 := by positivity
  let r := NormalWitness.windowRadius (l/16)
  have hr : 0 < r := by dsimp [r,NormalWitness.windowRadius]; positivity
  have hL (i : Option (Fin (n+1))) : NormalWitness.panelLinear (1/2) i ≠ 0 := by
    intro h
    have hN := NormalWitness.panelLinear_verticalUnit (d := n+1) (1/2) i
    rw [h,zero_apply] at hN
    norm_num at hN
  choose Q s hs hQ using fun i ↦ exists_orientedFrame _ (hL i)
  let e := IsometryEquiv.addLeft (resetFrameBasePoint (g26WitnessCenter n c))
  let w (i : Option (Fin (n+1))) := NormalWitness.panelCenter (1/2) (l/16) i₀ i
  let chart (i : Option (Fin (n+1))) : TiltedTerminalChart (n+1) := {
    pose := ((Q i).toIsometryEquiv.trans (IsometryEquiv.addLeft (w i))).trans e
    patch := ball 0 (r/2)
    isOpen_patch := isOpen_ball
    patch_compl_nonempty := by
      refine ⟨EuclideanSpace.single (Fin.last n) r, fun h ↦ ?_⟩
      change dist (EuclideanSpace.single (Fin.last n) r) 0 < r/2 at h
      rw [dist_zero_right,EuclideanSpace.single,PiLp.norm_single,Real.norm_eq_abs,abs_of_pos hr] at h
      linarith }
  have pose_apply (i : Option (Fin (n+1))) (z : Ambient (n+1+1)) :
      (chart i).pose z = e (w i + Q i z) := rfl
  have hDist (i : Option (Fin (n+1))) (z : Ambient (n+1+1)) :
      dist (w i+Q i z) (w i) = ‖z‖ := by
    rw [dist_eq_norm,add_sub_cancel_left,(Q i).norm_map]
  have hWin (i : Option (Fin (n+1))) : (chart i).physicalPatch ⊆ e '' ball (w i) r := by
    rintro x ⟨v,hv,rfl⟩
    refine ⟨w i+Q i (resetFrameBasePoint v),?_,(pose_apply i _).symm⟩
    rw [mem_ball,hDist,norm_resetFrameBasePoint,← dist_zero_right]
    exact (mem_ball.mp (show v ∈ ball 0 (r/2) from hv)).trans (by linarith)
  refine ⟨chart,?_,fun _ ↦ rfl,?_,?_,?_⟩
  · intro i v hv
    have hv' : ‖resetFrameBasePoint v‖ < r/2 := by
      rw [norm_resetFrameBasePoint,← dist_zero_right]
      exact hv
    refine ⟨r/2,by positivity,fun z hz ↦ ?_⟩
    have hz' : w i + Q i z ∈ ball (w i) r := by
      rw [mem_ball,hDist]
      linarith [(dist_triangle z (resetFrameBasePoint v) 0), mem_ball.mp hz,
        dist_zero_right z,dist_zero_right (resetFrameBasePoint v)]
    rw [pose_apply, (F.withG26Witness_panel hl hCollar i₀ i hz').1]
    change (0 < NormalWitness.panelLinear (1/2) i (w i + Q i z - w i)) ↔ _
    rw [add_sub_cancel_left,hQ,mul_pos_iff_of_pos_left (hs i)]
  · intro i
    rw [pose_apply,map_zero,add_zero]
    rfl
  · intro i z hz
    obtain ⟨v,hv,rfl⟩ := hWin i hz
    have hN := NormalWitness.window_in_flat_collar hlp (1/2) i₀ i hv
    have hv' := (norm_le_pi_norm (NormalWitness.baseCoords v) (Fin.last n)).trans_lt hN
    rw [Real.norm_eq_abs] at hv'
    change (resetFrameBasePoint (g26WitnessCenter n c)+v) (Fin.last n).castSucc < F.lo
    simp only [PiLp.add_apply,resetFrameBasePoint,Fin.snoc_castSucc]
    change g26WitnessCenter n c (Fin.last n)+NormalWitness.baseCoords v (Fin.last n) < F.lo
    linarith [le_abs_self (NormalWitness.baseCoords v (Fin.last n))]
  · intro i j hij
    have hSub (i : Option (Fin (n+1))) : (chart i).physicalPatch ⊆ e '' ball (w i) (NormalWitness.affineRadius (l/16)) := by
      apply (hWin i).trans
      apply image_mono (ball_subset_ball _)
      dsimp [r,NormalWitness.windowRadius,NormalWitness.affineRadius]
      linarith
    exact Disjoint.mono (hSub i) (hSub j)
      ((Set.disjoint_image_iff e.injective).mpr (NormalWitness.affineWindows_disjoint hlp (1/2) i₀ hij))

/-- The cap's intrinsic thickness and signed chart germs suffice for
all normalized central aperture tests in the attenuation root. -/
theorem g26WorldCap_signedTerminalGeometry {C : Type*}
    {chart : C → TiltedTerminalChart (n+1)} {A : ℝ} {minLevel : ℕ}
    (D : Set (Ambient (n+1+1))) {B U b η : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hU : 0 < U) (hb : 0 < b) (hη : 0 ≤ η) (hBη : B < η)
    (hFit : b ≤ ((η-B)/(1+η))*A) (hDisk : (1+2*U)*(2*b) ≤ A)
    (hUniform : UniformPhaseModel (upperHalfSpace (n+1) ∪ g26CenteredCap D B) U)
    (hLocal : ∀ c, (chart c).InsidePositive (upperHalfSpace (n+1) ∪ g26WorldCap D B))
    (hDis : Pairwise fun c c' ↦ Disjoint (chart c).physicalPatch (chart c').physicalPatch) :
    let Sites := TiltedTerminalSite chart (frameUnitOpenCube (n+1))
      (IsometryEquiv.refl _) A minLevel
    (∀ s : Sites, (fun z ↦ s.centralCenter+s.width • s.centralTurn z) ''
      resetDoublePyramid (terminalUnitBase (n+1)) b = s.support b) ∧
    (∀ s : Sites, s.support b ⊆ resetDoublePyramid (frameUnitOpenCube (n+1)) η) ∧
    Pairwise (fun i j : Sites ↦ Disjoint (i.support b) (j.support b)) ∧
    (∀ (s : Sites) u, u ∈ resetDoublePyramid (sweepUnitBase (n+1)) b →
      (s.centralCenter+s.width • s.centralTurn u ∈ upperHalfSpace (n+1) ∪ g26WorldCap D B ↔
        u ∈ upperHalfSpace (n+1))) := by
  let hWorld := g26WorldCap_phase hUniform
  exact TiltedTerminalSite.centralPlacement_geometry_of_inward (Nat.succ_pos _) hA hU hb hη hBη
    hFit hDisk hWorld (fun c ↦ (hLocal c).frontier)
    (fun c z hz ↦ frontier_g26WorldCap_thin D hB hWorld.isOpen ((hLocal c).frontier hz))
    hDis (fun c v hv ↦ (hLocal c).inward hv)

/-- Every affine witness window gives its own signed mark in the physical
attenuation root by the exact cap identity. -/
theorem FrozenCapArray.exists_signed_worldWitnessCharts {ι : Type*} {a C l c B : ℝ}
    (F : FrozenCapArray n ι a C) (hl : 0 < l)
    (hCollar : g26WitnessCenter n c (Fin.last n) + 3*(l/16) ≤ F.lo)
    (i₀ : Fin (n+1))
    (hCap : upperHalfSpace (n+1) ∪ g26CenteredCap (F.withG26Witness l c) B = F.withG26Witness l c) :
    ∃ chart : Option (Fin (n+1)) → TiltedTerminalChart (n+1),
      (∀ i, (chart i).InsidePositive (upperHalfSpace (n+1) ∪ g26WorldCap (F.withG26Witness l c) B)) ∧
      (∀ i, (chart i).patch = ball 0 (NormalWitness.windowRadius (l/16)/2)) ∧
      (∀ i, (chart i).pose 0 = attenuationUnitCenter (n+1) +
        (resetFrameBasePoint (g26WitnessCenter n c) + NormalWitness.panelCenter (1/2) (l/16) i₀ i)) ∧
      Pairwise fun i j ↦ Disjoint (chart i).physicalPatch (chart j).physicalPatch := by
  obtain ⟨chart,hSide,hPatch,hCenter,_,hDis⟩ := F.exists_signed_witnessCharts hl hCollar i₀
  let e := IsometryEquiv.addLeft (attenuationUnitCenter (n+1))
  refine ⟨fun i ↦ (chart i).isometricImage e,?_,hPatch,?_,?_⟩
  · intro i
    have h := (hSide i).isometricImage e
    rw [← hCap,g26WorldCap_phase_eq] at h
    exact h
  · intro i
    change e ((chart i).pose 0) = _
    rw [hCenter]
    rfl
  · intro i j hij
    rw [TiltedTerminalChart.physicalPatch_isometricImage,TiltedTerminalChart.physicalPatch_isometricImage]
    exact (Set.disjoint_image_iff e.injective).mpr (hDis hij)

/-- Adjoining the explicit witness preserves all the supplied sweep charts.
Their physical patches are disjoint from every witness patch by the
strict transverse separation. -/
theorem FrozenCapArray.exists_signed_augmentedCharts {ι S : Type*} {a C l c : ℝ}
    (F : FrozenCapArray n ι a C) (hl : 0 < l)
    (hCollar : g26WitnessCenter n c (Fin.last n) + 3*(l/16) ≤ F.lo)
    (i₀ : Fin (n+1)) (sweep : S → TiltedTerminalChart (n+1))
    (hS : ∀ j, (sweep j).InsidePositive (capVerticalSwap n ⁻¹' F.domain))
    (hAbove : ∀ j x, x ∈ (sweep j).physicalPatch → F.lo < (dropLast x) (Fin.last n))
    (hDis : Pairwise fun i j ↦ Disjoint (sweep i).physicalPatch (sweep j).physicalPatch) :
    ∃ chart : S ⊕ Option (Fin (n+1)) → TiltedTerminalChart (n+1),
      (∀ j, chart (.inl j) = sweep j) ∧
      (∀ i, (chart i).InsidePositive (F.withG26Witness l c)) ∧
      Pairwise fun i j ↦ Disjoint (chart i).physicalPatch (chart j).physicalPatch := by
  obtain ⟨witness,hSign,_,_,hBelow,hWDis⟩ := F.exists_signed_witnessCharts hl hCollar i₀
  let chart := Sum.elim sweep witness
  have hOpp (i : S) (j : Option (Fin (n+1))) :
      Disjoint (sweep i).physicalPatch (witness j).physicalPatch := by
    refine Set.disjoint_left.mpr fun x hx hy ↦ ?_
    exact ((hAbove i x hx).trans (hBelow j x hy)).false
  refine ⟨chart,fun _ ↦ rfl,?_,?_⟩
  · intro j
    cases j with
    | inl j =>
        refine F.insidePositive_withG26Witness (sweep j) (by linarith) (hS j) fun v hv ↦ ?_
        exact hAbove j _ ⟨v,hv,rfl⟩
    | inr j => exact hSign j
  · intro i j hij
    cases i with
    | inl i =>
        cases j with
        | inl j => exact hDis (fun h ↦ hij (congrArg Sum.inl h))
        | inr j => exact hOpp i j
    | inr i =>
        cases j with
        | inl j => exact (hOpp j i).symm
        | inr j => exact hWDis (fun h ↦ hij (congrArg Sum.inr h))

end

end ABG5
