module

public import ABG5.G26NativeCutAtlas
public import ABG5.G26StaticNativeRecords
public import ABG5.HighSeedFlatGermAtlas

/-! Fixed physical records and the static alternative for the actual G26 frontier. -/

@[expose] public section

namespace ABG5

open Harmonic HighSeedReference Metric Set

noncomputable section

/-- Static labels occur only at the coarsest recorded scale. -/
def G26StaticCutLevel (k : ℕ) (l c : ℝ) : ℕ → Type
  | 0 => G26StaticNativeIndex (k+2) l c
  | _+1 => Empty

instance (k e : ℕ) (l c : ℝ) : Finite (G26StaticCutLevel k l c e) := by
  cases e
  · exact g26StaticNativeIndex_finite (k+2) l c
  · exact inferInstanceAs (Finite Empty)

/-- The literal centered root, microcell and witness records at level zero. -/
def G26NativeCutAtlas.static (k : ℕ) (l c : ℝ) : G26NativeCutAtlas k l where
  Index _ := G26StaticCutLevel k l c
  finite _ e := by
    cases e
    · exact Fintype.ofFinite _
    · exact inferInstanceAs (Fintype Empty)
  center _ := fun
    | 0 => fun i => (g26StaticCenteredRecord (k+2) l c i).center
    | _+1 => Empty.elim
  cut _ := fun
    | 0 => fun i => (g26StaticCenteredRecord (k+2) l c i).cut
    | _+1 => Empty.elim
  centerBound := ‖resetFrameBasePoint (g26WitnessCenter (k+2) c)‖
  norm_center_le _ e i := by
    cases e with
    | zero =>
      change G26StaticNativeIndex (k+2) l c at i
      rcases i with q | q | q
      · change ‖(0 : Space (k+1))‖ ≤ _; simp
      · change ‖(0 : Space (k+1))‖ ≤ _; simp
      · change ‖g26StaticWitnessPose (k+2) c 0‖ ≤ _
        simp [g26StaticWitnessPose]
    | succ _ => exact Empty.elim i
  overlap _ _ := by
    refine ⟨Nat.card (G26StaticNativeIndex (k+2) l c),fun _ e x ↦ ?_⟩
    cases e with
    | zero => exact Set.ncard_le_card _
    | succ _ =>
      refine (Set.ncard_le_card _).trans ?_
      change Nat.card Empty ≤ _
      simp

/-- One multiplier works for all static recording balls, even for points
of a root-wall cut just beyond the closed observation pyramid. -/
def g26StaticCutRadius (k : ℕ) (l B : ℝ) : ℝ :=
  max (k+5:ℝ) (((k+6:ℝ)*(1+B))/l)

theorem g26StaticCutRadius_pos (k : ℕ) (l B : ℝ) : 0 < g26StaticCutRadius k l B :=
  (by positivity : 0 < (k+5:ℝ)).trans_le (le_max_left _ _)

private theorem static_radius_witness (k : ℕ) (l B : ℝ) :
    ((k+2:ℕ):ℝ)+3 ≤ g26StaticCutRadius k l B := by
  have h : ((k+2:ℕ):ℝ)+3 = k+5 := by push_cast; ring
  rw [h]
  exact le_max_left _ _

/-- Read a verified level-zero static record from the native atlas.
Widening its ball does not change its genuine affine cut. -/
theorem g26StaticCutAtlas_record {k m : ℕ} {l c P R : ℝ} (hl : 0 < l) (hR : P ≤ R)
    (i : G26StaticNativeIndex (k+2) l c) {x : Space (k+1)}
    (hx : x ∈ (g26StaticCenteredRecord (k+2) l c i).carrier l P) :
    ∃ j : (G26NativeCutAtlas.static k l c).Index m 0,
      x ∈ ((G26NativeCutAtlas.static k l c).cut m 0 j).points ∩
        ball ((G26NativeCutAtlas.static k l c).center m 0 j) (R*terminalBlockSide l 0) :=
  ⟨i,hx.1,ball_subset_ball (mul_le_mul_of_nonneg_right hR (terminalBlockSide_pos hl 0).le) hx.2⟩

/-- A physical root-wall strip gives a genuine nearby point of the
centered static atlas's root-wall record. -/
theorem g26StaticCutAtlas_root_near {k m : ℕ} {l c B δ : ℝ} (hl : 0 < l) (hB : 0 ≤ B)
    (hδ : δ ≤ 1) {x : Space (k+1)} (hx : x ∈ closedThinPyramid 0 1 B)
    (i : Fin (k+3)) (hGap : pyramidWallGap 0 1 i x < δ) :
    ∃ j : (G26NativeCutAtlas.static k l c).Index m 0, ∃ z,
      z ∈ ((G26NativeCutAtlas.static k l c).cut m 0 j).points ∩
        ball ((G26NativeCutAtlas.static k l c).center m 0 j)
          (g26StaticCutRadius k l B * terminalBlockSide l 0) ∧
      dist x z < (1+B)*δ := by
  obtain ⟨s,z,hz,hDist⟩ := g26StaticRootRecord_near (show 0 < k+3 by omega) 0 hB hl hδ hx i hGap
  have hR : (((k+3:ℕ):ℝ)+3)*(1+B)/l ≤ g26StaticCutRadius k l B := by
    rw [show ((k+3:ℕ):ℝ)+3 = (k+6:ℝ) by push_cast; ring]
    exact le_max_right _ _
  obtain ⟨j,hj⟩ := g26StaticCutAtlas_record (m := m) (c := c) hl hR (.inl (i,s)) hz
  exact ⟨j,z,hj,hDist⟩

private theorem flat_of_horizontal_ball {n : ℕ} {D : Set (Ambient (n+1))} {x : Ambient (n+1)}
    (hx : x ∈ frontier D) {r : ℝ} (hr : 0 < r)
    (hD : ∀ y ∈ ball x r, y ∈ D ↔ 0 < y (Fin.last n)) : HasFlatGerm D x := by
  have hG : signedGerm D (upperHalfSpace n) x :=
    ⟨r,hr,by ext y; exact and_congr_left fun hy ↦ hD y hy⟩
  have hI : (IsometryEquiv.refl (Ambient (n+1))) '' upperHalfSpace n = upperHalfSpace n := image_id _
  refine ⟨IsometryEquiv.refl _,?_,?_⟩
  · simpa only [hI] using hG.mem_frontier_iff.mp hx
  · simpa only [hI] using hG

private theorem flat_of_affine_ball {n : ℕ} {D : Set (Ambient (n+1))} {x : Ambient (n+1)}
    (hx : x ∈ frontier D) {r : ℝ} (hr : 0 < r) {L : Ambient (n+1) →L[ℝ] ℝ} (hL : L ≠ 0)
    (hD : ∀ y ∈ ball x r, y ∈ D ↔ 0 < L (y-x)) : HasFlatGerm D x := by
  let T : TerminalAffineTest (n+1) := ⟨L,L x⟩
  have hT : x ∈ T.wall := sub_self _
  obtain ⟨pose,s,hs,hPose⟩ := exists_oriented_wall_pose (f := T) hL hT (ε := 1) one_ne_zero
  have hG : signedGerm D (pose '' upperHalfSpace n) x := by
    refine ⟨r,hr,?_⟩
    ext y
    obtain ⟨z,rfl⟩ := pose.surjective y
    apply and_congr_left
    intro hz
    rw [hD _ hz,pose.injective.mem_set_image,map_sub]
    have h := hPose z
    change 1*(L (pose z)-L x) = s*z (Fin.last n) at h
    rw [one_mul] at h
    rw [h,mul_pos_iff_of_pos_left hs]
    rfl
  exact ⟨pose,hG.mem_frontier_iff.mp hx,hG⟩

private theorem static_swap_basal {n : ℕ} (z : Ambient (n+1+1)) :
    dropLast (dropLast (capVerticalSwap n z)) = dropLast (dropLast z) := by
  apply WithLp.ofLp_injective 2
  funext k
  change z (Equiv.swap (Fin.last (n+1)) (Fin.last n).castSucc k.castSucc.castSucc) = z k.castSucc.castSucc
  rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last _) (fun he ↦
    Fin.castSucc_ne_last k (Fin.castSucc_injective _ he))]

private theorem static_swap_height {n : ℕ} (z : Ambient (n+1+1)) :
    capVerticalSwap n z (Fin.last n).castSucc = z (Fin.last (n+1)) := by
  change z (Equiv.swap (Fin.last (n+1)) (Fin.last n).castSucc (Fin.last n).castSucc) = _
  rw [Equiv.swap_apply_right]

private theorem static_amplitude_pos {lo hi w t : ℝ} (hw : 0 < w) :
    0 < capAmplitude lo hi w t ↔ lo < t ∧ t < hi := by
  unfold capAmplitude
  rw [lt_max_iff,or_iff_left (lt_irrefl _),lt_min_iff,and_iff_left (show (0:ℝ) < 1 by norm_num),
    div_pos_iff_of_pos_right hw,lt_min_iff,sub_pos,sub_pos]

private theorem static_amplitude_zero {lo hi w t : ℝ} (hw : 0 < w) (ht : t ≤ lo ∨ hi ≤ t) :
    capAmplitude lo hi w t = 0 := by
  have hp : 0 ≤ capAmplitude lo hi w t := le_max_right _ _
  apply le_antisymm _ hp
  apply le_of_not_gt
  intro h
  have h' := (static_amplitude_pos hw).mp h
  exact ht.elim h'.1.not_ge h'.2.not_ge

private theorem static_zero_amplitude_flat_at {n : ℕ} {ι : Type*} {a C : ℝ}
    (F : FrozenCapArray n ι a C) {z : Ambient (n+1+1)}
    (hp : capAmplitude F.lo F.hi F.width (capVerticalSwap n z (Fin.last (n+1))) = 0) :
    z ∈ capVerticalSwap n ⁻¹' F.domain ↔ 0 < z (Fin.last (n+1)) := by
  change (dropLast (capVerticalSwap n z) ∈ upperHalfSpace n ∨
    (0 < capAmplitude F.lo F.hi F.width (capVerticalSwap n z (Fin.last (n+1))) ∧ _)) ↔ _
  rw [hp]
  simp only [lt_self_iff_false,false_and,or_false]
  change 0 < capVerticalSwap n z (Fin.last n).castSucc ↔ _
  rw [static_swap_height]

private theorem static_zero_amplitude_frontier_height {n : ℕ} {ι : Type*} {a C : ℝ}
    (F : FrozenCapArray n ι a C) {z : Ambient (n+1+1)} (hz : z ∈ frontier F.domain)
    (hp : capAmplitude F.lo F.hi F.width (z (Fin.last (n+1))) = 0) :
    z (Fin.last n).castSucc = 0 := by
  let A (x : Ambient (n+1+1)) := capAmplitude F.lo F.hi F.width (x (Fin.last (n+1)))
  have hY : Continuous (fun x : Ambient (n+1+1) ↦ x (Fin.last (n+1))) := PiLp.continuous_apply 2 _ _
  have hA : Continuous A := ((((hY.sub continuous_const).min (continuous_const.sub hY)).div_const
    F.width).min continuous_const).max continuous_const
  let D := {x : Ambient (n+1+1) | -(F.radius*A x) ≤ x (Fin.last n).castSucc}
  have hD : IsClosed D := isClosed_le (continuous_const.mul hA).neg (PiLp.continuous_apply 2 _ _)
  have hSub : F.domain ⊆ D := by
    intro x h
    have ha : 0 ≤ A x := le_max_right _ _
    change -(F.radius*A x) ≤ x (Fin.last n).castSucc
    rcases h with h | ⟨_,i,v,hv,he⟩
    · exact (neg_nonpos.mpr (mul_nonneg F.radius_nonneg ha)).trans (show 0 < x (Fin.last n).castSucc from h).le
    · have hvn : |v (Fin.last n)| ≤ F.radius :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v _).trans (F.prototype_radius i v hv)
      have hxV : x (Fin.last n).castSucc = A x * v (Fin.last n) := by
        change dropLast x (Fin.last n) = _
        rw [he,PiLp.add_apply,F.center_height,zero_add,PiLp.smul_apply]
        rfl
      rw [hxV, mul_comm F.radius, ← mul_neg]
      exact mul_le_mul_of_nonneg_left (by linarith only [hvn,neg_abs_le (v (Fin.last n))]) ha
  have hLo := closure_minimal hSub hD (frontier_subset_closure hz)
  change -(F.radius*A z) ≤ z (Fin.last n).castSucc at hLo
  change A z = 0 at hp
  rw [hp,mul_zero,neg_zero] at hLo
  have hHi : z (Fin.last n).castSucc ≤ 0 := by
    apply le_of_not_gt
    intro h
    exact hz.2 (F.isOpen_domain.interior_eq.symm ▸ Or.inl h)
  exact le_antisymm hHi hLo

private theorem static_tip_mem {n : ℕ} {t : ℝ} {z : Ambient (n+1+1)}
    (ht : z (Fin.last (n+1)) = t) (hz : z (Fin.last n).castSucc = 0) :
    z ∈ terminalCapTipPlane (n := n) t := by
  rw [terminalCapTipPlane,mem_pyramidWallEdge_iff]
  simpa [horizontalLayer] using And.intro hz ht

/-- The static record and tip alternatives are in centered coordinates.
The transported tip set and positive predecessor branch retain the literal
old sweep coordinate order. -/
def G26StaticFrontierAlternative {k : ℕ} {A C : ℝ} {l c : ℝ}
    (F : FrozenCapArray (k+2) (g26CellIndices (k+2) l c) A C)
    (B : ℝ) (m : ℕ) (x : Space (k+1)) : Prop :=
  (∃ i : (G26NativeCutAtlas.static k l c).Index m 0,
      x ∈ ((G26NativeCutAtlas.static k l c).cut m 0 i).points ∩
        ball ((G26NativeCutAtlas.static k l c).center m 0 i)
          (g26StaticCutRadius k l B * terminalBlockSide l 0)) ∨
  (∃ s : Bool, capVerticalSwap (k+2) x ∈ terminalCapTipPlane (if s then F.hi else F.lo)) ∨
  let z := capVerticalSwap (k+2) x
  ∃ i : g26CellIndices (k+2) l c,
    dropLast (dropLast z) ∈ sweepMicrocell (g26LatticeOrigin (k+2)) l i ∧
    0 < capAmplitude F.lo F.hi F.width (z (Fin.last (k+3))) ∧ z ∈ frontier F.domain

/-- Every genuine nonflat point in the centered observation ball either
has a static record, is on an actual zero-amplitude tip, or belongs to
an open predecessor microcell with positive amplitude. -/
theorem g26StaticCutAtlas_nonflat {k m : ℕ} {A C l c B : ℝ}
    (F : FrozenCapArray (k+2) (g26CellIndices (k+2) l c) A C) (hl : 0 < l)
    (hFoot : ∀ t j, F.footprint t j = sweepMicrocell (g26LatticeOrigin (k+2)) l j)
    (hSep : g26WitnessCenter (k+2) c (Fin.last (k+2)) + l/16 < F.lo)
    {x : Space (k+1)} (hx : x ∈ frontier (F.withG26Witness l c))
    (hObs : x ∈ ball 0 ((k+6:ℝ)*(1+B))) (hNonflat : ¬ HasFlatGerm (F.withG26Witness l c) x) :
    G26StaticFrontierAlternative F B m x := by
  let n := k+2
  let e := g26StaticWitnessPose n c
  let v := e.symm x
  have he : e v = x := e.apply_symm_apply x
  by_cases hV : ‖NormalWitness.baseCoords v‖ ≤ l/16
  · have hx' : e v ∈ frontier (F.withG26Witness l c) := he.symm ▸ hx
    rcases g26StaticWitness_actual_classify F hl hSep hV hx' with ⟨i,hi⟩ |
        ⟨j,hj,hWall,r,hr,ε,hε,hGerm⟩
    · exact Or.inl (g26StaticCutAtlas_record hl (static_radius_witness k l B) (.inr (.inr i)) (he ▸ hi))
    · exfalso
      apply hNonflat
      let T := g26StaticWitnessTest (n+1) (1/2) (l/16) j
      have hε₀ : ε ≠ 0 := by rcases hε with he₁ | he₁ <;> rw [he₁] <;> norm_num
      refine flat_of_affine_ball hx hr (L := ε • T.linear) (smul_ne_zero hε₀ hj) (fun y hy ↦ ?_)
      have hy' : e.symm y ∈ ball v r := by
        simpa only [v,mem_ball,e.symm.dist_eq] using hy
      have hEq := hGerm (e.symm y) hy'
      change e (e.symm y) ∈ F.withG26Witness l c ↔ 0 < ε * T.eval (e.symm y) at hEq
      have hDiff : e.symm y-v = y-x := by
        have hyEq : resetFrameBasePoint (g26WitnessCenter n c)+e.symm y = y := e.apply_symm_apply y
        have hxEq : resetFrameBasePoint (g26WitnessCenter n c)+v = x := he
        conv_rhs => rw [← hyEq,← hxEq]
        abel
      rw [e.apply_symm_apply,T.eval_eq_sub hWall,hDiff] at hEq
      exact hEq
  have hOut : l/16 < ‖NormalWitness.baseCoords ((g26StaticWitnessPose n c).symm x)‖ := lt_of_not_ge hV
  have hSweep : x ∈ frontier (capVerticalSwap n ⁻¹' F.domain) :=
    (g26StaticWitness_outside_frontier F hOut).mp hx
  let swap := g26SweptCoordinateSwap (k+1)
  let z := capVerticalSwap n x
  have hSwap : capVerticalSwap n ⁻¹' frontier F.domain = frontier (capVerticalSwap n ⁻¹' F.domain) :=
    swap.toHomeomorph.preimage_frontier F.domain
  have hz : z ∈ frontier F.domain := show x ∈ capVerticalSwap n ⁻¹' frontier F.domain from hSwap.symm ▸ hSweep
  let t := z (Fin.last (n+1))
  by_cases hp : 0 < capAmplitude F.lo F.hi F.width t
  · by_cases hCell : ∃ i : g26CellIndices n l c, ∀ u : Fin n,
        |x u.castSucc.castSucc-sweepLatticeCenter (g26LatticeOrigin n) l i u| ≤ l/2
    · obtain ⟨i,hi⟩ := hCell
      by_cases hiOpen : dropLast (dropLast x) ∈ sweepMicrocell (g26LatticeOrigin n) l i
      · exact Or.inr (Or.inr ⟨i,by rwa [static_swap_basal],hp,hz⟩)
      · change ¬ (∀ u : Fin n, |x u.castSucc.castSucc-
          sweepLatticeCenter (g26LatticeOrigin n) l i u| < l/2) at hiOpen
        push Not at hiOpen
        obtain ⟨u,hu⟩ := hiOpen
        obtain ⟨s,hs⟩ := g26StaticMicrocellRecord_cut F hl hFoot hSweep i hi u (le_antisymm (hi u) hu)
        have hR : (((k+6:ℝ)*(1+B))/l) ≤ g26StaticCutRadius k l B := le_max_right _ _
        apply Or.inl
        apply g26StaticCutAtlas_record hl hR (.inr (.inl (i,u,s)))
        refine ⟨hs,?_⟩
        change x ∈ ball 0 ((((k+6:ℝ)*(1+B))/l)*terminalBlockSide l 0)
        simpa only [terminalBlockSide,resetOctadicSide,pow_zero,mul_one,div_mul_cancel₀ _ hl.ne'] using hObs
    · exfalso
      obtain ⟨r,hr,hD⟩ := g26StaticOuterFlat_actual F hFoot hOut (fun i hi ↦ hCell ⟨i,hi⟩)
      exact hNonflat (flat_of_horizontal_ball hx hr hD)
  · have hp' : capAmplitude F.lo F.hi F.width t = 0 :=
      le_antisymm (le_of_not_gt hp) (le_max_right _ _)
    have hHeight := static_zero_amplitude_frontier_height F hz hp'
    by_cases hLo : t = F.lo
    · exact Or.inr (Or.inl ⟨false,by simpa only [Bool.false_eq_true,ite_false] using static_tip_mem hLo hHeight⟩)
    by_cases hHi : t = F.hi
    · exact Or.inr (Or.inl ⟨true,by simpa only [ite_true] using static_tip_mem hHi hHeight⟩)
    have hStrict : t < F.lo ∨ F.hi < t := by
      have hEnds : ¬ (F.lo < t ∧ t < F.hi) := fun h ↦ hp ((static_amplitude_pos F.width_pos).mpr h)
      rcases not_and_or.mp hEnds with h | h
      · exact Or.inl ((le_of_not_gt h).lt_of_ne hLo)
      · exact Or.inr ((le_of_not_gt h).lt_of_ne fun heq ↦ hHi heq.symm)
    let Y (y : Space (k+1)) := (capVerticalSwap n y) (Fin.last (n+1))
    let S := {y | l/16 < ‖NormalWitness.baseCoords (e.symm y)‖} ∩ ({y | Y y < F.lo} ∪ {y | F.hi < Y y})
    have hB : Continuous (NormalWitness.baseCoords (d := n+1)) :=
      continuous_pi fun i ↦ PiLp.continuous_apply 2 _ i.castSucc
    have hY : Continuous Y := (PiLp.continuous_apply 2 _ _).comp (continuous_capVerticalSwap n)
    have hS : IsOpen S := (isOpen_lt continuous_const (hB.comp e.symm.continuous).norm).inter
      ((isOpen_lt hY continuous_const).union (isOpen_lt continuous_const hY))
    have hxS : x ∈ S := ⟨hOut,hStrict⟩
    obtain ⟨r,hr,hrS⟩ := Metric.isOpen_iff.mp hS x hxS
    exfalso
    apply hNonflat
    refine flat_of_horizontal_ball hx hr (fun y hy ↦ ?_)
    obtain ⟨hVO,hT⟩ := hrS hy
    change Y y < F.lo ∨ F.hi < Y y at hT
    have h0 := static_amplitude_zero F.width_pos (hT.imp le_of_lt le_of_lt)
    exact (g26StaticWitness_outside_mem F hVO).trans (static_zero_amplitude_flat_at F h0)

section LiteralRequest

variable {k : ℕ} {η₀ : ℝ} {cap₀ : Set (Space k)} {p₀ : Space k}
  {old : G26LiteralReferenceData k η₀ cap₀ p₀} {hOldThin : η₀ ≤ 1/8}

/-- The two literal cap endpoints are fixed before the old cutoff. -/
theorem G26SuccessorNativeRequest.static_tip_eq (R : G26SuccessorNativeRequest old hOldThin)
    (m : ℕ) (s : Bool) : (if s then (R.frozen m).hi else (R.frozen m).lo) =
      (if s then 1/2-R.w/4 else -(1/2)+R.w/4) := by
  cases s <;> rfl

/-- Pass the actual world nonflat point to the centered static alternative
using the same witnessed phase and literal shift as the native records. -/
theorem G26SuccessorNativeRequest.static_nonflat_world
    (R : G26SuccessorNativeRequest old hOldThin) (m : ℕ) {z : Space (k+1)}
    (hz : z ∈ frontier (upperHalfSpace (k+3) ∪
      g26WorldCap ((R.frozen m).withG26Witness (g26OctadicPitch R.q) (R.w/4)) R.B))
    (hzObs : z ∈ terminalRootObservation (k+2) R.η)
    (hN : ¬ HasFlatGerm (upperHalfSpace (k+3) ∪
      g26WorldCap ((R.frozen m).withG26Witness (g26OctadicPitch R.q) (R.w/4)) R.B) z) :
    G26StaticFrontierAlternative (R.frozen m) R.η m
      ((IsometryEquiv.addLeft (attenuationUnitCenter (k+3))).symm z) := by
  let l := g26OctadicPitch R.q
  let D := (R.frozen m).withG26Witness l (R.w/4)
  let E := upperHalfSpace (k+3) ∪ g26WorldCap D R.B
  let o := attenuationUnitCenter (k+3)
  let e := IsometryEquiv.addLeft o
  let x := e.symm z
  have hWorld : e '' D = E := by
    calc
      _ = e '' (upperHalfSpace (k+3) ∪ g26CenteredCap D R.B) :=
        congrArg (fun H : Set (Space (k+1)) ↦ e '' H) (R.witnessed_geometry m).2.1.symm
      _ = _ := g26WorldCap_phase_eq D R.B
  have hFrEq : e '' frontier D = frontier E := by
    change e.toHomeomorph '' frontier D = _
    rw [e.toHomeomorph.image_frontier]
    exact congrArg frontier hWorld
  have hx : x ∈ frontier D := by
    have hz' : e x ∈ e '' frontier D := by rw [e.apply_symm_apply,hFrEq]; exact hz
    exact e.injective.mem_set_image.mp hz'
  have hxObs : x ∈ ball 0 ((k+6:ℝ)*(1+R.η)) := by
    change dist z o < terminalRootRadius (k+2) R.η+1 at hzObs
    change dist (e.symm z) 0 < _
    rw [← e.dist_eq,e.apply_symm_apply,show e 0 = o by simp [e]]
    refine hzObs.trans_le ?_
    unfold terminalRootRadius
    push_cast
    nlinarith only [R.B_pos,R.B_lt_eta]
  have hxN : ¬ HasFlatGerm D x := by
    intro h
    apply hN
    have hi := h.exitSimilarity_image o one_pos (LinearIsometryEquiv.refl ℝ (Space (k+1)))
    have he : (exitSimilarity o one_pos (LinearIsometryEquiv.refl ℝ (Space (k+1))) :
        Space (k+1) → Space (k+1)) = e := by
      funext u
      simp [e,exitSimilarity_apply]
    rw [he,hWorld,e.apply_symm_apply] at hi
    exact hi
  have hl : 0 < l := resetOctadicSide_pos R.q
  have hs := R.witness_separated m
  have hSep : g26WitnessCenter (k+2) (R.w/4) (Fin.last (k+2)) + l/16 < (R.frozen m).lo := by
    change g26WitnessCenter (k+2) (R.w/4) (Fin.last (k+2))+3*(l/16) ≤ _ at hs
    linarith only [hl,hs]
  exact g26StaticCutAtlas_nonflat (R.frozen m) hl (fun _ _ ↦ rfl) hSep hx hxObs hxN

end LiteralRequest

end

end ABG5

#print axioms ABG5.G26NativeCutAtlas.static
#print axioms ABG5.g26StaticCutAtlas_root_near
#print axioms ABG5.g26StaticCutAtlas_nonflat
#print axioms ABG5.G26SuccessorNativeRequest.static_tip_eq
#print axioms ABG5.G26SuccessorNativeRequest.static_nonflat_world
