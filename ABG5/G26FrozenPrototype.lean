module

public import ABG5.G26FrozenWitnessGeometry
public import ABG5.CenteredAttenuationFrame

/-! The actual bounded open cap underlying the witnessed frozen successor. -/

@[expose] public section

namespace ABG5

open Harmonic Metric Set
open scoped Pointwise Topology

noncomputable section

variable {n : ℕ}

private theorem unitPyramid_mem_of_clearance {d : ℕ} (hd : 0 < d)
    {x : Ambient (d+1)} {δ b : ℝ} (_hδ : 0 < δ) (hb : 0 < b)
    (hCoords : ∀ i : Fin d, |x i.castSucc| ≤ 1/2-δ)
    (hHeight : |x (Fin.last d)| < b*δ) :
    x ∈ resetDoublePyramid (sweepUnitBase d) b := by
  have hNE : ((sweepUnitBase d)ᶜ).Nonempty := by
    obtain ⟨i⟩ := Fin.pos_iff_nonempty.mp hd
    refine ⟨WithLp.toLp 2 (fun _ : Fin d ↦ (1:ℝ)), fun h ↦ ?_⟩
    have he : |(1:ℝ)| < 1/2 := h i
    norm_num at he
  have hGap : δ ≤ resetWall (sweepUnitBase d) x := by
    apply (le_infDist hNE).mpr
    intro y hy
    have hY : ∃ i : Fin d, 1/2 ≤ |y i| := by
      by_contra! hh
      exact hy hh
    obtain ⟨i,hi⟩ := hY
    have hI := hCoords i
    have hdX : |y i - (dropLast x) i| ≤ dist (dropLast x) y := by
      rw [dist_comm (dropLast x) y, ← Real.dist_eq]
      exact PiLp.dist_apply_le y (dropLast x) i
    calc
      δ ≤ |y i|-|(dropLast x) i| := by change δ ≤ |y i|-|x i.castSucc|; linarith
      _ ≤ |y i - (dropLast x) i| := abs_sub_abs_le_abs_sub _ _
      _ ≤ _ := hdX
  exact hHeight.trans_le (mul_le_mul_of_nonneg_left hGap hb.le)

/-- Physically active lower sweep points remain in the inner collar of
the old microcell lattice and the actual transverse interval. -/
theorem g26FrozenMicrocell_lower_inside_unitPyramid
    {X J : Type*} [TopologicalSpace X] (G : ResetMotion (n+1) X J) (u : X)
    {K b : ℝ} (P : SweepPredecessorGeometry G u K b) (hK : 1 ≤ K)
    (hb : 0 ≤ b) (hb₁ : b ≤ 1/8) (hn : 0 < n) (m : ℕ)
    {l c W B : ℝ} (hl : 0 < l) (hc : 0 < c) (hW : 0 < W)
    (hB : 0 < B) (hFit : l*((n+2:ℝ)*(b+1)) < B*c)
    (σ : g26CellIndices n l c → Equiv.Perm (Fin n)) (flip : g26CellIndices n l c → Fin n → Bool) :
    let F := g26FrozenMicrocellArray G u P hK hb hb₁ hn m hl c hW σ flip
    (capVerticalSwap n ⁻¹' F.domain) \ upperHalfSpace (n+1) ⊆
      resetDoublePyramid (sweepUnitBase (n+1)) B := by
  intro F x hx
  let z := capVerticalSwap n x
  have hNonPos : x (Fin.last (n+1)) ≤ 0 := le_of_not_gt hx.2
  have hFloor := g26FrozenMicrocell_floor G u P hK hb hb₁ hn m hl c hW σ flip x hx.1
  have hL : |x (Fin.last (n+1))| < B*c := by
    rw [abs_of_nonpos hNonPos]
    exact (show -x (Fin.last (n+1)) ≤ l*((n+2:ℝ)*(b+1)) from by
      change -(l*((n+2:ℝ)*(b+1))) ≤ x (Fin.last (n+1)) at hFloor
      linarith).trans_lt hFit
  have hz : z ∈ F.domain := hx.1
  rcases hz with hFlat | ⟨ha,i,v,hv,he⟩
  · have hOld : 0 < z (Fin.last n).castSucc := hFlat
    have heq : z (Fin.last n).castSucc = x (Fin.last (n+1)) := by
      change x (Equiv.swap (Fin.last (n+1)) (Fin.last n).castSucc (Fin.last n).castSucc) =
        x (Fin.last (n+1))
      rw [Equiv.swap_apply_right]
    rw [heq] at hOld
    exact (hx.2 hOld).elim
  · have hs : dropLast z ∈ physicalCapSite F.centers F.prototypes
        (capAmplitude F.lo F.hi F.width) (z (Fin.last (n+1))) i := ⟨ha,v,hv,he⟩
    have hBase := F.supported _ i _ hs
    change dropLast (dropLast z) ∈ sweepMicrocell (g26LatticeOrigin n) l i at hBase
    refine unitPyramid_mem_of_clearance (Nat.succ_pos _) hc hB ?_ hL
    intro j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · have hP : 0 < min (z (Fin.last (n+1))-F.lo) (F.hi-z (Fin.last (n+1))) / F.width := by
        unfold capAmplitude at ha
        exact (lt_min_iff.mp ((lt_max_iff.mp ha).resolve_right (lt_irrefl _))).1
      have hV := lt_min_iff.mp ((div_pos_iff_of_pos_right F.width_pos).mp hP)
      have heq : z (Fin.last (n+1)) = x (Fin.last n).castSucc := by
        change x (Equiv.swap (Fin.last (n+1)) (Fin.last n).castSucc (Fin.last (n+1))) =
          x (Fin.last n).castSucc
        rw [Equiv.swap_apply_left]
      change 0 < z (Fin.last (n+1)) - (-(1/2)+c) ∧ 0 < (1/2-c)-z (Fin.last (n+1)) at hV
      rw [heq] at hV
      rw [abs_le]
      constructor <;> linarith [hV.1,hV.2]
    · have hK' := g26Microcell_inside_collared hl i hBase k
      change |z k.castSucc.castSucc| ≤ 1/2-c at hK'
      have heq : z k.castSucc.castSucc = x k.castSucc.castSucc := by
        change x (Equiv.swap (Fin.last (n+1)) (Fin.last n).castSucc k.castSucc.castSucc) =
          x k.castSucc.castSucc
        rw [Equiv.swap_apply_of_ne_of_ne]
        · exact Fin.castSucc_ne_last _
        · intro h
          exact (Fin.castSucc_ne_last k) (Fin.castSucc_injective _ h)
      rwa [heq] at hK'

/-- The placed witness contributes only inside the root wall margin
reserved for it. The upper half-space is deliberately kept outside this
bounded insertion. -/
theorem g26Witness_lower_inside_unitPyramid {d : ℕ} (hd : 0 < d)
    (center : Ambient d) {a ρ δ B : ℝ} (ha : 0 ≤ a) (hρ : 0 ≤ ρ)
    (hδ : 0 < δ) (hB : 0 < B)
    (hCoord : ∀ i : Fin d, |center i|+ρ ≤ 1/2-δ)
    (hHeight : a*ρ < B*δ) :
    ((fun z ↦ resetFrameBasePoint center+z) '' NormalWitness.fluid a ρ) \ upperHalfSpace d ⊆
      resetDoublePyramid (sweepUnitBase d) B := by
  intro x hx
  have hX := hx.1
  rw [← g26WitnessShear_epigraph_eq_witness] at hX
  have hY : -g26WitnessShear center a ρ (dropLast x) < x (Fin.last d) := hX
  have hNonPos : x (Fin.last d) ≤ 0 := le_of_not_gt hx.2
  have hNonzero : g26WitnessShear center a ρ (dropLast x) ≠ 0 := by linarith
  have hNorm : ‖(dropLast x-center).ofLp‖ < ρ := by
    by_contra! hNot
    apply hNonzero
    rw [g26WitnessShear,max_eq_right (sub_nonpos.mpr hNot),mul_zero]
  have hg : g26WitnessShear center a ρ (dropLast x) ≤ a*ρ :=
    mul_le_mul_of_nonneg_left (max_le (sub_le_self _ (norm_nonneg _)) hρ) ha
  refine unitPyramid_mem_of_clearance hd hδ hB ?_ ?_
  · intro i
    have hDiff : |(dropLast x) i-center i| ≤ ‖(dropLast x-center).ofLp‖ := by
      simpa [PiLp.sub_apply,Real.norm_eq_abs] using norm_le_pi_norm ((dropLast x-center).ofLp) i
    change |(dropLast x) i| ≤ 1/2-δ
    calc
      _ = |center i+((dropLast x) i-center i)| := by congr 1; ring
      _ ≤ |center i|+|(dropLast x) i-center i| := abs_add_le _ _
      _ ≤ |center i|+ρ := by linarith
      _ ≤ _ := hCoord i
  · rw [abs_of_nonpos hNonPos]
    linarith

/-- A frozen outward domain whose lower alteration fits the thin root
has an actual open bounded cap giving the same entire frozen domain. -/
theorem unitPyramid_cap_exact {d : ℕ} {D : Set (Ambient (d+1))} {B : ℝ}
    (hOpen : IsOpen D) (hUp : upperHalfSpace d ⊆ D)
    (hLow : D \ upperHalfSpace d ⊆ resetDoublePyramid (sweepUnitBase d) B) :
    let cap := D ∩ resetDoublePyramid (sweepUnitBase d) B
    IsOpen cap ∧ upperHalfSpace d ∪ cap = D := by
  intro cap
  refine ⟨hOpen.inter (isOpen_resetDoublePyramid _ _),?_⟩
  apply subset_antisymm (union_subset hUp inter_subset_left)
  intro x hx
  by_cases h : x ∈ upperHalfSpace d
  · exact Or.inl h
  · exact Or.inr ⟨hx,hLow ⟨hx,h⟩⟩

/-- Center of the pitch-sized tent in the left transverse collar. -/
def g26WitnessCenter (n : ℕ) (c : ℝ) : Ambient (n+1) :=
  horizontalLayer (-(1/2)+c/2) 0

/-- The collar accommodates both the tent footprint and its affine windows. -/
theorem g26WitnessCenter_clearance (n : ℕ) {l c : ℝ} (hl : 0 < l)
    (hlc : l ≤ c) (hc : c ≤ 1/4) :
    g26WitnessCenter n c (Fin.last n) + 3*(l/16) ≤ -(1/2)+c ∧
    ∀ i : Fin (n+1), |g26WitnessCenter n c i|+l/16 ≤ 1/2-c/4 := by
  constructor
  · rw [g26WitnessCenter,horizontalLayer_height]
    linarith
  · intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [g26WitnessCenter,horizontalLayer_height,abs_of_nonpos (by linarith)]
      linarith
    · change |Fin.snoc (α := fun _ : Fin (n+1) ↦ ℝ) ((0 : Ambient n).ofLp)
        (-(1/2)+c/2) j.castSucc|+l/16 ≤ 1/2-c/4
      rw [Fin.snoc_castSucc,PiLp.zero_apply,abs_zero]
      linarith

/-- The full frozen phase uses the actual transverse sweep and pitch-sized collar tent. -/
def FrozenCapArray.withG26Witness {ι : Type*} {a C : ℝ}
    (F : FrozenCapArray n ι a C) (l c : ℝ) : Set (Ambient (n+1+1)) :=
  capVerticalSwap n ⁻¹' F.domain ∪
    (fun z ↦ resetFrameBasePoint (g26WitnessCenter n c)+z) '' NormalWitness.fluid (1/2) (l/16)

theorem FrozenCapArray.isOpen_withG26Witness {ι : Type*} {a C : ℝ}
    (F : FrozenCapArray n ι a C) (l c : ℝ) : IsOpen (F.withG26Witness l c) := by
  apply IsOpen.union (F.isOpen_domain.preimage (continuous_capVerticalSwap n))
  apply (IsometryEquiv.addLeft (resetFrameBasePoint (g26WitnessCenter n c))).toHomeomorph.isOpenMap
  exact isOpen_lt ((NormalWitness.negativeTent_continuous (1/2) (l/16)).comp
    (continuous_pi fun j ↦ PiLp.continuous_apply 2 _ j.castSucc))
    (PiLp.continuous_apply 2 _ (Fin.last (n+1)))

/-- On the sweep side of the collar the witness does not change either phase. -/
theorem FrozenCapArray.withG26Witness_iff_sweep {ι : Type*} {a C l c : ℝ}
    (F : FrozenCapArray n ι a C)
    (hCollar : g26WitnessCenter n c (Fin.last n)+l/16 ≤ F.lo)
    {x : Ambient (n+1+1)} (hx : F.lo ≤ (dropLast x) (Fin.last n)) :
    x ∈ F.withG26Witness l c ↔ x ∈ capVerticalSwap n ⁻¹' F.domain := by
  have hDist : |(dropLast x) (Fin.last n)-g26WitnessCenter n c (Fin.last n)| ≤
      ‖(dropLast x-g26WitnessCenter n c).ofLp‖ := by
    simpa [PiLp.sub_apply,Real.norm_eq_abs] using
      norm_le_pi_norm ((dropLast x-g26WitnessCenter n c).ofLp) (Fin.last n)
  have hNorm : l/16 ≤ ‖(dropLast x-g26WitnessCenter n c).ofLp‖ := by
    linarith [le_abs_self ((dropLast x) (Fin.last n)-g26WitnessCenter n c (Fin.last n))]
  unfold FrozenCapArray.withG26Witness
  rw [← g26WitnessShear_epigraph_eq_witness,mem_union]
  refine or_iff_left_of_imp fun h ↦ F.upperHalfSpace_subset_swept ?_
  change -g26WitnessShear (g26WitnessCenter n c) (1/2) (l/16) (dropLast x) < x (Fin.last (n+1)) at h
  rwa [g26WitnessShear,max_eq_right (sub_nonpos.mpr hNorm),mul_zero,neg_zero] at h

/-- Each translated witness window sees the exact inside-positive affine
function of the tent, even after adjoining the complete swept array. -/
theorem FrozenCapArray.withG26Witness_panel {ι : Type*} {a C l c : ℝ}
    (F : FrozenCapArray n ι a C) (hl : 0 < l)
    (hCollar : g26WitnessCenter n c (Fin.last n) + 3*(l/16) ≤ F.lo)
    (i₀ : Fin (n+1)) (i : Option (Fin (n+1)))
    {x : Ambient (n+1+1)}
    (hx : x ∈ ball (NormalWitness.panelCenter (1/2) (l/16) i₀ i)
      (NormalWitness.windowRadius (l/16))) :
    let e := IsometryEquiv.addLeft (resetFrameBasePoint (g26WitnessCenter n c))
    (e x ∈ F.withG26Witness l c ↔
        0 < NormalWitness.panelLinear (1/2) i (x-NormalWitness.panelCenter (1/2) (l/16) i₀ i)) ∧
    (e x ∈ frontier (F.withG26Witness l c) ↔
        NormalWitness.panelLinear (1/2) i (x-NormalWitness.panelCenter (1/2) (l/16) i₀ i) = 0) := by
  intro e
  have hρ : 0 < l/16 := by positivity
  let S := NormalWitness.fluid (d := n+1) (1/2) (l/16)
  let V := F.withG26Witness l c
  let O := ball (NormalWitness.panelCenter (1/2) (l/16) i₀ i) (NormalWitness.windowRadius (l/16))
  have hAgree (z : Ambient (n+1+1)) (hz : z ∈ O) : e z ∈ V ↔ z ∈ S := by
    have hN := NormalWitness.window_in_flat_collar hρ (1/2) i₀ i hz
    have hX : (dropLast (e z)) (Fin.last n) ≤ F.lo := by
      have hp := (norm_le_pi_norm (NormalWitness.baseCoords z) (Fin.last n)).trans_lt hN
      rw [Real.norm_eq_abs] at hp
      change (resetFrameBasePoint (g26WitnessCenter n c)+z) (Fin.last n).castSucc ≤ F.lo
      rw [PiLp.add_apply]
      simp only [resetFrameBasePoint,Fin.snoc_castSucc]
      change g26WitnessCenter n c (Fin.last n)+NormalWitness.baseCoords z (Fin.last n) ≤ F.lo
      linarith [le_abs_self (NormalWitness.baseCoords z (Fin.last n))]
    change e z ∈ (capVerticalSwap n ⁻¹' F.domain) ∪ e '' S ↔ z ∈ S
    rw [mem_union,F.phase_flat_left _ hX,e.injective.mem_set_image]
    apply or_iff_right_of_imp
    intro h
    change 0 < (resetFrameBasePoint (g26WitnessCenter n c)+z) (Fin.last (n+1)) at h
    simp only [PiLp.add_apply,resetFrameBasePoint,Fin.snoc_last,zero_add] at h
    exact ((NormalWitness.negativeTent_height_bounds (by norm_num : (0:ℝ) ≤ 1/2)
      hρ.le (NormalWitness.baseCoords z)).2).trans_lt h
  have hLocal : (e ⁻¹' V) ∩ O = S ∩ O := by
    ext z
    exact and_congr_left fun hz ↦ hAgree z hz
  have hBoundary : e x ∈ frontier V ↔ x ∈ frontier S := by
    have he : e ⁻¹' frontier V = frontier (e ⁻¹' V) := e.toHomeomorph.preimage_frontier V
    change x ∈ e ⁻¹' frontier V ↔ _
    rw [he]
    have hf : frontier (e ⁻¹' V) ∩ O = frontier S ∩ O := by
      rw [← frontier_inter_open_inter (isOpen_ball : IsOpen O),hLocal,frontier_inter_open_inter isOpen_ball]
    exact ⟨fun h ↦ (show x ∈ frontier S ∩ O from hf ▸ ⟨h,hx⟩).1,
      fun h ↦ (show x ∈ frontier (e ⁻¹' V) ∩ O from hf.symm ▸ ⟨h,hx⟩).1⟩
  have hx' : x ∈ ball (NormalWitness.panelCenter (1/2) (l/16) i₀ i)
      (NormalWitness.affineRadius (l/16)) := by
    apply ball_subset_ball _ hx
    unfold NormalWitness.windowRadius NormalWitness.affineRadius
    linarith
  exact ⟨(hAgree x hx).trans (NormalWitness.fluid_iff_panel hρ (1/2) i₀ i hx'),
    hBoundary.trans (NormalWitness.frontier_iff_panel hρ (1/2) i₀ i hx')⟩

/-- Thin centered cap and its `[0,1]`-root translation describe the same
physical insertion used by the attenuation construction. -/
def g26CenteredCap {d : ℕ} (D : Set (Ambient (d+1))) (B : ℝ) : Set (Ambient (d+1)) :=
  D ∩ resetDoublePyramid (sweepUnitBase d) B

def g26WorldCap {d : ℕ} (D : Set (Ambient (d+1))) (B : ℝ) : Set (Ambient (d+1)) :=
  (fun z ↦ attenuationUnitCenter d+z) '' g26CenteredCap D B

theorem g26CenteredCap_eq_translate {d : ℕ} (D : Set (Ambient (d+1))) (B : ℝ) :
    g26CenteredCap D B = (fun z ↦ z-attenuationUnitCenter d) '' g26WorldCap D B := by
  unfold g26WorldCap
  rw [image_image,show (fun z ↦ attenuationUnitCenter d+z-attenuationUnitCenter d) = id from
    funext fun z ↦ add_sub_cancel_left _ _,image_id]

/-- The world root is precisely the base-plane translate of the centered phase. -/
theorem g26WorldCap_phase_eq {d : ℕ} (D : Set (Ambient (d+1))) (B : ℝ) :
    (IsometryEquiv.addLeft (attenuationUnitCenter d)) '' (upperHalfSpace d ∪ g26CenteredCap D B) =
      upperHalfSpace d ∪ g26WorldCap D B := by
  let e := IsometryEquiv.addLeft (attenuationUnitCenter d)
  have hu : e '' upperHalfSpace d = upperHalfSpace d := by
    ext x
    obtain ⟨z,rfl⟩ := e.surjective x
    rw [e.injective.mem_set_image]
    change 0 < z (Fin.last d) ↔ 0 < (attenuationUnitCenter d+z) (Fin.last d)
    simp only [PiLp.add_apply,attenuationUnitCenter,resetFrameBasePoint,Fin.snoc_last,zero_add]
  rw [image_union,hu]
  rfl

/-- The centered uniform phases transfer exactly to the world root. -/
theorem g26WorldCap_phase {d : ℕ} {D : Set (Ambient (d+1))} {B U : ℝ}
    (h : UniformPhaseModel (upperHalfSpace d ∪ g26CenteredCap D B) U) :
    UniformPhaseModel (upperHalfSpace d ∪ g26WorldCap D B) U := by
  let e := IsometryEquiv.addLeft (attenuationUnitCenter d)
  have hm := h.similarity_image (e := e.toHomeomorph) (a := 1) (by norm_num)
    (fun x y ↦ by rw [one_mul]; exact e.dist_eq x y)
  change UniformPhaseModel (e '' (upperHalfSpace d ∪ g26CenteredCap D B)) U at hm
  rw [g26WorldCap_phase_eq D B] at hm
  exact hm

theorem g26WorldCap_subset (D : Set (Ambient (n+1+1))) (B : ℝ) :
    g26WorldCap D B ⊆ resetDoublePyramid (frameUnitOpenCube (n+1)) B := by
  unfold g26WorldCap
  apply (image_mono (inter_subset_right : g26CenteredCap D B ⊆ _)).trans
  rw [← terminalUnitBase_eq_sweepUnitBase, image_translate_terminalUnitPyramid]

theorem g26CenteredCap_norm_bound (D : Set (Ambient (n+1+1))) {B : ℝ} (hB : 0 < B)
    {z : Ambient (n+1+1)} (hz : z ∈ g26CenteredCap D B) :
    ‖z‖ ≤ ((n+1:ℝ)+2)*(1+B) := by
  have h := closedThinPyramid_subset_ball (Nat.succ_pos n) (by norm_num) hB.le
    (unitResetDoublePyramid_subset_closedThin hB hz.2)
  simpa only [dist_zero_right,mul_one,Nat.cast_succ] using (mem_ball.mp h).le

theorem g26CenteredCap_compact_closure (D : Set (Ambient (n+1+1))) {B : ℝ} (hB : 0 < B) :
    IsCompact (closure (g26CenteredCap D B)) := by
  have hBound : g26CenteredCap D B ⊆ closedBall 0 (((n+1:ℝ)+2)*(1+B)) :=
    fun z hz ↦ by simpa only [mem_closedBall,dist_zero_right] using g26CenteredCap_norm_bound D hB hz
  exact (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
    (closure_minimal hBound isClosed_closedBall)

/-- At fixed collar and ramp, an actual octadic pitch fits any prescribed
thin aperture while leaving a nonempty constant-amplitude middle. -/
theorem exists_g26_octadic_pitch {b c W B : ℝ} (n : ℕ) (hb : 0 ≤ b)
    (hc : 0 < c) (hc' : c ≤ 1/4) (hW : 0 < W) (hB : 0 < B) :
    ∃ p : ℕ, 0 < p ∧ resetOctadicSide p ≤ c ∧
      resetOctadicSide p*((n+2:ℝ)*(b+1)) < B*c ∧ 2*W*resetOctadicSide p < 1-2*c := by
  let T := (n+2:ℝ)*(b+1)
  have hT : 0 < T := by dsimp [T]; positivity
  let δ := min c (min ((B*c)/T) ((1-2*c)/(2*W)))
  have hδ : 0 < δ := lt_min hc (lt_min (div_pos (mul_pos hB hc) hT)
    (div_pos (by linarith) (by positivity)))
  have hlim : Filter.Tendsto resetOctadicSide Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨p,hp⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hlim).2 δ hδ)
  have hP := hp (p+1) (Nat.le_succ _)
  refine ⟨p+1,by omega,(hP.trans_le (min_le_left _ _)).le,?_,?_⟩
  · exact (lt_div_iff₀ hT).mp (hP.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  · rw [mul_comm (2*W)]
    exact (lt_div_iff₀ (by positivity : 0 < 2*W)).mp
      (hP.trans_le ((min_le_right _ _).trans (min_le_right _ _)))

/-- A lower insertion fitting the open pyramid gives a weak wall bound
on every true frontier point, including horizontal points beyond the root. -/
theorem frontier_thin_of_resetDoublePyramid {d : ℕ} {D : Set (Ambient (d+1))}
    {Q : Set (Ambient d)} {B : ℝ}
    (hB : 0 ≤ B) (hOpen : IsOpen D) (hUp : upperHalfSpace d ⊆ D)
    (hLow : D \ upperHalfSpace d ⊆ resetDoublePyramid Q B)
    {z : Ambient (d+1)} (hz : z ∈ frontier D) :
    |z (Fin.last d)| ≤ B*resetWall Q z := by
  let P : Set (Ambient (d+1)) := {x | |x (Fin.last d)| ≤ B*resetWall Q x}
  let H : Set (Ambient (d+1)) := {x | 0 ≤ x (Fin.last d)}
  have hP : IsClosed P := isClosed_le (PiLp.continuous_apply 2 _ _).abs
    (continuous_const.mul ((continuous_infDist_pt _).comp (continuous_dropLast d)))
  have hH : IsClosed H := isClosed_le continuous_const (PiLp.continuous_apply 2 _ _)
  have hDP : D ⊆ H ∪ P := by
    intro x hx
    by_cases h : x ∈ upperHalfSpace d
    · exact Or.inl (show 0 < x (Fin.last d) from h).le
    · exact Or.inr (show |x (Fin.last d)| < B*resetWall Q x from hLow ⟨hx,h⟩).le
  rcases closure_minimal hDP (hH.union hP) (frontier_subset_closure hz) with h | h
  · have h' : ¬ 0 < z (Fin.last d) := by
      intro hp
      exact hz.2 (hOpen.interior_eq.symm ▸ hUp hp)
    rw [le_antisymm (le_of_not_gt h') (show 0 ≤ z (Fin.last d) from h),abs_zero]
    exact mul_nonneg hB infDist_nonneg
  · exact h

/-- Any open phase given by the centered cap inherits the root wall
bound in the physical attenuation coordinates. -/
theorem frontier_g26WorldCap_thin (D : Set (Ambient (n+1+1))) {B : ℝ} (hB : 0 ≤ B)
    (hOpen : IsOpen (upperHalfSpace (n+1) ∪ g26WorldCap D B))
    {z : Ambient (n+1+1)} (hz : z ∈ frontier (upperHalfSpace (n+1) ∪ g26WorldCap D B)) :
    |z (Fin.last (n+1))| ≤ B*resetWall (frameUnitOpenCube (n+1)) z := by
  exact frontier_thin_of_resetDoublePyramid hB hOpen subset_union_left
    (fun _ hx ↦ g26WorldCap_subset D B (hx.1.resolve_left hx.2)) hz

/-- Fixed ramp factor and uniformity bound exist before the pitch and
old cutoff are chosen. The concrete cap can fit any positive aperture. -/
theorem exists_g26_frozenPrototype
    {X J : Type*} [TopologicalSpace X] (G : ResetMotion (n+1) X J) (u : X)
    {K b : ℝ} (P : SweepPredecessorGeometry G u K b)
    (hK : 3 ≤ K) (hb : 0 ≤ b) (hb₁ : b ≤ 1/8) (hn : 0 < n) :
    ∃ (W₀ U : ℝ) (hW₀ : 0 < W₀), 3 ≤ U ∧
      ∀ (m : ℕ) {l c W B : ℝ} (hl : 0 < l) (hlc : l ≤ c) (hc : c ≤ 1/4)
        (hW : W₀ ≤ W) (_hB : 0 < B) (_hFit : l*((n+2:ℝ)*(b+1)) < B*c)
        (σ : g26CellIndices n l c → Equiv.Perm (Fin n))
        (flip : g26CellIndices n l c → Fin n → Bool),
        let D := (g26FrozenMicrocellArray G u P (by linarith) hb hb₁ hn m hl c
          (hW₀.trans_le hW) σ flip).withG26Witness l c
        let cap := g26CenteredCap D B
        IsOpen cap ∧ upperHalfSpace (n+1) ∪ cap = D ∧
          UniformPhaseModel (upperHalfSpace (n+1) ∪ cap) U := by
  obtain ⟨W₀,U,hW₀,hU,hPhases⟩ := exists_g26_witnessed_frozen_uniform G u P hK hb hb₁ hn
  refine ⟨W₀,U,hW₀,hU,?_⟩
  intro m l c W B hl hlc hc hW hB hFit σ flip D cap
  have hc₀ : 0 < c := hl.trans_le hlc
  have hW₁ := hW₀.trans_le hW
  let F := g26FrozenMicrocellArray G u P (by linarith) hb hb₁ hn m hl c hW₁ σ flip
  obtain ⟨hClear,hCoords⟩ := g26WitnessCenter_clearance n hl hlc hc
  have hModel : UniformPhaseModel D U := by
    apply hPhases m hl c hW σ flip (g26WitnessCenter n c)
      (show (1/2 : ℝ) ∈ Icc 0 1 from ⟨by norm_num,by norm_num⟩)
    linarith
  have hLow : D \ upperHalfSpace (n+1) ⊆ resetDoublePyramid (sweepUnitBase (n+1)) B := by
    intro x hx
    rcases hx.1 with h | h
    · exact g26FrozenMicrocell_lower_inside_unitPyramid G u P (by linarith) hb hb₁ hn m
        hl hc₀ hW₁ hB hFit σ flip ⟨h,hx.2⟩
    · have hT : 1 ≤ (n+2:ℝ)*(b+1) := by
        have hN : 1 ≤ (n+2:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
        exact one_le_mul_of_one_le_of_one_le hN (by linarith)
      have hL : l < B*c := (le_mul_of_one_le_right hl.le hT).trans_lt hFit
      exact g26Witness_lower_inside_unitPyramid (Nat.succ_pos _) (g26WitnessCenter n c)
        (by norm_num : (0:ℝ) ≤ 1/2) (by positivity : 0 ≤ l/16)
        (by positivity : 0 < c/4) hB hCoords (by linarith) ⟨h,hx.2⟩
  obtain ⟨hOpen,hExact⟩ := unitPyramid_cap_exact (F.isOpen_withG26Witness l c)
    (F.upperHalfSpace_subset_swept.trans subset_union_left) hLow
  exact ⟨hOpen,hExact,hExact ▸ hModel⟩

end

end ABG5
