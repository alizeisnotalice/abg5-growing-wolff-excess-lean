module

public import ABG5.FrameTwoWidth
public import ABG5.PhysicalFrozenGain
public import ABG5.PhysicalResetCharts

/-!
# Projected planar flux of a positive partial frame box

Use the full partner's center line to find a boundary ball contained in
its projected cylinder. The partial child fits in a fixed enlargement
and, at its own pitch, in a tube about a fixed codimension-two outer edge.
-/

@[expose] public section

namespace ABG5

open Harmonic Metric MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The open ambient cylinder over the literal flat-coordinate frame box. -/
def frameCylinder (b : Box (Fin d)) : Set (Ambient (d+1)) :=
  {z | (dropLast z).ofLp ∈ frameInterior b}

theorem isOpen_frameCylinder (b : Box (Fin d)) : IsOpen (frameCylinder b) := by
  have he : frameCylinder b = ⋂ i : Fin d,
      {z : Ambient (d+1) | b.corner i < z i.castSucc ∧
        z i.castSucc < b.corner i + b.width i} := by
    ext z
    simp only [frameCylinder, frameInterior, mem_ofPred_eq, mem_iInter]
    rfl
  rw [he]
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i.castSucc)).inter
      (isOpen_lt (PiLp.continuous_apply 2 _ i.castSucc) continuous_const)

/-- The boundary over a projected call has height bounded by its own pitch. -/
def FrameHeightEnvelope [NeZero d] (D : Set (Ambient (d+1)))
    (η : ℝ) (b : Box (Fin d)) : Prop :=
  ∀ z ∈ frontier D ∩ frameCylinder b, |planarHeight z| ≤ η * pitch b

/-- A point on the boundary lies on the vertical line above any prescribed
horizontal location in an outward domain with a finite lower floor. -/
theorem exists_frontier_on_frame_vertical {D : Set (Ambient (d+1))}
    (hD : IsOpen D) (hUpper : upperHalfSpace d ⊆ D)
    {floor : ℝ} (hFloor : ∀ z ∈ D, floor ≤ planarHeight z)
    (p : Ambient d) :
    ∃ z ∈ frontier D, dropLast z = p := by
  let v : ℝ → Ambient (d+1) := fun t => horizontalLayer t p
  have hv : Continuous v := continuous_horizontalLayer.comp
    (continuous_id.prodMk continuous_const)
  have hline := isPreconnected_univ.image v hv.continuousOn
  have hUp : v 1 ∈ D := by
    apply hUpper
    change 0 < planarHeight (v 1)
    simp [v, planarHeight]
  have hLow : v (floor-1) ∉ closure D := by
    intro hz
    have hcl : closure D ⊆ {z | floor ≤ planarHeight z} :=
      closure_minimal hFloor (isClosed_Ici.preimage continuous_planarHeight)
    have h := hcl hz
    change floor ≤ planarHeight (v (floor-1)) at h
    simp [v, planarHeight] at h
    norm_num at h
  by_contra! h
  have hsub : v '' (univ : Set ℝ) ⊆ D ∪ (closure D)ᶜ := by
    rintro z ⟨t, _, rfl⟩
    have hfront : v t ∉ frontier D := fun hV => h (v t) hV (by
      change Harmonic.dropLast (horizontalLayer t p) = p
      simp)
    simpa only [compl_frontier_eq_union_interior, interior_compl, hD.interior_eq] using
      (show v t ∈ (frontier D)ᶜ from hfront)
  rcases hline.subset_or_subset hD isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) hsub with hInside | hOutside
  · exact hLow (subset_closure (hInside (mem_image_of_mem v (mem_univ _))))
  · exact (hOutside (mem_image_of_mem v (mem_univ 1))) (subset_closure hUp)

/-- The physical center of a full partner cube. -/
def frameFullCenter (b : Box (Fin d)) (s : ℝ) : Ambient d :=
  WithLp.toLp 2 fun i => b.corner i + s/2

private theorem frameFullCenter_mem {b : Box (Fin d)} {s : ℝ} (hs : 0 < s)
    (hFull : ∀ i, b.width i = s) :
    (frameFullCenter b s).ofLp ∈ frameInterior b := by
  intro i
  change b.corner i < b.corner i + s/2 ∧
    b.corner i + s/2 < b.corner i + b.width i
  rw [hFull i]
  constructor <;> linarith

private theorem ball_subset_frameCylinder {b : Box (Fin d)} {s : ℝ}
    (hFull : ∀ i, b.width i = s) {z : Ambient (d+1)}
    (hz : dropLast z = frameFullCenter b s) :
    ball z (s/4) ⊆ frameCylinder b := by
  intro x hx i
  have hs : dist x z < s/4 := hx
  have hcoord : z i.castSucc = b.corner i + s/2 :=
    congrArg (fun p : Ambient d => p i) hz
  have hd := (PiLp.dist_apply_le x z i.castSucc).trans_lt hs
  rw [Real.dist_eq, hcoord, abs_lt] at hd
  change b.corner i < x i.castSucc ∧ x i.castSucc < b.corner i + b.width i
  rw [hFull i]
  have hs' := dist_nonneg.trans_lt hs
  constructor <;> linarith

private theorem ambient_dist_le_horizontal_add_height (x y : Ambient (d+1)) :
    dist x y ≤ dist (dropLast x) (dropLast y) + |planarHeight x - planarHeight y| := by
  have hs : dist x y ^ 2 =
      dist (dropLast x) (dropLast y) ^ 2 + |planarHeight x - planarHeight y| ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_castSucc, EuclideanSpace.dist_sq_eq]
    simp only [Real.dist_eq, planarHeight]
    rfl
  nlinarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := dropLast x) (y := dropLast y),
    abs_nonneg (planarHeight x - planarHeight y),
    mul_nonneg (dist_nonneg (x := dropLast x) (y := dropLast y))
      (abs_nonneg (planarHeight x - planarHeight y))]

private def frameWallOrigin (i : Fin d) (wall : ℝ) : Ambient (d+1) :=
  horizontalLayer 0 (EuclideanSpace.single i wall)

/-- A horizontal wall strip and its height bound give one literal
codimension-two affine tube in the ambient Euclidean metric. -/
private theorem infDist_frameWall_le (x : Ambient (d+1)) (i : Fin d) (wall : ℝ) :
    infDist x (pyramidWallEdge (frameWallOrigin i wall) 0 i true) ≤
      |x i.castSucc - wall| + |planarHeight x| := by
  let a := x i.castSucc - wall
  let t := planarHeight x
  let y := x - (EuclideanSpace.single i.castSucc a + EuclideanSpace.single (Fin.last d) t)
  have hine : i.castSucc ≠ Fin.last d := by
    intro he
    exact (Nat.ne_of_lt i.isLt) (congrArg Fin.val he)
  have hLast : (frameWallOrigin i wall) (Fin.last d) = 0 := horizontalLayer_height _ _
  have hCoord : (frameWallOrigin i wall) i.castSucc = wall := by
    simp [frameWallOrigin, horizontalLayer, EuclideanSpace.single, Fin.snoc_castSucc]
  have hy : y ∈ pyramidWallEdge (frameWallOrigin i wall) 0 i true := by
    rw [mem_pyramidWallEdge_iff, hLast, hCoord]
    constructor <;> simp [y, a, t, planarHeight, PiLp.sub_apply, PiLp.add_apply,
      EuclideanSpace.single, hine, hine.symm]
  calc
    _ ≤ dist x y := infDist_le_dist_of_mem hy
    _ = ‖EuclideanSpace.single i.castSucc a + EuclideanSpace.single (Fin.last d) t‖ := by
      rw [dist_eq_norm, show x-y = EuclideanSpace.single i.castSucc a +
        EuclideanSpace.single (Fin.last d) t by simp [y]]
    _ ≤ _ := by
      simpa only [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, a, t] using
        norm_add_le (EuclideanSpace.single i.castSucc a) (EuclideanSpace.single (Fin.last d) t)

private theorem framePartialChild_fixed_outer_strip {b : Box (Fin d)} [NeZero d]
    (hs : 0 < pitch b) {large : ℝ}
    (hWidths : ∀ i, b.width i = pitch b ∨ b.width i = large)
    {j : Fin d → ℕ} (hj : framePartialChild b j) :
    ∃ i : Fin d, ∀ x ∈ frameCylinder (subdivide b j),
      b.corner i + large - frameWidthRemainder b large < x i.castSucc ∧
      x i.castSucc < b.corner i + large := by
  obtain ⟨i, hi⟩ := hj.2
  obtain ⟨_, _, hrem, hwall⟩ := framePartialChild_coordinate hs hWidths hj.1 i hi
  refine ⟨i, fun x hx => ?_⟩
  have hlo : (subdivide b j).corner i < x i.castSucc := (hx i).1
  have hhi : x i.castSucc < (subdivide b j).corner i + (subdivide b j).width i := (hx i).2
  exact ⟨by linarith, hwall ▸ hhi⟩

private theorem frame_flat_layer_dist (x y : Ambient d) :
    dist (horizontalLayer 0 x) (horizontalLayer 0 y) = dist x y := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_castSucc]
  simp [horizontalLayer]

private theorem frame_resetWall_le_descendant_side [NeZero d]
    {Q : Set (Ambient d)} (b : Box (Fin d)) (word : FrameWord (Fin d))
    (pose : Ambient (d+1) ≃ᵢ Ambient (d+1))
    (hPose : ∀ u, planarHeight (pose u) = planarHeight u)
    (hBase : (fun p : Ambient d => dropLast (pose (horizontalLayer 0 p))) '' Q ⊆
      {p | p.ofLp ∈ frameInterior (frameCubeAt b word)})
    {β : ℝ} {u : Ambient (d+1)} (hu : u ∈ resetDoublePyramid Q β) :
    resetWall Q u ≤ frameCubeSide b word := by
  let p := dropLast u
  have hp : p ∈ Q := by
    by_contra hp
    have hzero : resetWall Q u = 0 := infDist_zero_of_mem (show p ∈ Qᶜ from hp)
    change |u (Fin.last d)| < β*resetWall Q u at hu
    rw [hzero, mul_zero] at hu
    exact (not_lt_of_ge (abs_nonneg _)) hu
  let g (p : Ambient d) := dropLast (pose (horizontalLayer 0 p))
  let c := frameCubeAt b word
  have hg : (g p).ofLp ∈ frameInterior c := hBase (mem_image_of_mem g hp)
  let i : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  let q : Ambient d := WithLp.toLp 2 (Function.update (g p).ofLp i (c.corner i))
  have hq : q.ofLp ∉ frameInterior c := by
    intro h
    have hlt := (h i).1
    simp [q] at hlt
  let w := pose.symm (horizontalLayer 0 q)
  have hwPose : pose w = horizontalLayer 0 q := pose.apply_symm_apply _
  have hwHeight : planarHeight w = 0 := by
    rw [← hPose, hwPose, planarHeight, horizontalLayer_height]
  have hwFlat : horizontalLayer 0 (dropLast w) = w :=
    (horizontalLayer_zero _).trans (planeEmbed_dropLast_of_last_zero hwHeight)
  have hwOutside : dropLast w ∉ Q := by
    intro hw
    apply hq
    have hh := hBase (mem_image_of_mem g hw)
    have he : g (dropLast w) = q := by
      change dropLast (pose (horizontalLayer 0 (dropLast w))) = q
      rw [hwFlat, hwPose]
      exact dropLast_horizontalLayer _ _
    change (g (dropLast w)).ofLp ∈ frameInterior c at hh
    rwa [he] at hh
  have hpHeight : planarHeight (pose (horizontalLayer 0 p)) = 0 := by
    rw [hPose, planarHeight, horizontalLayer_height]
  have hpFlat : horizontalLayer 0 (g p) = pose (horizontalLayer 0 p) :=
    (horizontalLayer_zero _).trans (planeEmbed_dropLast_of_last_zero hpHeight)
  have hqDist : dist (g p) q = |g p i - c.corner i| := by
    rw [EuclideanSpace.dist_eq, Finset.sum_eq_single i]
    · simp [q, Real.dist_eq, Real.sqrt_sq_eq_abs]
    · intro a _ ha
      simp [q, Function.update_of_ne ha]
    · simp
  calc
    resetWall Q u ≤ dist p (dropLast w) := infDist_le_dist_of_mem hwOutside
    _ ≤ dist (horizontalLayer 0 p) w := by
      have hh := dropLast_dist_le (horizontalLayer 0 p) w
      change dist (Harmonic.dropLast (horizontalLayer 0 p)) (dropLast w) ≤ _ at hh
      simpa only [dropLast_horizontalLayer] using hh
    _ = dist (horizontalLayer 0 (g p)) (horizontalLayer 0 q) := by
      rw [hpFlat, ← hwPose, pose.dist_eq]
    _ = dist (g p) q := frame_flat_layer_dist _ _
    _ = |g p i - c.corner i| := hqDist
    _ ≤ frameCubeSide b word := by
      have h := hg i
      rw [abs_of_nonneg (sub_nonneg.mpr h.1.le)]
      have hUpper : g p i < c.corner i + frameCubeSide b word := h.2
      linarith

/-- Derive the literal height envelope from the thin reset support
geometry. Each subzero fluid point over the call is new and lies in a
chart based in a descendant raw cube. The chart's isometry preserves
height in the flat frame. Its aperture and the nonincreasing raw-cube
sides give the local depth bound, which extends to the boundary. -/
theorem frameHeightEnvelope_of_placed_thin_reset_charts [NeZero d]
    {F D : Set (Ambient (d+1))} (hD : IsOpen D) (hUpper : upperHalfSpace d ⊆ D)
    {η : ℝ} (hη : 0 ≤ η) (b : Box (Fin d)) (hs : 0 < pitch b)
    (hSources : ∀ z ∈ D ∩ frameCylinder b, planarHeight z < 0 →
      z ∉ F ∧ ∃ (word : FrameWord (Fin d)) (support : Set (Ambient (d+1))) (β : ℝ)
        (chart : ThinOutwardResetChart F D support β η),
        z ∈ support ∧
        (∀ u, planarHeight (chart.pose u) = planarHeight u) ∧
        (fun p : Ambient d => dropLast (chart.pose (horizontalLayer 0 p))) '' chart.base ⊆
          {p | p.ofLp ∈ frameInterior (frameCubeAt b word)}) :
    FrameHeightEnvelope D η b := by
  have hWidths (i : Fin d) : 0 ≤ b.width i :=
    hs.le.trans (Finset.inf'_le _ (Finset.mem_univ i))
  have hFluid (z : Ambient (d+1)) (hz : z ∈ D ∩ frameCylinder b) :
      -(η*pitch b) ≤ planarHeight z := by
    by_cases hh : planarHeight z < 0
    · obtain ⟨hzF, word, support, β, chart, hzS, hPose, hBase⟩ := hSources z hz hh
      rw [chart.support_eq] at hzS
      obtain ⟨u, hu, rfl⟩ := hzS
      have hw := (frame_resetWall_le_descendant_side b word chart.pose hPose hBase hu).trans
        (frameCubeSide_le_pitch hWidths word)
      rw [hPose]
      exact (neg_le_neg (mul_le_mul_of_nonneg_left hw hη)).trans (chart.thin u hu hz.1 hzF)
    · exact (neg_nonpos.mpr (mul_nonneg hη hs.le)).trans (le_of_not_gt hh)
  intro z hz
  have hzD : z ∉ D := by
    have h := hz.1
    rw [frontier, hD.interior_eq] at h
    exact h.2
  have hzHeight : planarHeight z ≤ 0 := le_of_not_gt fun h => hzD (hUpper h)
  rw [abs_of_nonpos hzHeight]
  apply neg_le.mp
  by_contra! h
  let V := frameCylinder b ∩ {x : Ambient (d+1) | planarHeight x < -(η*pitch b)}
  have hV : IsOpen V := (isOpen_frameCylinder b).inter
    (isOpen_lt continuous_planarHeight continuous_const)
  obtain ⟨x, hxV, hxD⟩ := mem_closure_iff.mp (frontier_subset_closure hz.1) V hV ⟨hz.2, h⟩
  exact (not_lt_of_ge (hFluid x ⟨hxD, hxV.1⟩)) hxV.2

/-- The planar flux of the unbounded projected cylinder is finite: the
actual flux is supported on the frontier in a finite height slab. -/
theorem frameCylinder_planarFlux_lt_top {D : Set (Ambient (d+1))}
    (hD : IsOpen D) (hUpper : upperHalfSpace d ⊆ D)
    {H : ℝ} (hLower : ∀ z ∈ D, -H ≤ planarHeight z) (b : Box (Fin d)) :
    planarEntranceMeasure hD (frameCylinder b) < ∞ := by
  let μ := planarEntranceMeasure hD
  let _ := (planarEntranceMeasure_distributionalFlux hD hUpper hLower).1
  let coord : Fin (d+1) → Set ℝ :=
    Fin.lastCases (Icc (-H) 0) (fun i => Icc (b.corner i) (b.corner i + b.width i))
  let P : Set (Ambient (d+1)) := WithLp.toLp 2 '' Set.pi univ coord
  have hP : IsCompact P := by
    refine (isCompact_univ_pi fun i => ?_).image (PiLp.continuous_toLp 2 _)
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [coord, Fin.lastCases_last] using (isCompact_Icc (a := -H) (b := 0))
    · simpa only [coord, Fin.lastCases_castSucc] using
        (isCompact_Icc (a := b.corner j) (b := b.corner j + b.width j))
  have hSub : frameCylinder b ∩ frontier D ⊆ P := by
    intro z hz
    have hfront := hz.2
    rw [frontier, hD.interior_eq] at hfront
    refine ⟨z.ofLp, fun k _ => ?_, WithLp.toLp_ofLp 2 z⟩
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simp only [coord, Fin.lastCases_last]
      change planarHeight z ∈ Icc (-H) 0
      have hcl : closure D ⊆ {x | -H ≤ planarHeight x} :=
        closure_minimal hLower (isClosed_Ici.preimage continuous_planarHeight)
      exact ⟨hcl hfront.1, le_of_not_gt (fun hp => hfront.2 (hUpper hp))⟩
    · simp only [coord, Fin.lastCases_castSucc]
      change z j.castSucc ∈ Icc (b.corner j) (b.corner j + b.width j)
      exact ⟨(hz.1 j).1.le, (hz.1 j).2.le⟩
  have hSupport : μ (frameCylinder b) = μ (frameCylinder b ∩ frontier D) :=
    measure_congr ((planarEntranceMeasure_ae_frontier hD hUpper hLower).mono
      (fun _ hz => ⟨fun hx => ⟨hx, hz⟩, And.left⟩))
  exact (hSupport.le.trans (measure_mono hSub)).trans_lt hP.measure_lt_top

/-- The actual planar flux of a positive partial box is bounded by its
partner's flux, with a power gain in the ratio of pitches. The full
partner has positive flux by its projected boundary ball. -/
theorem uniform_framePartialChild_planar_flux {n : ℕ} {K M τ η : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hη : 0 ≤ η) :
    ∃ B C γ : ℝ, 0 < B ∧ 0 < C ∧ 0 < γ ∧
      ∀ {D : Set (Ambient ((n+1)+1))} (hD : IsOpen D)
        (_hShape : OutwardPhaseModels (n+1) K M τ D)
        (b : Box (Fin (n+1))) (_hs : 0 < pitch b)
        (large : ℝ) (_hWidths : ∀ i, b.width i = pitch b ∨ b.width i = large)
        (j : Fin (n+1) → ℕ) (_hj : framePartialChild b j)
        (_hChild : FrameHeightEnvelope D η (subdivide b j))
        (_hPartner : FrameHeightEnvelope D η (subdivide b (framePartnerIndex b j))),
        0 < planarEntranceMeasure hD (frameCylinder (subdivide b (framePartnerIndex b j))) ∧
        planarEntranceMeasure hD (frameCylinder (subdivide b j)) ≤
          ENNReal.ofReal B *
            planarEntranceMeasure hD (frameCylinder (subdivide b (framePartnerIndex b j))) ∧
        planarEntranceMeasure hD (frameCylinder (subdivide b j)) ≤
          ENNReal.ofReal (C * (pitch (subdivide b j) / pitch b)^γ) *
            planarEntranceMeasure hD (frameCylinder (subdivide b (framePartnerIndex b j))) := by
  obtain ⟨T, γ, hT, hγ, hTube⟩ :=
    uniform_phase_planar_affine_tube_decay (n := n) hK hM hτ hτK
  obtain ⟨Q, hQ, hDouble⟩ :=
    planarEntranceMeasure_doubling_of_bilateral_phase_models (n+1) hK hM hτ hτK
  let A : ℝ := 2*Real.sqrt (n+1 : ℕ) + 2*η + 2
  have hA : 1+η ≤ A := by dsimp [A]; linarith [Real.sqrt_nonneg (n+1 : ℕ)]
  have hApos : 0 < A := by linarith
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (8*A) (show (1:ℝ) < 2 by norm_num)
  let B : ℝ := Q^J
  have hB : 0 < B := pow_pos hQ J
  refine ⟨B, T*B, γ, hB, mul_pos hT hB, hγ, ?_⟩
  intro D hD hShape b hs large hWidths j hj hChild hPartner
  let child := subdivide b j
  let partner := subdivide b (framePartnerIndex b j)
  let s := pitch b
  let r := pitch child
  let R := A*s
  have hwidth : ∀ i, partner.width i = s := framePartner_width_eq_pitch hs hj.1
  have hPitch : pitch partner = s := framePartner_pitch_eq hs hj.1
  obtain ⟨hr, hrs, hrem, _⟩ := framePartialChild_pitch_eq_remainder hs hWidths hj
  have hrem' : r = frameWidthRemainder b large := hrem
  have hr' : 0 < r := hrem'.symm ▸ hr
  have hrs' : r < s := hrem'.symm ▸ hrs
  have hR : 0 < R := mul_pos hApos hs
  obtain ⟨floor, hFloor⟩ := hShape.lower
  obtain ⟨z, hz, hzCenter⟩ := exists_frontier_on_frame_vertical hD hShape.upper hFloor
    (frameFullCenter partner s)
  have hzP : z ∈ frameCylinder partner := by
    change (dropLast z).ofLp ∈ frameInterior partner
    rw [hzCenter]
    exact frameFullCenter_mem hs hwidth
  have hzHeight : |planarHeight z| ≤ η*s := by
    have h := hPartner z ⟨hz, hzP⟩
    change |planarHeight z| ≤ η*pitch partner at h
    rwa [hPitch] at h
  have hInner : ball z (s/4) ⊆ frameCylinder partner :=
    ball_subset_frameCylinder hwidth hzCenter
  have hOuter : frameCylinder child ∩ frontier D ⊆ ball z R := by
    intro x hx
    have hBase := framePartner_interiors_euclidean_dist_le hs hj.1 hx.1 hzP
    have hVertical : |planarHeight x - planarHeight z| ≤ 2*η*s := by
      calc
        _ ≤ |planarHeight x| + |planarHeight z| := abs_sub _ _
        _ ≤ η*r + η*s := add_le_add (hChild x ⟨hx.2, hx.1⟩) hzHeight
        _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hrs'.le hη]
    have hdist := ambient_dist_le_horizontal_add_height x z
    change dist x z < A*s
    simp only [WithLp.toLp_ofLp, Fintype.card_fin] at hBase
    calc
      dist x z ≤ 2*s*Real.sqrt (n+1 : ℕ) + 2*η*s :=
        hdist.trans (add_le_add hBase hVertical)
      _ < A*s := by dsimp [A]; linarith
  let μ := planarEntranceMeasure hD
  have hLower : ∀ x ∈ D, -(-floor) ≤ planarHeight x := by simpa only [neg_neg] using hFloor
  let _ := (planarEntranceMeasure_distributionalFlux hD hShape.upper hLower).1
  have hSupport : μ (frameCylinder child) = μ (frameCylinder child ∩ frontier D) :=
    measure_congr ((planarEntranceMeasure_ae_frontier hD hShape.upper hLower).mono
      (fun _ hx ↦ ⟨fun hy ↦ ⟨hy, hx⟩, And.left⟩))
  have hIter (l : ℕ) :
      μ (ball z ((2:ℝ)^l*(s/4))) ≤ (ENNReal.ofReal Q)^l * μ (ball z (s/4)) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [pow_succ', pow_succ', mul_assoc (2:ℝ), mul_assoc]
      exact ((hDouble hD hShape.connected hShape.upper hLower hShape.localModels z hz
        ((2:ℝ)^l*(s/4)) (by positivity)).2).trans (mul_le_mul_right ih _)
  have hBigRadius : 2*R ≤ (2:ℝ)^J*(s/4) := by
    have hh := mul_le_mul_of_nonneg_right hJ.le (show 0 ≤ s/4 by positivity)
    dsimp [R]
    linarith
  have hBound : μ (ball z (2*R)) ≤ ENNReal.ofReal B * μ (frameCylinder partner) := by
    rw [show B = Q^J from rfl, ENNReal.ofReal_pow hQ.le]
    exact ((measure_mono (ball_subset_ball hBigRadius)).trans (hIter J)).trans
      (mul_le_mul_right (measure_mono hInner) _)
  have hPos : 0 < μ (frameCylinder partner) :=
    ((hDouble hD hShape.connected hShape.upper hLower hShape.localModels z hz
      (s/4) (by positivity)).1).trans_le (measure_mono hInner)
  have hUniform : μ (frameCylinder child) ≤ ENNReal.ofReal B * μ (frameCylinder partner) := by
    rw [hSupport]
    exact (measure_mono (hOuter.trans (ball_subset_ball (by linarith)))).trans hBound
  refine ⟨hPos, hUniform, ?_⟩
  obtain ⟨i, hStrip⟩ := framePartialChild_fixed_outer_strip hs hWidths hj
  let wall := b.corner i + large
  let u := (1+η)*r/R
  have hu : 0 < u := by dsimp [u]; positivity
  have huRat : u ≤ r/s := by
    have hu' : u = ((1+η)/A)*(r/s) := by
      dsimp [u, R]
      exact (mul_div_mul_comm (a := 1+η) (b := r) (c := A) (d := s))
    rw [hu']
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right ((div_le_one hApos).mpr hA) (by positivity : 0 ≤ r/s)
  have hu₁ : u < 1 := huRat.trans_lt ((div_lt_one hs).mpr hrs')
  let edge := pyramidWallEdge (frameWallOrigin i wall) 0 i true
  have hThin : frameCylinder child ∩ frontier D ⊆ entryTube edge (u*R) ∩ ball z R := by
    rintro x hx
    have hh := hStrip x hx.1
    have he : u*R = (1+η)*r := div_mul_cancel₀ _ hR.ne'
    refine ⟨?_, hOuter hx⟩
    change infDist x edge < u*R
    rw [he]
    have hgap : |x i.castSucc - wall| < r := by
      rw [abs_of_nonpos (by dsimp [wall]; linarith [hh.2])]
      dsimp [wall]
      rw [hrem']
      linarith [hh.1]
    exact (infDist_frameWall_le x i wall).trans_lt (by
      linarith [hChild x ⟨hx.2, hx.1⟩])
  have hFin : μ (entryTube edge (u*R) ∩ ball z R) ≠ ∞ :=
    measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne
  have hThinReal : μ.real (entryTube edge (u*R) ∩ ball z R) ≤
      T * u^γ * μ.real (ball z (2*R)) := by
    have he : pyramidWallOrigin (frameWallOrigin i wall) 0 i true = frameWallOrigin i wall := by
      simp [pyramidWallOrigin, EuclideanSpace.single]
    simpa only [edge, pyramidWallEdge, he] using
      hTube hD hShape (pyramidWallDirection i) (pyramidWallDirection_codim i)
        (frameWallOrigin i wall) z R hR u hu hu₁
  have hThinFlux : μ (entryTube edge (u*R) ∩ ball z R) ≤
      ENNReal.ofReal (T * u^γ) * μ (ball z (2*R)) := by
    have hh := ENNReal.ofReal_le_ofReal hThinReal
    rw [ofReal_measureReal hFin, ENNReal.ofReal_mul (by positivity : 0 ≤ T * u^γ),
      ofReal_measureReal measure_ball_lt_top.ne] at hh
    exact hh
  have hPower : T * u^γ * B ≤ (T*B) * (r/s)^γ := by
    calc
      _ = (T*B) * u^γ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu.le huRat hγ.le)
        (mul_nonneg hT.le hB.le)
  calc
    μ (frameCylinder child) = μ (frameCylinder child ∩ frontier D) := hSupport
    _ ≤ μ (entryTube edge (u*R) ∩ ball z R) := measure_mono hThin
    _ ≤ ENNReal.ofReal (T * u^γ) * μ (ball z (2*R)) := hThinFlux
    _ ≤ ENNReal.ofReal (T * u^γ) * (ENNReal.ofReal B * μ (frameCylinder partner)) :=
      mul_le_mul_right hBound _
    _ = ENNReal.ofReal (T * u^γ * B) * μ (frameCylinder partner) := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ T * u^γ), mul_assoc]
    _ ≤ ENNReal.ofReal ((T*B) * (r/s)^γ) * μ (frameCylinder partner) :=
      mul_le_mul_left (ENNReal.ofReal_le_ofReal hPower) _

end

end ABG5
