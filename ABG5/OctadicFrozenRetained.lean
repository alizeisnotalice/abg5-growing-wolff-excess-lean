module

public import ABG5.OctadicPhysicalRaise
public import ABG5.VariablePhaseComparison

/-! Measured seams and counted retained-window covers for the fixed sweep. -/

@[expose] public section

namespace ABG5

open Harmonic MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology InnerProductSpace

noncomputable section

/-- The affine seam bound sums actual local tube flux through the overlap of
enlarged recording balls. The constant does not count the microcells. -/
theorem uniform_phase_recorded_seam_decay {n : ℕ} {K M τ H : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hH : 0 ≤ H) (o : Ambient ((n+1)+1)) {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ A γ : ℝ, 0 < A ∧ 0 < γ ∧
      ∀ {D : Set (Ambient ((n+1)+1))} (hD : IsOpen D)
        (_hShape : OutwardPhaseModels (n+1) K M τ D)
        (_hFloor : ∀ z ∈ D, -H ≤ planarHeight z)
        {I : Type*} [Fintype I]
        (V : I → Submodule ℝ (Ambient ((n+1)+1))) (_hCodim : ∀ i, 2 ≤ Module.finrank ℝ (V i)ᗮ)
        (a c : I → Ambient ((n+1)+1))
        (r : ℝ) (_hr : 0 < r) (_hBall : ∀ i, ball (c i) (2*r) ⊆ ball o R₀)
        (Q : ℕ) (_hOverlap : ∀ x, ({i | x ∈ ball (c i) (2*r)} : Set I).ncard ≤ Q)
        (u : ℝ) (_hu : 0 < u) (_hu₁ : u < 1),
      planarEntranceMeasure hD (⋃ i, entryTube {z | z-a i ∈ V i} (u*r) ∩ ball (c i) r) ≤
        ENNReal.ofReal (A*(Q:ℝ)*u^γ) := by
  obtain ⟨C, γ, hC, hγ, hTube⟩ := uniform_phase_planar_affine_tube_decay (n := n) hK hM hτ hτK
  obtain ⟨U, hU⟩ := uniform_planar_ball_mass_upper (n := n) (R := ‖o‖) hH (norm_nonneg _) hR₀
  let A := C*((U:ℝ)+1)
  refine ⟨A, γ, by positivity, hγ, ?_⟩
  intro D hD hS hLow I _ V hCodim a c r hr hBall Q hOverlap u hu hu₁
  let μ := planarEntranceMeasure hD
  let _ := (planarEntranceMeasure_distributionalFlux hD hS.upper hLow).1
  let Z := ball o R₀
  let W (i : I) := entryTube {z | z-a i ∈ V i} (u*r) ∩ ball (c i) r
  have hZf : μ Z ≠ ∞ := measure_ball_lt_top.ne
  have hCover : (⋃ i, W i) ⊆ Z := iUnion_subset fun i ↦
    inter_subset_right.trans ((ball_subset_ball (by linarith)).trans (hBall i))
  have hF := measure_ne_top_of_subset hCover hZf
  have hMass := recording_mass_sum_le_of_overlap μ (fun i ↦ ball (c i) (2*r)) Z
    measurableSet_ball hZf (fun _ ↦ measurableSet_ball) hBall Q hOverlap
  have hMU : μ.real Z ≤ (U:ℝ) := by
    simpa only [measureReal_def, ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top
      (hU hD hS.upper hLow o le_rfl)
  have hReal : μ.real (⋃ i, W i) ≤ A*(Q:ℝ)*u^γ := by
    calc
      _ ≤ ∑ i, μ.real (W i) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ i, C*u^γ*μ.real (ball (c i) (2*r)) := Finset.sum_le_sum (fun i _ ↦
        hTube hD hS (V i) (hCodim i) (a i) (c i) r hr u hu hu₁)
      _ = C*u^γ*∑ i, μ.real (ball (c i) (2*r)) := by rw [Finset.mul_sum]
      _ ≤ C*u^γ*((Q:ℝ)*μ.real Z) := mul_le_mul_of_nonneg_left hMass (by positivity)
      _ ≤ C*u^γ*((Q:ℝ)*((U:ℝ)+1)) := by gcongr; linarith
      _ = _ := by dsimp [A]; ring
  exact (ofReal_measureReal hF).symm.trans_le (ENNReal.ofReal_le_ofReal hReal)

/-- Uniformly bounded, nonempty retained patches in finitely many cells
admit a fixed number of observation slots per cell, even if the actual
frontier moves with the truncation depth. All centers belong to their patch. -/
theorem exists_fixed_retained_ball_cover {d : ℕ} {I : Type*}
    (P : ℕ → I → Set (Ambient d)) {R ρ : ℝ} (hR : 0 ≤ R) (hρ : 0 < ρ)
    (hP : ∀ m i, P m i ⊆ closedBall 0 R) (hne : ∀ m i, (P m i).Nonempty) :
    ∃ N : ℕ, ∃ c : ℕ → I → Fin N → Ambient d,
      (∀ m i j, c m i j ∈ P m i) ∧ ∀ m i, P m i ⊆ ⋃ j, ball (c m i j) ρ := by
  classical
  have hC (m : ℕ) (i : I) := exists_counted_ball_cover (o := 0) hR hρ (hP m i)
  choose T hT hCov hCount using hC
  let N := ⌈(2*R/(ρ/(d+1 : ℝ))+2)^d⌉₊
  have hN (m : ℕ) (i : I) : (T m i).card ≤ N :=
    Nat.cast_le.mp ((hCount m i).trans (Nat.le_ceil _))
  let E (m : ℕ) (i : I) := Fintype.equivFin (T m i)
  let c (m : ℕ) (i : I) (j : Fin N) :=
    if h : j.val < Fintype.card (T m i) then ((E m i).symm ⟨j.val,h⟩ : Ambient d)
    else (hne m i).choose
  refine ⟨N, c, ?_, ?_⟩
  · intro m i j
    unfold c
    split_ifs
    · exact hT m i _ ((E m i).symm _).property
    · exact (hne m i).choose_spec
  · intro m i x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hCov m i hx)
    let z := E m i ⟨y,hy⟩
    have hz : z.val < N := by
      apply z.isLt.trans_le
      simpa only [Fintype.card_coe] using hN m i
    refine mem_iUnion.mpr ⟨⟨z.val,hz⟩, ?_⟩
    change dist x (c m i ⟨z.val,hz⟩) < ρ
    unfold c
    split_ifs with h
    · simpa only [Fin.eta, z, Equiv.symm_apply_apply] using mem_ball.mp hxy
    · exact (h z.isLt).elim


/-- The midpoint of a fixed-pitch lattice cube in the basal coordinates. -/
def sweepLatticeCenter {n : ℕ} (base : Ambient n) (l : ℝ) (i : Grid n) : Ambient n :=
  WithLp.toLp 2 fun j ↦ base j + ((i j : ℝ)+1/2)*l

/-- The physical recording center at the midpoint of a cap transverse grid
segment and at zero vertical height, in last-vertical coordinates. -/
def sweepRecordingCenter {n : ℕ} (base : Ambient n) (t l : ℝ)
    (i : Grid n) (j : ℤ) : Ambient ((n+1)+1) :=
  horizontalLayer 0 (horizontalLayer (t+((j:ℝ)+1/2)*l) (sweepLatticeCenter base l i))

@[simp] theorem sweepRecordingCenter_base {n : ℕ} (base : Ambient n) (t l : ℝ)
    (i : Grid n) (j : ℤ) (k : Fin n) :
    sweepRecordingCenter base t l i j k.castSucc.castSucc = sweepLatticeCenter base l i k := by
  simp [sweepRecordingCenter, horizontalLayer]

@[simp] theorem sweepRecordingCenter_trans {n : ℕ} (base : Ambient n) (t l : ℝ)
    (i : Grid n) (j : ℤ) :
    sweepRecordingCenter base t l i j (Fin.last n).castSucc = t+((j:ℝ)+1/2)*l := by
  simp [sweepRecordingCenter, horizontalLayer]

@[simp] theorem sweepRecordingCenter_height {n : ℕ} (base : Ambient n) (t l : ℝ)
    (i : Grid n) (j : ℤ) : sweepRecordingCenter base t l i j (Fin.last (n+1)) = 0 :=
  horizontalLayer_height ..

/-- Different regular microcell records are separated by the pitch,
irrespective of the cap truncation or of the number of records. -/
theorem sweepRecordingCenter_separated {n : ℕ} (base : Ambient n) (t : ℝ)
    {l : ℝ} (hl : 0 < l) {i j : Grid n × ℤ} (hij : i ≠ j) :
    l ≤ dist (sweepRecordingCenter base t l i.1 i.2) (sweepRecordingCenter base t l j.1 j.2) := by
  have hcoord (k : Fin ((n+1)+1)) :=
    (show |(sweepRecordingCenter base t l i.1 i.2) k -
      (sweepRecordingCenter base t l j.1 j.2) k| ≤ _ by
      simpa only [Real.dist_eq] using
        PiLp.dist_apply_le (sweepRecordingCenter base t l i.1 i.2)
          (sweepRecordingCenter base t l j.1 j.2) k)
  have hInt {a b : ℤ} (h : a ≠ b) : (1:ℝ) ≤ |(a:ℝ)-(b:ℝ)| := by
    rw [← Int.cast_sub, ← Int.cast_abs]
    exact_mod_cast (Int.one_le_abs (sub_ne_zero.mpr h))
  by_cases h : i.1 = j.1
  · have hne : i.2 ≠ j.2 := fun h' ↦ hij (Prod.ext h h')
    have hh := hcoord ((Fin.last n).castSucc)
    simp only [sweepRecordingCenter_trans] at hh
    rw [show (t+((i.2:ℝ)+1/2)*l)-(t+((j.2:ℝ)+1/2)*l) = ((i.2:ℝ)-(j.2:ℝ))*l by ring,
      abs_mul, abs_of_pos hl] at hh
    have := mul_le_mul_of_nonneg_right (hInt hne) hl.le
    rw [one_mul] at this
    exact this.trans hh
  · obtain ⟨k,hk⟩ : ∃ k : Fin n, i.1 k ≠ j.1 k := Function.ne_iff.mp h
    have hh := hcoord k.castSucc.castSucc
    simp only [sweepRecordingCenter_base, sweepLatticeCenter, WithLp.ofLp_toLp] at hh
    rw [show (base k+((i.1 k:ℝ)+1/2)*l)-(base k+((j.1 k:ℝ)+1/2)*l) =
      ((i.1 k:ℝ)-(j.1 k:ℝ))*l by ring, abs_mul, abs_of_pos hl] at hh
    have := mul_le_mul_of_nonneg_right (hInt hk) hl.le
    rw [one_mul] at this
    exact this.trans hh

/-- Every point over a closed recording cell with height error at most a
pitch lies in the larger physical recording ball. -/
theorem mem_sweepRecordingBall {n : ℕ} {base : Ambient n} {t l : ℝ}
    (hl : 0 < l) {i : Grid n} {j : ℤ} {x : Ambient ((n+1)+1)}
    (hBase : ∀ k : Fin n,
      |x k.castSucc.castSucc - sweepLatticeCenter base l i k| ≤ l/2)
    (hTrans : |x (Fin.last n).castSucc-(t+((j:ℝ)+1/2)*l)| ≤ l/2)
    (hHeight : |planarHeight x| ≤ l) :
    x ∈ ball (sweepRecordingCenter base t l i j) ((n+3 : ℝ)*l) := by
  have hcoord (k : Fin ((n+1)+1)) :
      |x k - sweepRecordingCenter base t l i j k| ≤ l := by
    refine Fin.lastCases ?_ (fun k ↦ Fin.lastCases ?_ (fun a ↦ ?_) k) k
    · simpa only [sweepRecordingCenter_height, sub_zero, planarHeight] using hHeight
    · rw [sweepRecordingCenter_trans]
      exact hTrans.trans (by linarith)
    · rw [sweepRecordingCenter_base]
      exact (hBase a).trans (by linarith)
  rw [mem_ball]
  let z := sweepRecordingCenter base t l i j
  have hsq : dist x z ^ 2 ≤ ((n+1)+1 : ℕ)*l^2 := by
    rw [EuclideanSpace.dist_sq_eq]
    calc
      _ ≤ ∑ _k : Fin ((n+1)+1), l^2 := Finset.sum_le_sum fun k _ ↦ by
        rw [Real.dist_eq]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcoord k) _
      _ = _ := by simp
  have hn : ((n:ℝ)+2) < (n+3:ℝ)^2 := by nlinarith [sq_nonneg (n:ℝ)]
  push_cast at hsq
  nlinarith [mul_lt_mul_of_pos_right hn (sq_pos_of_pos hl),
    mul_pos (show 0 < (n+3:ℝ) by positivity) hl]

/-- Assign a point of the finite cap interval to the transverse grid
segment at the same physical microcell pitch. -/
theorem exists_sweepTransverse_index {t l lo hi u : ℝ}
    (hl : 0 < l) (hlo : lo ≤ u) (hhi : u ≤ hi) :
    ∃ j : Finset.Icc ⌊(lo-t)/l⌋ ⌊(hi-t)/l⌋,
      |u-(t+((j.val:ℝ)+1/2)*l)| ≤ l/2 := by
  let j := ⌊(u-t)/l⌋
  refine ⟨⟨j, Finset.mem_Icc.mpr ⟨Int.floor_le_floor (div_le_div_of_nonneg_right
    (sub_le_sub_right hlo _) hl.le), Int.floor_le_floor (div_le_div_of_nonneg_right
    (sub_le_sub_right hhi _) hl.le)⟩⟩, ?_⟩
  have h₁ := (le_div_iff₀ hl).mp (Int.floor_le ((u-t)/l))
  have h₂ := (div_lt_iff₀ hl).mp (Int.lt_floor_add_one ((u-t)/l))
  dsimp [j]
  rw [abs_le]
  constructor <;> nlinarith only [h₁,h₂]

/-- A lateral strip with the wall-depth inequality is inside the affine
edge tube in the physical recording ball. -/
theorem sweep_lateral_strip_recorded {n : ℕ} {base : Ambient n} {t l lo hi u : ℝ}
    (hl : 0 < l) {i : Grid n} {x : Ambient ((n+1)+1)}
    (hBase : ∀ k : Fin n,
      |x k.castSucc.castSucc - sweepLatticeCenter base l i k| ≤ l/2)
    (hlo : lo ≤ x (Fin.last n).castSucc) (hhi : x (Fin.last n).castSucc ≤ hi)
    (k : Fin n)
    (hWall : pyramidWallGap (sweepRecordingCenter base t l i 0) l k.castSucc x < u*l)
    (hHeight : |planarHeight x| ≤
      pyramidWallGap (sweepRecordingCenter base t l i 0) l k.castSucc x/8) :
    ∃ j : Finset.Icc ⌊(lo-t)/l⌋ ⌊(hi-t)/l⌋, ∃ e : Bool,
      x ∈ entryTube (pyramidWallEdge (sweepRecordingCenter base t l i j) l k.castSucc e)
        ((1+1/8)*u*l) ∩ ball (sweepRecordingCenter base t l i j) ((n+3 : ℝ)*l) := by
  obtain ⟨j,hj⟩ := exists_sweepTransverse_index (t := t) hl hlo hhi
  let z := sweepRecordingCenter base t l i j
  have hg : pyramidWallGap z l k.castSucc x =
      pyramidWallGap (sweepRecordingCenter base t l i 0) l k.castSucc x := by simp [z, pyramidWallGap]
  have hHeight' : pyramidHeight z x = |planarHeight x| := by simp [z, pyramidHeight, planarHeight]
  have hHL : |planarHeight x| ≤ l := by
    have hh : pyramidWallGap z l k.castSucc x ≤ l/2 := sub_le_self _ (abs_nonneg _)
    rw [← hg] at hHeight
    linarith
  -- Only the selected coordinate wall is used for this tube.
  let v := x k.castSucc.castSucc - z k.castSucc.castSucc
  let e := decide (0 ≤ v)
  have hdist :
      |x k.castSucc.castSucc - (z k.castSucc.castSucc + (if e then l/2 else -(l/2)))| =
        pyramidWallGap z l k.castSucc x := by
    have hi := hBase k
    have hbase : z k.castSucc.castSucc = sweepLatticeCenter base l i k := by simp [z]
    rw [← hbase] at hi
    change |v| ≤ l/2 at hi
    change |x k.castSucc.castSucc - (z k.castSucc.castSucc +
      (if e then l/2 else -(l/2)))| = l/2 - |v|
    split_ifs with he
    · have hv : 0 ≤ v := of_decide_eq_true he
      have hvl : v ≤ l/2 := (le_abs_self v).trans hi
      rw [abs_of_nonneg hv, abs_of_nonpos (by dsimp [v] at hvl; linarith)]
      dsimp [v]
      ring
    · have hv : v ≤ 0 := le_of_not_ge (fun h ↦ he (decide_eq_true h))
      have hvl : -(l/2) ≤ v := (abs_le.mp hi).1
      rw [abs_of_nonpos hv, abs_of_nonneg (by dsimp [v] at hvl; linarith)]
      dsimp [v]
      ring
  refine ⟨j,e,?_,mem_sweepRecordingBall hl hBase hj hHL⟩
  have htube := infDist_pyramidWallEdge_le z x l k.castSucc e
  rw [hdist, hHeight', hg] at htube
  apply lt_of_le_of_lt htube
  nlinarith [hHeight, hWall]


/-- The lateral seam measured in the fixed basal lattice and transverse
segments. The last inequality is the thin predecessor's physical aperture. -/
def sweepLateralStrip {n : ℕ} {I : Type*} (base : Ambient n) (t l lo hi : ℝ)
    (i : I → Grid n) (u : ℝ) : Set (Ambient ((n+1)+1)) :=
  {x | ∃ j : I, ∃ k : Fin n,
    (∀ a : Fin n, |x a.castSucc.castSucc-sweepLatticeCenter base l (i j) a| ≤ l/2) ∧
    lo ≤ x (Fin.last n).castSucc ∧ x (Fin.last n).castSucc ≤ hi ∧
    let w := pyramidWallGap (sweepRecordingCenter base t l (i j) 0) l k.castSucc x
    w < u*l ∧ |planarHeight x| ≤ w/8}

set_option maxHeartbeats 1000000 in
/-- Literal regular lattice recordings give lateral-strip flux
`O(u^γ)` with constants independent of the number and pitch of cells. -/
theorem uniform_planar_sweepLateralStrip_mass {n : ℕ} {K M τ H : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hH : 0 ≤ H) (o : Ambient ((n+1)+1)) {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ A γ : ℝ, 0 ≤ A ∧ 0 < γ ∧
      ∀ {D : Set (Ambient ((n+1)+1))} (hD : IsOpen D)
        (_hS : OutwardPhaseModels (n+1) K M τ D)
        (_hLow : ∀ z ∈ D, -H ≤ planarHeight z)
        {I : Type*} [Fintype I] (i : I → Grid n) (_hi : Function.Injective i)
        (base : Ambient n) (t : ℝ) {l : ℝ} (_hl : 0 < l) (lo hi : ℝ)
        (_hBounds : ∀ (j : I) (k : Finset.Icc ⌊(lo-t)/l⌋ ⌊(hi-t)/l⌋),
          ball (sweepRecordingCenter base t l (i j) k) (2*((n+3:ℝ)*l)) ⊆ ball o R₀)
        (u : ℝ) (_hu : 0 < u) (_hu₁ : u < 1),
        planarEntranceMeasure hD (sweepLateralStrip base t l lo hi i u) ≤ ENNReal.ofReal (A*u^γ) := by
  obtain ⟨A, γ, hA, hγ, hTube⟩ := uniform_phase_recorded_seam_decay (n := n)
    hK hM hτ hτK hH o hR₀
  obtain ⟨Q, hQ⟩ := exists_recording_ball_overlap_bound ((n+1)+1) (δ := 1)
    (R := 2*(n+3:ℝ)) zero_lt_one (by positivity)
  let Edge := Fin n × Bool
  let κ : ℝ := (1+1/8)/(n+3)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hκ₁ : κ ≤ 1 := by dsimp [κ]; apply (div_le_one (by positivity)).mpr; linarith
  refine ⟨A*(Q*Fintype.card Edge : ℕ)*κ^γ, γ, by positivity, hγ, ?_⟩
  intro D hD hS hLow I _ i hi base t l hl lo hiT hBounds u hu hu₁
  let Trans := Finset.Icc ⌊(lo-t)/l⌋ ⌊(hiT-t)/l⌋
  let J := I × Trans
  let c (j : J) := sweepRecordingCenter base t l (i j.1) j.2
  let r := (n+3:ℝ)*l
  let o' (j : J × Edge) := pyramidWallOrigin (c j.1) l j.2.1.castSucc j.2.2
  let V (j : J × Edge) := pyramidWallDirection j.2.1.castSucc
  have hr : 0 < r := by dsimp [r]; positivity
  have hSep (j k : J) (h : j ≠ k) : 1*l ≤ dist (c j) (c k) := by
    rw [one_mul]
    have hn : (i j.1, (j.2:ℤ)) ≠ (i k.1, (k.2:ℤ)) := by
      intro hEq
      exact h (Prod.ext (hi (congrArg Prod.fst hEq)) (Subtype.val_inj.mp (congrArg Prod.snd hEq)))
    have hh := @sweepRecordingCenter_separated n base t l hl (i j.1,j.2.val) (i k.1,k.2.val) hn
    change l ≤ dist (sweepRecordingCenter base t l (i j.1) j.2.val)
      (sweepRecordingCenter base t l (i k.1) k.2.val)
    exact hh
  have hOvl : ∀ x, ({j : J | x ∈ ball (c j) (2*r)} : Set J).ncard ≤ Q := by
    have hR : 2*r = (2*(n+3:ℝ))*l := by dsimp [r]; ring
    rw [hR]
    exact hQ c hl hSep
  have hBR : (κ*u)*r = (1+1/8)*u*l := by
    dsimp [κ,r]
    field_simp
  have hSub : sweepLateralStrip base t l lo hiT i u ⊆
      ⋃ j : J × Edge, entryTube {z | z-o' j ∈ V j} ((κ*u)*r) ∩ ball (c j.1) r := by
    rintro x ⟨j,k,hBase,hlo,hhi,hWall,hHeight⟩
    obtain ⟨e,e',he⟩ := sweep_lateral_strip_recorded hl hBase hlo hhi k hWall hHeight
    refine mem_iUnion.mpr ⟨((j,e),(k,e')), ?_⟩
    change x ∈ entryTube (pyramidWallEdge (sweepRecordingCenter base t l (i j) e) l k.castSucc e')
      ((κ*u)*r) ∩ ball (sweepRecordingCenter base t l (i j) e) r
    rwa [hBR]
  have H' := hTube hD hS hLow V (fun j ↦ pyramidWallDirection_codim j.2.1.castSucc)
    o' (fun j ↦ c j.1) r hr (fun j ↦ hBounds j.1.1 j.1.2) (Q*Fintype.card Edge)
    (recording_overlap_with_edge_types c (2*r) Q hOvl) (κ*u) (mul_pos hκ hu)
    ((mul_le_mul_of_nonneg_right hκ₁ hu.le).trans_lt (by simpa only [one_mul] using hu₁))
  refine (measure_mono hSub).trans (H'.trans_eq ?_)
  rw [Real.mul_rpow hκ.le hu.le]
  congr 1
  ring


/-- Open physical basal footprint of a microcell. -/
def sweepMicrocell {n : ℕ} (base : Ambient n) (l : ℝ) (i : Grid n) : Set (Ambient n) :=
  {x | ∀ k : Fin n, |x k-sweepLatticeCenter base l i k| < l/2}

theorem sweepMicrocell_depth_le_gap {n : ℕ} (base : Ambient n) {l : ℝ}
    (hl : 0 < l) (i : Grid n) {y : Ambient n}
    (hy : ∀ k, |y k-sweepLatticeCenter base l i k| ≤ l/2) (k : Fin n) :
    infDist y (sweepMicrocell base l i)ᶜ ≤ l/2 - |y k-sweepLatticeCenter base l i k| := by
  let a := y k-sweepLatticeCenter base l i k
  let e := if 0 ≤ a then (1:ℝ) else -1
  let b := e*(l/2)-a
  let z := y+EuclideanSpace.single k b
  have hz : z ∉ sweepMicrocell base l i := by
    intro hz
    have hcoord : z k - sweepLatticeCenter base l i k = e*(l/2) := by
      simp only [z, PiLp.add_apply, EuclideanSpace.single, PiLp.single_apply]
      dsimp [b,a]
      ring
    have he : |e| = 1 := by unfold e; split_ifs <;> norm_num
    have hlt := hz k
    rw [hcoord, abs_mul, he, abs_of_pos (half_pos hl), one_mul] at hlt
    exact (lt_irrefl _ hlt)
  have hb : |b| = l/2-|a| := by
    dsimp [b,e]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h, abs_of_nonneg (sub_nonneg.mpr ((le_abs_self a).trans (hy k)))]
    · have hz : a ≤ 0 := le_of_not_ge h
      have hm : -(l/2) ≤ a := (abs_le.mp (hy k)).1
      rw [neg_one_mul, abs_of_nonpos hz, abs_of_nonpos (sub_nonpos.mpr hm)]
      ring
  calc
    _ ≤ dist y z := infDist_le_dist_of_mem hz
    _ = |b| := by
      rw [dist_comm, dist_eq_norm, show z-y = EuclideanSpace.single k b by dsimp [z]; abel]
      simp [EuclideanSpace.single, Real.norm_eq_abs]
    _ = _ := hb

theorem eq_of_mem_open_and_closed_sweepMicrocells {n : ℕ} (base : Ambient n)
    {l : ℝ} (hl : 0 < l) {i j : Grid n} {y : Ambient n}
    (hi : ∀ k, |y k-sweepLatticeCenter base l i k| ≤ l/2)
    (hj : y ∈ sweepMicrocell base l j) : i = j := by
  funext k
  have hdist : |sweepLatticeCenter base l i k-sweepLatticeCenter base l j k| < l := by
    have ht := abs_sub_le (sweepLatticeCenter base l i k) (y k) (sweepLatticeCenter base l j k)
    rw [abs_sub_comm (sweepLatticeCenter base l i k) (y k)] at ht
    have hh : |y k-sweepLatticeCenter base l j k| < l/2 := hj k
    calc
      _ ≤ |y k-sweepLatticeCenter base l i k| + |y k-sweepLatticeCenter base l j k| := ht
      _ < _ := by linarith [hi k]
  simp only [sweepLatticeCenter, WithLp.ofLp_toLp] at hdist
  rw [show (base k+((i k : ℝ)+1/2)*l)-(base k+((j k : ℝ)+1/2)*l) =
    ((i k : ℝ)-(j k : ℝ))*l by ring, abs_mul, abs_of_pos hl] at hdist
  by_contra h
  have h' : (1:ℝ) ≤ |(i k:ℝ)-(j k:ℝ)| := by
    rw [← Int.cast_sub, ← Int.cast_abs]
    exact_mod_cast (Int.one_le_abs (sub_ne_zero.mpr h))
  have := mul_le_mul_of_nonneg_right h' hl.le
  linarith

private def retainedCapSwap {n : ℕ} : Ambient ((n+1)+1) ≃ₜ Ambient ((n+1)+1) where
  toEquiv := (capVerticalSwap_involutive n).toPerm (capVerticalSwap n)
  continuous_toFun := continuous_capVerticalSwap n
  continuous_invFun := continuous_capVerticalSwap n

private theorem retainedCapSwap_base {n : ℕ} (z : Ambient ((n+1)+1)) (k : Fin n) :
    capVerticalSwap n z k.castSucc.castSucc = z k.castSucc.castSucc := by
  have hne₁ : k.castSucc.castSucc ≠ Fin.last (n+1) := Fin.castSucc_ne_last _
  have hne₂ : k.castSucc.castSucc ≠ (Fin.last n).castSucc :=
    (Fin.castSucc_injective (n+1)).ne (Fin.castSucc_ne_last k)
  change z.ofLp ((Equiv.swap (Fin.last (n+1)) (Fin.last n).castSucc) _) = _
  rw [Equiv.swap_apply_of_ne_of_ne hne₁ hne₂]

private theorem retainedCapSwap_trans {n : ℕ} (z : Ambient ((n+1)+1)) :
    capVerticalSwap n z (Fin.last (n+1)) = z (Fin.last n).castSucc := by
  change z.ofLp ((Equiv.swap (Fin.last (n+1)) (Fin.last n).castSucc) (Fin.last (n+1))) = _
  rw [Equiv.swap_apply_left]

private theorem retainedCapSwap_height {n : ℕ} (z : Ambient ((n+1)+1)) :
    capVerticalSwap n z (Fin.last n).castSucc = planarHeight z := by
  change z.ofLp ((Equiv.swap (Fin.last (n+1)) (Fin.last n).castSucc) (Fin.last n).castSucc) = _
  rw [Equiv.swap_apply_right]
  rfl

/-- On the frozen frontier above a closed installed microcell, the depth
is at most one eighth the gap to every basal wall. This includes contact
points shared by closed cells. -/
theorem frozen_frontier_depth_at_installed_microcell {n : ℕ} {I : Type*} {a C : ℝ}
    (F : FrozenCapArray n I a C) (base : Ambient n) {l : ℝ} (hl : 0 < l) (idx : I → Grid n)
    (hFoot : ∀ t j, F.footprint t j = sweepMicrocell base l (idx j))
    {z : Ambient ((n+1)+1)} (hz : z ∈ frontier (capVerticalSwap n ⁻¹' F.domain))
    (i : I) (hBase : ∀ k, |z k.castSucc.castSucc-sweepLatticeCenter base l (idx i) k| ≤ l/2)
    (k : Fin n) :
    |planarHeight z| ≤ pyramidWallGap (sweepRecordingCenter base 0 l (idx i) 0) l k.castSucc z/8 := by
  let Q (i : I) := sweepMicrocell base l (idx i)
  have hdis : Pairwise (fun i j => Disjoint (Q i) (Q j)) := by
    simpa only [hFoot, Q] using F.disjoint 0
  let g := wallEnvelope Q
  have hg : Continuous g := by
    apply LipschitzWith.continuous (K := (1/8 : ℝ≥0))
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, abs_le]
    have hh := wallEnvelope_lipschitz Q hdis x y
    have hh' := wallEnvelope_lipschitz Q hdis y x
    rw [dist_comm y x] at hh'
    constructor <;> push_cast <;> dsimp [g] <;> linarith
  let π (z : Ambient ((n+1)+1)) : Ambient n := dropLast (dropLast z)
  have hπ : Continuous π := (continuous_dropLast n).comp (continuous_dropLast (n+1))
  have hclosed : IsClosed {z | -g (π z) ≤ z (Fin.last n).castSucc} :=
    isClosed_le (hg.comp hπ).neg (PiLp.continuous_apply 2 _ _)
  have hbound : F.domain ⊆ {z | -g (π z) ≤ z (Fin.last n).castSucc} := by
    intro x hx
    let t := x (Fin.last (n+1))
    rcases hx with hx | ⟨hp,j,u,hu,he⟩
    · exact (neg_nonpos.mpr (wallEnvelope_nonneg Q _)).trans
        (show 0 < x (Fin.last n).castSucc from hx).le
    · have hs : dropLast x ∈ physicalCapSite F.centers F.prototypes
          (capAmplitude F.lo F.hi F.width) t j := ⟨hp,u,hu,he⟩
      have ht := F.supported t j _ hs
      rw [hFoot t j] at ht
      have hd := F.wall_depth t j _ hs
      rw [hFoot t j] at hd
      change -wallEnvelope Q (π x) ≤ x (Fin.last n).castSucc
      rw [wallEnvelope_at Q hdis (show π x ∈ Q j from ht)]
      exact hd
  have hzf : capVerticalSwap n z ∈ frontier F.domain := by
    have heq := (retainedCapSwap (n := n)).isOpenMap.preimage_frontier_eq_frontier_preimage
      (retainedCapSwap (n := n)).continuous F.domain
    exact show z ∈ (retainedCapSwap (n := n)) ⁻¹' frontier F.domain from heq ▸ hz
  have hlow := closure_minimal hbound hclosed (frontier_subset_closure hzf)
  change -wallEnvelope Q (π (capVerticalSwap n z)) ≤ capVerticalSwap n z (Fin.last n).castSucc at hlow
  rw [retainedCapSwap_height] at hlow
  have hu : planarHeight z ≤ 0 := by
    apply le_of_not_gt
    intro h
    have hh : 0 < capVerticalSwap n z (Fin.last n).castSucc :=
      (retainedCapSwap_height z).symm ▸ h
    exact hzf.2 (by rw [F.isOpen_domain.interior_eq]; exact Or.inl hh)
  rw [abs_of_nonpos hu]
  have hy : ∀ a, |π (capVerticalSwap n z) a-sweepLatticeCenter base l (idx i) a| ≤ l/2 := by
    intro a
    change |capVerticalSwap n z a.castSucc.castSucc-sweepLatticeCenter base l (idx i) a| ≤ l/2
    rw [retainedCapSwap_base]
    exact hBase a
  have hgap : pyramidWallGap (sweepRecordingCenter base 0 l (idx i) 0) l k.castSucc z ≥ 0 := by
    simp only [pyramidWallGap, sweepRecordingCenter_base]
    linarith [hBase k]
  by_cases hs : ∃ j, π (capVerticalSwap n z) ∈ Q j
  · obtain ⟨j,hj⟩ := hs
    have he := eq_of_mem_open_and_closed_sweepMicrocells base hl hy hj
    rw [wallEnvelope_at Q hdis hj] at hlow
    have hh := sweepMicrocell_depth_le_gap base hl (idx i) hy k
    change -(infDist (π (capVerticalSwap n z)) (sweepMicrocell base l (idx j))ᶜ/8) ≤ _ at hlow
    rw [← he] at hlow
    change infDist (π (capVerticalSwap n z)) (Q i)ᶜ ≤
      l/2 - |capVerticalSwap n z k.castSucc.castSucc-sweepLatticeCenter base l (idx i) k| at hh
    rw [retainedCapSwap_base] at hh
    simp only [pyramidWallGap, sweepRecordingCenter_base]
    linarith
  · have he : g (π (capVerticalSwap n z)) = 0 := by simp [g, wallEnvelope, hs]
    change -g (π (capVerticalSwap n z)) ≤ planarHeight z at hlow
    rw [he] at hlow
    linarith


/-- The outer collar, including the part containing both cap junctions,
charges actual flux through the literal root-wall affine tubes. -/
theorem uniform_planar_outer_collar_mass {n : ℕ} {K M τ H : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hH : 0 ≤ H) (o : Ambient ((n+1)+1)) {ell b b' : ℝ}
    (hell : 0 < ell) (hb' : 0 ≤ b') :
    ∃ A γ : ℝ, 0 ≤ A ∧ 0 < γ ∧
      ∀ {D : Set (Ambient ((n+1)+1))} (hD : IsOpen D)
        (_hS : OutwardPhaseModels (n+1) K M τ D)
        (_hLow : ∀ z ∈ D, -H ≤ planarHeight z)
        (_hThin : doublePyramidRoot D o ell b ⊆ closedThinPyramid o ell b')
        (w : ℝ) (_hw : 0 < w) (_hw₁ : w < ell),
      planarEntranceMeasure hD (doublePyramidRoot D o ell b ∩ pyramidWallStrip o ell w) ≤
        ENNReal.ofReal (A*(w/ell)^γ) := by
  let r := (n+3:ℝ)*((1+b')*ell)
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨A,γ,hA,hγ,hTube⟩ := uniform_phase_recorded_seam_decay (n := n) hK hM hτ hτK
    hH o (R₀ := 2*r) (by positivity)
  let I := Fin (n+1) × Bool
  let q : ℝ := 1/(n+3)
  have hq : 0 < q := by dsimp [q]; positivity
  have hq₁ : q ≤ 1 := by dsimp [q]; exact (div_le_one (by positivity)).mpr (by linarith)
  refine ⟨A*(Fintype.card I:ℝ)*q^γ, γ, by positivity, hγ, ?_⟩
  intro D hD hS hLow hThin w hw hw₁
  let V (i : I) := pyramidWallDirection i.1
  let p (i : I) := pyramidWallOrigin o ell i.1 i.2
  let v := q*(w/ell)
  have hv : 0 < v := mul_pos hq (div_pos hw hell)
  have hv₁ : v < 1 := calc
    v ≤ 1*(w/ell) := mul_le_mul_of_nonneg_right hq₁ (div_nonneg hw.le hell.le)
    _ < 1 := by rw [one_mul]; exact (div_lt_one hell).mpr hw₁
  have hvR : v*r = (1+b')*w := by dsimp [v,q,r]; field_simp
  have hSub : doublePyramidRoot D o ell b ∩ pyramidWallStrip o ell w ⊆
      ⋃ i : I, entryTube {z | z-p i ∈ V i} (v*r) ∩ ball o r := by
    rintro x ⟨hx,k,hk⟩
    have ht := hThin hx
    obtain ⟨e,he⟩ := thin_pyramid_wall_tube hb' ht k hk
    have hb := closedThinPyramid_subset_ball (Nat.zero_lt_succ n) hell hb' ht
    refine mem_iUnion.mpr ⟨(k,e), ?_⟩
    change x ∈ entryTube (pyramidWallEdge o ell k e) (v*r) ∩ ball o r
    exact ⟨by rw [hvR]; exact he, by simpa only [r, Nat.succ_eq_add_one, Nat.cast_add,
      Nat.cast_one, add_assoc, one_add_one_eq_two, show (1:ℝ)+2 = 3 by norm_num] using hb⟩
  have hm := hTube hD hS hLow V (fun i ↦ pyramidWallDirection_codim i.1)
    p (fun _ ↦ o) r hr (fun _ ↦ Subset.rfl) (Fintype.card I)
    (fun _ ↦ (Set.ncard_le_ncard (subset_univ _)).trans_eq (by simp)) v hv hv₁
  refine (measure_mono hSub).trans (hm.trans_eq ?_)
  rw [Real.mul_rpow hq.le (div_nonneg hw.le hell.le), mul_assoc (A * _)]

/-- A point in the half-open block of installed lattice indices is over a
closed cell. The conclusion includes microcell wall and corner points. -/
theorem exists_installed_closed_sweepMicrocell {n : ℕ} {I : Type*}
    (base : Ambient n) {l : ℝ} (hl : 0 < l) (idx : I → Grid n) (a b : Grid n)
    (hInstalled : ∀ j : Grid n, (∀ k, a k ≤ j k ∧ j k ≤ b k) → ∃ i, idx i = j)
    {x : Ambient ((n+1)+1)}
    (hBlock : ∀ k : Fin n, base k + (a k:ℝ)*l ≤ x k.castSucc.castSucc ∧
      x k.castSucc.castSucc < base k+((b k:ℝ)+1)*l) :
    ∃ i : I, ∀ k : Fin n, |x k.castSucc.castSucc-sweepLatticeCenter base l (idx i) k| ≤ l/2 := by
  let j : Grid n := fun k ↦ ⌊(x k.castSucc.castSucc-base k)/l⌋
  have h (k : Fin n) : a k ≤ j k ∧ j k ≤ b k := by
    have h₁ : (a k:ℝ) ≤ (x k.castSucc.castSucc-base k)/l :=
      (le_div_iff₀ hl).mpr (by linarith [(hBlock k).1])
    have h₂ : (x k.castSucc.castSucc-base k)/l < (b k:ℝ)+1 :=
      (div_lt_iff₀ hl).mpr (by linarith [(hBlock k).2])
    exact ⟨Int.le_floor.mpr h₁, Int.floor_le_iff.mpr (by simpa using h₂)⟩
  obtain ⟨i,hi⟩ := hInstalled j h
  refine ⟨i, fun k ↦ ?_⟩
  rw [hi]
  change |x k.castSucc.castSucc-(base k+((j k:ℝ)+1/2)*l)| ≤ l/2
  have h₁ := (le_div_iff₀ hl).mp (Int.floor_le ((x k.castSucc.castSucc-base k)/l))
  have h₂ := (div_lt_iff₀ hl).mp (Int.lt_floor_add_one ((x k.castSucc.castSucc-base k)/l))
  dsimp [j]
  rw [abs_le]
  constructor <;> nlinarith only [h₁,h₂]


/-- Frontier anchors in a closed observation region with quantitative
clearance from the cell walls and the two full-amplitude junctions. -/
def sweepRetainedPatch {n : ℕ} {I : Type*} {a C : ℝ}
    (F : FrozenCapArray n I a C) (base : Ambient n) (l : ℝ) (idx : Grid n)
    (R s u : ℝ) : Set (Ambient ((n+1)+1)) :=
  {x | x ∈ frontier (capVerticalSwap n ⁻¹' F.domain) ∧ x ∈ closedBall 0 R ∧
    F.lo + F.width + s ≤ x (Fin.last n).castSucc ∧
    x (Fin.last n).castSucc ≤ F.hi - F.width - s ∧
    ∀ k : Fin n, |x k.castSucc.castSucc-sweepLatticeCenter base l idx k| ≤ l/2-u*l}

/-- Outside the outer collar the cap is past its ramp junctions. A point
is either in the true thin lateral strip or has quantitative clearance in
one installed lattice cell. -/
theorem frozen_sweep_root_subset_collar_lateral_retained
    {n : ℕ} {I : Type*} {a C : ℝ} (F : FrozenCapArray n I a C)
    (base : Ambient n) {l : ℝ} (hl : 0 < l) (idx : I → Grid n)
    (hFoot : ∀ t i, F.footprint t i = sweepMicrocell base l (idx i))
    (j₀ j₁ : Grid n)
    (hInstalled : ∀ j : Grid n, (∀ k, j₀ k ≤ j k ∧ j k ≤ j₁ k) → ∃ i, idx i = j)
    (o : Ambient ((n+1)+1)) {ell b w R s u : ℝ} (hs : 0 ≤ s)
    (hR : doublePyramidRoot (capVerticalSwap n ⁻¹' F.domain) o ell b ⊆ closedBall 0 R)
    (hFit : ∀ k : Fin n,
      base k+(j₀ k:ℝ)*l ≤ o k.castSucc.castSucc-ell/2+w ∧
      o k.castSucc.castSucc+ell/2-w < base k+((j₁ k:ℝ)+1)*l)
    (hLo : F.lo+F.width+s ≤ o (Fin.last n).castSucc-ell/2+w)
    (hHi : o (Fin.last n).castSucc+ell/2-w ≤ F.hi-F.width-s) :
    doublePyramidRoot (capVerticalSwap n ⁻¹' F.domain) o ell b ⊆
      (doublePyramidRoot (capVerticalSwap n ⁻¹' F.domain) o ell b ∩ pyramidWallStrip o ell w) ∪
      sweepLateralStrip base F.lo l F.lo F.hi idx u ∪
      ⋃ i, sweepRetainedPatch F base l (idx i) R s u := by
  intro z hz
  by_cases hc : z ∈ pyramidWallStrip o ell w
  · exact Or.inl (Or.inl ⟨hz,hc⟩)
  have hGap (k : Fin (n+1)) : w ≤ pyramidWallGap o ell k z :=
    le_of_not_gt (fun h ↦ hc ⟨k,h⟩)
  have hBox (k : Fin (n+1)) : o k.castSucc-ell/2+w ≤ z k.castSucc ∧
      z k.castSucc ≤ o k.castSucc+ell/2-w := by
    have h := hGap k
    dsimp [pyramidWallGap] at h
    constructor <;> linarith [le_abs_self (z k.castSucc-o k.castSucc),
      neg_abs_le (z k.castSucc-o k.castSucc)]
  have h₁ := hLo.trans (hBox (Fin.last n)).1
  have h₂ := (hBox (Fin.last n)).2.trans hHi
  obtain ⟨i,hi⟩ := exists_installed_closed_sweepMicrocell base hl idx j₀ j₁ hInstalled
    (fun k ↦ ⟨(hFit k).1.trans (hBox k.castSucc).1, (hBox k.castSucc).2.trans_lt (hFit k).2⟩)
  by_cases hClear : ∀ k : Fin n,
      |z k.castSucc.castSucc-sweepLatticeCenter base l (idx i) k| ≤ l/2-u*l
  · exact Or.inr (mem_iUnion.mpr ⟨i, hz.1,hR hz,h₁,h₂,hClear⟩)
  have hk : ∃ k : Fin n, pyramidWallGap (sweepRecordingCenter base F.lo l (idx i) 0)
      l k.castSucc z < u*l := by
    by_contra! h
    apply hClear
    intro k
    have := h k
    simp only [pyramidWallGap, sweepRecordingCenter_base] at this
    linarith
  obtain ⟨k,hk⟩ := hk
  apply Or.inl
  right
  refine ⟨i,k,hi, ?_, ?_, hk, ?_⟩
  · linarith [F.width_pos]
  · linarith [F.width_pos]
  simpa only [pyramidWallGap, sweepRecordingCenter_base] using
    frozen_frontier_depth_at_installed_microcell F base hl idx hFoot hz.1 i hi k

/-- The common-window dilation is chosen first. After that choice, a
fixed positive radius works simultaneously for every retained anchor. -/
theorem sweepRetainedPatch_common_ball
    {n : ℕ} {I : Type*} {a C : ℝ} (F : FrozenCapArray n I a C)
    (base : Ambient n) {l : ℝ} (hl : 0 < l) (idx : I → Grid n)
    (hFoot : ∀ t i, F.footprint t i = sweepMicrocell base l (idx i))
    {R s u Λ : ℝ} (hs : 0 < s) (hu : 0 < u) (hΛ : 1 < Λ) :
    let r := min s (u*l)/(Λ+1)
    0 < r ∧ ∀ i x, x ∈ sweepRetainedPatch F base l (idx i) R s u →
      ∀ z, capVerticalSwap n z ∈ ball x (Λ*r) →
        let y := z.ofLp (Fin.last (n+1))
        F.width ≤ y-F.lo ∧ F.width ≤ F.hi-y ∧ dropLast (dropLast z) ∈ F.footprint y i := by
  dsimp only
  let q := min s (u*l)
  let r := q/(Λ+1)
  have hq : 0 < q := lt_min hs (mul_pos hu hl)
  have hr : 0 < r := div_pos hq (by linarith)
  have hR : Λ*r < q := by
    have h : (Λ+1)*r = q := by dsimp [r]; field_simp
    linarith
  refine ⟨hr, ?_⟩
  intro i x hx z hz
  have hTrans := PiLp.dist_apply_le (capVerticalSwap n z) x (Fin.last n).castSucc
  have hTransEq : capVerticalSwap n z (Fin.last n).castSucc = z (Fin.last (n+1)) :=
    retainedCapSwap_height z
  rw [hTransEq, Real.dist_eq] at hTrans
  have hDist : dist (capVerticalSwap n z) x < q := (mem_ball.mp hz).trans hR
  have ht : |z (Fin.last (n+1))-x (Fin.last n).castSucc| < s :=
    (hTrans.trans_lt hDist).trans_le (min_le_left _ _)
  refine ⟨by linarith [hx.2.2.1, neg_abs_le (z (Fin.last (n+1))-x (Fin.last n).castSucc)],
    by linarith [hx.2.2.2.1, le_abs_self (z (Fin.last (n+1))-x (Fin.last n).castSucc)], ?_⟩
  rw [hFoot]
  intro k
  have hCoord := PiLp.dist_apply_le (capVerticalSwap n z) x k.castSucc.castSucc
  rw [retainedCapSwap_base, Real.dist_eq] at hCoord
  have hnear := (hCoord.trans_lt hDist).trans_le (min_le_right _ _)
  change |z k.castSucc.castSucc - sweepLatticeCenter base l (idx i) k| < l/2
  exact (abs_sub_le _ (x k.castSucc.castSucc) _).trans_lt (by
    linarith [hx.2.2.2.2 k])


theorem measurableSet_sweepLateralStrip {n : ℕ} {I : Type*} [Fintype I] (base : Ambient n)
    (t l lo hi : ℝ) (i : I → Grid n) (u : ℝ) :
    MeasurableSet (sweepLateralStrip base t l lo hi i u) := by
  let A (j : I) (k : Fin n) (x : Ambient ((n+1)+1)) :=
    pyramidWallGap (sweepRecordingCenter base t l (i j) 0) l k.castSucc x
  let B (j : I) (k : Fin n) : Set (Ambient ((n+1)+1)) :=
    {x | (∀ a : Fin n, |x a.castSucc.castSucc-sweepLatticeCenter base l (i j) a| ≤ l/2) ∧
      lo ≤ x (Fin.last n).castSucc ∧ x (Fin.last n).castSucc ≤ hi ∧
      A j k x < u*l ∧ |planarHeight x| ≤ A j k x/8}
  have hA (j : I) (k : Fin n) : Measurable (A j k) := by
    unfold A pyramidWallGap
    exact measurable_const.sub (((PiLp.continuous_apply 2 _ _).sub continuous_const).abs.measurable)
  have hB (j : I) (k : Fin n) : MeasurableSet (B j k) := by
    have hBasal : MeasurableSet {x : Ambient ((n+1)+1) |
        ∀ a : Fin n, |x a.castSucc.castSucc-sweepLatticeCenter base l (i j) a| ≤ l/2} := by
      rw [show {x : Ambient ((n+1)+1) |
        ∀ a : Fin n, |x a.castSucc.castSucc-sweepLatticeCenter base l (i j) a| ≤ l/2} =
        ⋂ a : Fin n, {x | |x a.castSucc.castSucc-sweepLatticeCenter base l (i j) a| ≤ l/2} by
          ext x; simp]
      exact MeasurableSet.iInter fun a : Fin n ↦ measurableSet_le
        (((PiLp.continuous_apply 2 _ a.castSucc.castSucc).sub continuous_const).abs.measurable)
        measurable_const
    exact hBasal.inter
      ((measurableSet_le measurable_const (PiLp.continuous_apply 2 _ _).measurable).inter
      ((measurableSet_le (PiLp.continuous_apply 2 _ _).measurable measurable_const).inter
      ((measurableSet_lt (hA j k) measurable_const).inter
      (measurableSet_le continuous_planarHeight.abs.measurable ((hA j k).div_const 8)))))
  have he : sweepLateralStrip base t l lo hi i u = ⋃ j, ⋃ k, B j k := by
    ext x
    simp only [sweepLateralStrip, mem_ofPred_eq, mem_iUnion]
    rfl
  rw [he]
  exact MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion (hB j)

private theorem retainedCapSwap_dist {n : ℕ} (x y : Ambient ((n+1)+1)) :
    dist (capVerticalSwap n x) (capVerticalSwap n y) = dist x y := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  exact Fintype.sum_equiv (Equiv.swap (Fin.last (n+1)) (Fin.last n).castSucc) _ _
    (fun _ ↦ rfl)

private theorem retainedCapSwap_norm {n : ℕ} (x : Ambient ((n+1)+1)) :
    ‖capVerticalSwap n x‖ = ‖x‖ := by
  have h := retainedCapSwap_dist x 0
  change dist (capVerticalSwap n x) 0 = dist x 0 at h
  simpa only [dist_zero_right] using h

/-- The bounded old-coordinate prism above one open microcell. Its bounded
height coordinate is only used to obtain a finite comparison measure. -/
def sweepOldRegion {n : ℕ} (base : Ambient n) (l : ℝ) (i : Grid n) (B : ℝ) :
    Set (Ambient (n+1)) :=
  (Harmonic.dropLast ⁻¹' sweepMicrocell base l i) ∩ ball 0 B

theorem isOpen_sweepOldRegion {n : ℕ} (base : Ambient n) (l : ℝ) (i : Grid n) (B : ℝ) :
    IsOpen (sweepOldRegion base l i B) := by
  have ho : IsOpen (sweepMicrocell base l i) := by
    rw [show sweepMicrocell base l i = ⋂ k : Fin n,
      {y | |y k-sweepLatticeCenter base l i k| < l/2} by ext y; simp [sweepMicrocell]]
    exact isOpen_iInter_of_finite fun k ↦
      isOpen_lt (((PiLp.continuous_apply 2 _ k).sub continuous_const).abs) continuous_const
  exact (ho.preimage (Harmonic.continuous_dropLast n)).inter isOpen_ball

/-- A fixed finite window family for the literal retained lattice. Its
discarded set is exactly the union of the outer collar and lateral strip. -/
theorem fixed_frozen_lattice_windows
    {n : ℕ} {I : Type*} [Fintype I] {a C : ℝ} (F : ℕ → FrozenCapArray n I a C)
    (base : Ambient n) {l : ℝ} (hl : 0 < l) (idx : I → Grid n)
    (hFoot : ∀ m t i, (F m).footprint t i = sweepMicrocell base l (idx i))
    (j₀ j₁ : Grid n)
    (hInstalled : ∀ j : Grid n, (∀ k, j₀ k ≤ j k ∧ j k ≤ j₁ k) → ∃ i, idx i = j)
    (o : Ambient ((n+1)+1)) {ell b w R s u Λ : ℝ}
    (hR : 0 ≤ R) (hs : 0 < s) (hu : 0 < u) (hΛ : 1 < Λ)
    (hBound : ∀ m, doublePyramidRoot (capVerticalSwap n ⁻¹' (F m).domain) o ell b ⊆ closedBall 0 R)
    (hFit : ∀ k : Fin n,
      base k+(j₀ k:ℝ)*l ≤ o k.castSucc.castSucc-ell/2+w ∧
      o k.castSucc.castSucc+ell/2-w < base k+((j₁ k:ℝ)+1)*l)
    (hLo : ∀ m, (F m).lo+(F m).width+s ≤ o (Fin.last n).castSucc-ell/2+w)
    (hHi : ∀ m, o (Fin.last n).castSucc+ell/2-w ≤ (F m).hi-(F m).width-s)
    (hNonempty : ∀ m i, (sweepRetainedPatch (F m) base l (idx i) R s u).Nonempty) :
    let B := capVerticalSwap n ⁻¹' rootDoublePyramid o ell b
    let E (m : ℕ) := capVerticalSwap n ⁻¹'
      ((doublePyramidRoot (capVerticalSwap n ⁻¹' (F m).domain) o ell b ∩ pyramidWallStrip o ell w) ∪
       sweepLateralStrip base (F m).lo l (F m).lo (F m).hi idx u)
    let r := min s (u*l)/(Λ+1)
    ∃ N : ℕ, ∃ c : ℕ → I → Fin N → Ambient ((n+1)+1),
      0 < r ∧
      (∀ m i j, c m i j ∈ frontier (capVerticalSwap n ⁻¹' (F m).domain) ∧ ‖c m i j‖ ≤ R) ∧
      (∀ m i j z, capVerticalSwap n z ∈ ball (c m i j) (Λ*r) →
        let y := z.ofLp (Fin.last (n+1))
        (F m).width ≤ y-(F m).lo ∧ (F m).width ≤ (F m).hi-y ∧
          dropLast (dropLast z) ∈ (F m).footprint y i ∧
          Harmonic.dropLast z ∈ sweepOldRegion base l (idx i) (R+s)) ∧
      ∀ m, (B ∩ frontier (F m).domain) \ E m ⊆
        ⋃ j : I × Fin N, frozenMiddleWindow (F m) (c m j.1 j.2) r := by
  let P (m : ℕ) (i : I) := sweepRetainedPatch (F m) base l (idx i) R s u
  let r := min s (u*l)/(Λ+1)
  have hr : 0 < r := div_pos (lt_min hs (mul_pos hu hl)) (by linarith)
  obtain ⟨N,c,hP,hCov⟩ := exists_fixed_retained_ball_cover P hR (half_pos hr)
    (fun m i _ h ↦ h.2.1) hNonempty
  dsimp only
  refine ⟨N,c,hr,fun m i j ↦ ⟨(hP m i j).1, ?_⟩, ?_, ?_⟩
  · simpa only [mem_closedBall, dist_zero_right] using (hP m i j).2.1
  · intro m i j z hz
    have h := (sweepRetainedPatch_common_ball (F m) base hl idx (hFoot m) hs hu hΛ).2
      i (c m i j) (hP m i j) z hz
    refine ⟨h.1,h.2.1,h.2.2,?_,?_⟩
    · rw [← hFoot m (z.ofLp (Fin.last (n+1))) i]
      exact h.2.2
    · have hn := dist_triangle (capVerticalSwap n z) (c m i j) 0
      rw [dist_zero_right, dist_zero_right, retainedCapSwap_norm] at hn
      have hDrop := dropLast_dist_le z 0
      change dist (Harmonic.dropLast z) 0 ≤ dist z 0 at hDrop
      have hc : ‖c m i j‖ ≤ R := by
        simpa only [mem_closedBall, dist_zero_right] using (hP m i j).2.1
      have hh : (Λ+1)*r = min s (u*l) := by
        dsimp [r]
        field_simp
      have hrad : Λ*r ≤ s := by linarith [min_le_left s (u*l)]
      rw [mem_ball, dist_zero_right]
      rw [dist_zero_right, dist_zero_right] at hDrop
      exact hDrop.trans_lt (hn.trans_lt (by linarith [mem_ball.mp hz, hrad]))
  · intro m z hz
    let x := capVerticalSwap n z
    have hf : x ∈ frontier (capVerticalSwap n ⁻¹' (F m).domain) := by
      have he := (retainedCapSwap (n := n)).isOpenMap.preimage_frontier_eq_frontier_preimage
        (retainedCapSwap (n := n)).continuous (F m).domain
      have hx : x ∈ (retainedCapSwap (n := n)) ⁻¹' frontier (F m).domain := by
        change capVerticalSwap n (capVerticalSwap n z) ∈ frontier (F m).domain
        rw [capVerticalSwap_involutive]
        exact hz.1.2
      exact he ▸ hx
    have hroot : x ∈ doublePyramidRoot (capVerticalSwap n ⁻¹' (F m).domain) o ell b :=
      ⟨hf,hz.1.1⟩
    have hSplit := frozen_sweep_root_subset_collar_lateral_retained (F m) base hl idx (hFoot m)
      j₀ j₁ hInstalled o (u := u) hs.le (hBound m) hFit (hLo m) (hHi m) hroot
    rcases hSplit with hbad | hGood
    · exact (hz.2 hbad).elim
    obtain ⟨i,hi⟩ := mem_iUnion.mp hGood
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hCov m i hi)
    refine mem_iUnion.mpr ⟨(i,j), ?_, hj⟩
    exact fun hc ↦ hz.1.2.2 (by rwa [(F m).isOpen_domain.interior_eq])


/-- In physical cap coordinates the discarded flux is bounded by a sum
of powers of the relative outer width and the relative microcell strip.
The constants are uniform in the cutoff depth and the pitch. -/
theorem uniform_frozen_lattice_discard_mass {n : ℕ} {K M τ H : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hH : 0 ≤ H) (o : Ambient ((n+1)+1)) {ell b b' R₀ : ℝ}
    (hell : 0 < ell) (hb' : 0 ≤ b') (hR₀ : 0 < R₀) :
    ∃ A₀ γ₀ A₁ γ₁ : ℝ, 0 ≤ A₀ ∧ 0 < γ₀ ∧ 0 ≤ A₁ ∧ 0 < γ₁ ∧
      ∀ {I : Type*} [Fintype I] {a C : ℝ} (F : FrozenCapArray n I a C)
        (_hS : OutwardPhaseModels (n+1) K M τ (capVerticalSwap n ⁻¹' F.domain))
        (_hLow : ∀ z ∈ capVerticalSwap n ⁻¹' F.domain, -H ≤ planarHeight z)
        (_hThin : doublePyramidRoot (capVerticalSwap n ⁻¹' F.domain) o ell b ⊆ closedThinPyramid o ell b')
        (idx : I → Grid n) (_hi : Function.Injective idx)
        (base : Ambient n) {l : ℝ} (_hl : 0 < l)
        (_hRec : ∀ (j : I) (k : Finset.Icc ⌊(F.lo-F.lo)/l⌋ ⌊(F.hi-F.lo)/l⌋),
          ball (sweepRecordingCenter base F.lo l (idx j) k) (2*((n+3:ℝ)*l)) ⊆ ball o R₀)
        {w u : ℝ} (_hw : 0 < w) (_hw₁ : w < ell) (_hu : 0 < u) (_hu₁ : u < 1),
      let E := capVerticalSwap n ⁻¹'
        ((doublePyramidRoot (capVerticalSwap n ⁻¹' F.domain) o ell b ∩ pyramidWallStrip o ell w) ∪
         sweepLateralStrip base F.lo l F.lo F.hi idx u)
      capPlanarEntranceMeasure F.isOpen_domain E ≤
        ENNReal.ofReal (A₀*(w/ell)^γ₀+A₁*u^γ₁) := by
  obtain ⟨A₀,γ₀,hA₀,hγ₀,hOuter⟩ := uniform_planar_outer_collar_mass (n := n)
    (b := b) hK hM hτ hτK hH o hell hb'
  obtain ⟨A₁,γ₁,hA₁,hγ₁,hLateral⟩ := uniform_planar_sweepLateralStrip_mass (n := n)
    hK hM hτ hτK hH o hR₀
  refine ⟨A₀,γ₀,A₁,γ₁,hA₀,hγ₀,hA₁,hγ₁,?_⟩
  intro I _ a C F hS hLow hThin idx hi base l hl hRec w u hw hw₁ hu hu₁ E
  let v := capVerticalSwap n
  let D := v ⁻¹' F.domain
  let hD := F.isOpen_domain.preimage (continuous_capVerticalSwap n)
  let A := doublePyramidRoot D o ell b ∩ pyramidWallStrip o ell w
  let B := sweepLateralStrip base F.lo l F.lo F.hi idx u
  have hm : MeasurableSet (A ∪ B) :=
    ((measurableSet_doublePyramidRoot D o ell b).inter (measurableSet_pyramidWallStrip o ell w)).union
      (measurableSet_sweepLateralStrip base F.lo l F.lo F.hi idx u)
  have hE : E = v ⁻¹' (A ∪ B) := rfl
  rw [hE, capPlanarEntranceMeasure, Measure.map_apply (continuous_capVerticalSwap n).measurable
    (hm.preimage (continuous_capVerticalSwap n).measurable), ← preimage_comp]
  have hv : v ∘ v = id := funext (capVerticalSwap_involutive n)
  rw [hv, preimage_id]
  have h₀ := hOuter hD hS hLow hThin w hw hw₁
  have h₁ := hLateral hD hS hLow idx hi base F.lo hl F.lo F.hi hRec u hu hu₁
  exact (measure_union_le A B).trans ((add_le_add h₀ h₁).trans_eq
    (ENNReal.ofReal_add (by positivity) (by positivity)).symm)


/-- A vertical line over the center of each installed cell supplies a
retained frontier anchor. The two endpoints are fixed at positive height
and below the uniform floor. -/
theorem sweepRetainedPatch_nonempty_of_center_fiber
    {n : ℕ} {I : Type*} {a C : ℝ} (F : FrozenCapArray n I a C)
    (base : Ambient n) {l : ℝ} (hl : 0 < l) (idx : Grid n)
    {R H s u : ℝ} (hH : 0 ≤ H) (hu : u ≤ 1/2)
    (hGap : F.lo+F.width+s ≤ F.hi-F.width-s)
    (hUp : upperHalfSpace (n+1) ⊆ capVerticalSwap n ⁻¹' F.domain)
    (hLow : ∀ z ∈ capVerticalSwap n ⁻¹' F.domain, -H ≤ planarHeight z)
    (hB : ∀ t ∈ Icc (-H-1) 1,
      horizontalLayer t (horizontalLayer ((F.lo+F.hi)/2) (sweepLatticeCenter base l idx))
      ∈ closedBall 0 R) :
    (sweepRetainedPatch F base l idx R s u).Nonempty := by
  let m := (F.lo+F.hi)/2
  let c := horizontalLayer m (sweepLatticeCenter base l idx)
  let p := horizontalLayer 1 c
  let q := horizontalLayer (-H-1) c
  let D := capVerticalSwap n ⁻¹' F.domain
  have hp : p ∈ D := hUp (by
    change 0 < (horizontalLayer 1 c).ofLp (Fin.last (n+1))
    simp)
  have hq : q ∉ D := by
    intro h
    have := hLow q h
    change -H ≤ (horizontalLayer (-H-1) c).ofLp (Fin.last (n+1)) at this
    rw [horizontalLayer_height] at this
    linarith
  obtain ⟨z,hz,hF⟩ := frontier_in_segment
    (F.isOpen_domain.preimage (continuous_capVerticalSwap n)) hp hq
  have hZ : z ∈ closedBall 0 R :=
    (convex_closedBall (0 : Ambient ((n+1)+1)) R).segment_subset
      (hB 1 ⟨by linarith,le_rfl⟩) (hB (-H-1) ⟨le_rfl,by linarith⟩) hz
  obtain ⟨α, β, hα,hβ,hSum,rfl⟩ := hz
  have hCoord (k : Fin (n+1)) : (α • p+β • q) k.castSucc = c k := by
    change α*(horizontalLayer 1 c) k.castSucc + β*(horizontalLayer (-H-1) c) k.castSucc = _
    simp only [horizontalLayer, WithLp.ofLp_toLp, Fin.snoc_castSucc]
    rw [← add_mul, hSum, one_mul]
  refine ⟨_, hF,hZ,?_,?_,?_⟩
  · rw [hCoord]
    change F.lo+F.width+s ≤ (horizontalLayer m (sweepLatticeCenter base l idx)).ofLp (Fin.last n)
    rw [horizontalLayer_height]
    dsimp [m]
    linarith
  · rw [hCoord]
    change (horizontalLayer m (sweepLatticeCenter base l idx)).ofLp (Fin.last n) ≤ F.hi-F.width-s
    rw [horizontalLayer_height]
    dsimp [m]
    linarith
  · intro k
    rw [hCoord]
    change |(horizontalLayer m (sweepLatticeCenter base l idx)) k.castSucc -
      sweepLatticeCenter base l idx k| ≤ l/2-u*l
    simp only [horizontalLayer, WithLp.ofLp_toLp, Fin.snoc_castSucc, sub_self, abs_zero]
    have := mul_le_mul_of_nonneg_right hu hl.le
    linarith


/-- Literal similarity and outward geometry of the installed predecessor
at each fixed microcell. -/
structure OctadicFrozenSitePlacement {n : ℕ} {X J I : Type*} [TopologicalSpace X]
    (G : ResetMotion (n+1) X J) (u₀ : X) (p : Ambient (n+1)) (A : Set (Ambient (n+1)))
    {a C : ℝ} (F : ℕ → FrozenCapArray n I a C)
    (base : Ambient n) (l : ℝ) (idx : I → Grid n) (R K M τ H b : ℝ) where
  center : I → Ambient (n+1)
  scale : I → ℝ
  scale_pos : ∀ i, 0 < scale i
  turn : I → Ambient (n+1) ≃ₗᵢ[ℝ] Ambient (n+1)
  pole : ∀ i, exitSimilarity (center i) (scale_pos i) (turn i) p ∈ upperHalfSpace n
  cutoff_eq : ∀ m i, (F m).middleProductBase i =
    exitSimilarity (center i) (scale_pos i) (turn i) '' G.widthCutoff u₀ m
  upper : ∀ m i, upperHalfSpace n ⊆
    exitSimilarity (center i) (scale_pos i) (turn i) '' G.widthCutoff u₀ m
  lower : ∀ i z, z ∈ exitSimilarity (center i) (scale_pos i) (turn i) '' G.fluid u₀ →
    -H ≤ planarHeight z
  corkscrews : ∀ m i, TwoSidedPhaseBalls
    (exitSimilarity (center i) (scale_pos i) (turn i) '' G.widthCutoff u₀ m) b
  isolated_models : ∀ m i, OutwardPhaseModels (n+1) K M τ
    (planarProductDomain (exitSimilarity (center i) (scale_pos i) (turn i) '' G.widthCutoff u₀ m))
  projection_root : ∀ i, sweepOldRegion base l (idx i) R ∩
    frontier (exitSimilarity (center i) (scale_pos i) (turn i) '' G.fluid u₀) ⊆
      exitSimilarity (center i) (scale_pos i) (turn i) '' A

set_option maxHeartbeats 500000 in
/-- The fixed installed lattice supplies the entire measured retained
window datum. The caller specifies the physical collar and strip widths;
the resulting error is bounded by their explicit powers. -/
theorem uniform_exists_octadicFrozenWindows_of_installed_lattice
    {n : ℕ} {K M τ H : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hH : 0 ≤ H) (o : Ambient ((n+1)+1)) {ell b b' R₀ : ℝ}
    (hell : 0 < ell) (hb' : 0 ≤ b') (hR₀ : 0 < R₀) :
    ∃ A₀ γ₀ A₁ γ₁ : ℝ, 0 ≤ A₀ ∧ 0 < γ₀ ∧ 0 ≤ A₁ ∧ 0 < γ₁ ∧
      ∀ {X J I : Type} [TopologicalSpace X] [Fintype I]
        (G : ResetMotion (n+1) X J) (u₀ : X) (p : Ambient (n+1)) (A : Set (Ambient (n+1)))
        {a C β : ℝ} (F : ℕ → FrozenCapArray n I a C)
        (_hS : ∀ m, OutwardPhaseModels (n+1) K M τ (capVerticalSwap n ⁻¹' (F m).domain))
        (_hLow : ∀ m z, z ∈ capVerticalSwap n ⁻¹' (F m).domain → -H ≤ planarHeight z)
        (_hThin : ∀ m, doublePyramidRoot (capVerticalSwap n ⁻¹' (F m).domain) o ell b ⊆
          closedThinPyramid o ell b')
        (idx : I → Grid n) (_hi : Function.Injective idx)
        (base : Ambient n) {l : ℝ} (_hl : 0 < l)
        (_hFoot : ∀ m t i, (F m).footprint t i = sweepMicrocell base l (idx i))
        (j₀ j₁ : Grid n)
        (_hInstalled : ∀ j : Grid n, (∀ k, j₀ k ≤ j k ∧ j k ≤ j₁ k) → ∃ i, idx i = j)
        (_hRec : ∀ (m : ℕ) (j : I) (k : Finset.Icc ⌊((F m).lo-(F m).lo)/l⌋ ⌊((F m).hi-(F m).lo)/l⌋),
          ball (sweepRecordingCenter base (F m).lo l (idx j) k) (2*((n+3:ℝ)*l)) ⊆ ball o R₀)
        {w R s u : ℝ} (_hw : 0 < w) (_hw₁ : w < ell/2) (_hu : 0 < u) (_hu₁ : u ≤ 1/2)
        (_hR : 0 ≤ R) (_hs : 0 < s)
        (_hBound : ∀ m, doublePyramidRoot (capVerticalSwap n ⁻¹' (F m).domain) o ell b ⊆ closedBall 0 R)
        (_hFit : ∀ k : Fin n,
          base k+(j₀ k:ℝ)*l ≤ o k.castSucc.castSucc-ell/2+w ∧
          o k.castSucc.castSucc+ell/2-w < base k+((j₁ k:ℝ)+1)*l)
        (_hLo : ∀ m, (F m).lo+(F m).width+s ≤ o (Fin.last n).castSucc-ell/2+w)
        (_hHi : ∀ m, o (Fin.last n).castSucc+ell/2-w ≤ (F m).hi-(F m).width-s)
        (_hFiber : ∀ m i t, t ∈ Icc (-H-1) 1 →
          horizontalLayer t (horizontalLayer (((F m).lo+(F m).hi)/2) (sweepLatticeCenter base l (idx i)))
            ∈ closedBall 0 R)
        (_Placement : OctadicFrozenSitePlacement G u₀ p A F base l idx (R+s) K M τ H β)
        {Λ : ℝ}, 1 < Λ →
      Nonempty (OctadicFrozenWindows.{0,0,0,0} G u₀ p A F (capVerticalSwap n ⁻¹' rootDoublePyramid o ell b)
        K M τ H β Λ (ENNReal.ofReal (A₀*(w/ell)^γ₀+A₁*u^γ₁))) := by
  obtain ⟨A₀,γ₀,A₁,γ₁,hA₀,hγ₀,hA₁,hγ₁,hMass⟩ :=
    uniform_frozen_lattice_discard_mass (n := n) (b := b) hK hM hτ hτK hH o hell hb' hR₀
  refine ⟨A₀,γ₀,A₁,γ₁,hA₀,hγ₀,hA₁,hγ₁,?_⟩
  intro X J I _ _ G u₀ p A a C β F hS hLow hThin idx hi base l hl hFoot j₀ j₁ hInstalled hRec
    w R s u hw hw₁ hu hu₁ hR hs hBound hFit hLo hHi hFiber P Λ hΛ
  have hNonempty (m : ℕ) (i : I) :
      (sweepRetainedPatch (F m) base l (idx i) R s u).Nonempty :=
    sweepRetainedPatch_nonempty_of_center_fiber (F m) base hl (idx i) hH hu₁
      ((hLo m).trans ((by linarith : o (Fin.last n).castSucc-ell/2+w ≤
        o (Fin.last n).castSucc+ell/2-w).trans (hHi m)))
      (hS m).upper (hLow m) (hFiber m i)
  obtain ⟨N,c,hr,hcenter,hwin,hcover⟩ := fixed_frozen_lattice_windows F base hl idx
    hFoot j₀ j₁ hInstalled o hR hs hu hΛ hBound hFit hLo hHi hNonempty
  let r := min s (u*l)/(Λ+1)
  let E (m : ℕ) := capVerticalSwap n ⁻¹'
    ((doublePyramidRoot (capVerticalSwap n ⁻¹' (F m).domain) o ell b ∩ pyramidWallStrip o ell w) ∪
      sweepLateralStrip base (F m).lo l (F m).lo (F m).hi idx u)
  exact ⟨{
    Index := I × Fin N
    finiteIndex := inferInstance
    cell := Prod.fst
    center := P.center ∘ Prod.fst
    scale := P.scale ∘ Prod.fst
    scale_pos := fun j ↦ P.scale_pos j.1
    turn := P.turn ∘ Prod.fst
    pole := fun j ↦ P.pole j.1
    cutoff_eq := fun m j ↦ P.cutoff_eq m j.1
    upper := fun m j ↦ P.upper m j.1
    lower := fun j ↦ P.lower j.1
    corkscrews := fun m j ↦ P.corkscrews m j.1
    isolated_models := fun m j ↦ P.isolated_models m j.1
    projectionRegion := fun j ↦ sweepOldRegion base l (idx j.1) (R+s)
    measurable_projectionRegion := fun j ↦ (isOpen_sweepOldRegion base l (idx j.1) (R+s)).measurableSet
    bounded_projectionRegion := fun _ ↦ Metric.isBounded_ball.subset inter_subset_right
    projection_root := fun j ↦ P.projection_root j.1
    observation := fun m j ↦ c m j.1 j.2
    radius := fun _ _ ↦ r
    frontier_observation := fun m j ↦ (hcenter m j.1 j.2).1
    centerBound := R
    centerBound_nonneg := hR
    norm_observation := fun m j ↦ (hcenter m j.1 j.2).2
    lo := r
    hi := r
    lo_pos := hr
    lo_le_hi := le_rfl
    bounds_radius := fun _ _ ↦ ⟨le_rfl,le_rfl⟩
    window := fun m j z hz ↦
      let h := hwin m j.1 j.2 z hz
      ⟨h.1,h.2.1,h.2.2.1⟩
    projection := fun m j z hz ↦ (hwin m j.1 j.2 z hz).2.2.2
    discard := E
    cover := hcover
    discard_mass := Eventually.of_forall fun m ↦
      hMass (F m) (hS m) (hLow m) (hThin m) idx hi base hl (hRec m) hw (by linarith) hu
        (hu₁.trans_lt (by norm_num))
  }⟩


/-- At the two cap ends, allocate one quarter of the selected outer
width to the flat collar and one quarter to the observation clearance.
A physical ramp at most half as wide fits with both margins. -/
theorem sweep_cap_junctions_in_outer_collar {n : ℕ} {I : Type*} {a C : ℝ}
    (F : FrozenCapArray n I a C) (o : Ambient ((n+1)+1)) {ell w : ℝ}
    (hLo : F.lo = o (Fin.last n).castSucc-ell/2+w/4)
    (hHi : F.hi = o (Fin.last n).castSucc+ell/2-w/4)
    (hRamp : F.width ≤ w/2) :
    F.lo+F.width+w/4 ≤ o (Fin.last n).castSucc-ell/2+w ∧
    o (Fin.last n).castSucc+ell/2-w ≤ F.hi-F.width-w/4 := by
  constructor <;> linarith

/-- Keeping every complete lattice interval leaves less than one pitch
uncovered at each outer end. In particular the closed collar complement
lies in the half-open block of complete intervals. -/
theorem whole_sweep_lattice_intervals_cover_collar
    {lo hi q l w : ℝ} (hl : 0 < l) (hWidth : l < w) :
    let a := ⌈(lo-q)/l⌉
    let b := ⌊(hi-q)/l⌋ - 1
    q+(a:ℝ)*l ≤ lo+w ∧ hi-w < q+((b:ℝ)+1)*l := by
  dsimp only
  have h₁ := Int.ceil_lt_add_one ((lo-q)/l)
  have h₂ := Int.lt_floor_add_one ((hi-q)/l)
  rw [show (hi-q)/l < (⌊(hi-q)/l⌋ : ℝ)+1 ↔
    hi-q < ((⌊(hi-q)/l⌋ : ℝ)+1)*l from div_lt_iff₀ hl] at h₂
  have h₃ : (⌈(lo-q)/l⌉ : ℝ)*l < lo-q+l := by
    calc
      _ < (((lo-q)/l)+1)*l := mul_lt_mul_of_pos_right h₁ hl
      _ = _ := by rw [add_mul, div_mul_cancel₀ _ hl.ne', one_mul]
  push_cast
  constructor <;> linarith

/-- A positive frozen seam budget admits collar and lateral widths chosen
before the pitch. At every sufficiently large macroblock scale, a fixed
ramp factor uses less than half the selected collar width. -/
theorem exists_frozen_lattice_widths_for_budget {A₀ A₁ γ₀ γ₁ ell : ℝ}
    (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁)
    (hell : 0 < ell) {e : ENNReal} (he : 0 < e) :
    ∃ w u : ℝ, 0 < w ∧ w < ell/2 ∧ 0 < u ∧ u ≤ 1/2 ∧
      ENNReal.ofReal (A₀*(w/ell)^γ₀+A₁*u^γ₁) < e ∧
      ∀ W : ℝ, ∀ᶠ L : ℝ in atTop, W*L⁻¹ < w/2 := by
  obtain ⟨e₀,he₀,he₀'⟩ := exists_between he
  have heReal : 0 < e₀.toReal := ENNReal.toReal_pos he₀.ne' he₀'.ne_top
  have hCont {A γ : ℝ} (hγ : 0 < γ) :
      Tendsto (fun v : ℝ ↦ A*v^γ) (𝓝[>] 0) (𝓝 0) := by
    have h := ((Real.continuous_rpow_const hγ.le).continuousAt (x := (0:ℝ))).tendsto
    rw [Real.zero_rpow hγ.ne'] at h
    simpa only [mul_zero] using (h.const_mul A).mono_left nhdsWithin_le_nhds
  have hHalf : ∀ᶠ v : ℝ in 𝓝[>] (0:ℝ), v < 1/2 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  have hPos : ∀ᶠ v : ℝ in 𝓝[>] (0:ℝ), 0 < v := self_mem_nhdsWithin
  obtain ⟨v,hv,hv₁,hv₂⟩ := (hPos.and (hHalf.and ((hCont (A := A₀) hγ₀).eventually_lt_const
    (half_pos heReal)))).exists
  obtain ⟨u,hu,hu₁,hu₂⟩ := (hPos.and (hHalf.and ((hCont (A := A₁) hγ₁).eventually_lt_const
    (half_pos heReal)))).exists
  let w := v*ell
  have hw : 0 < w := mul_pos hv hell
  refine ⟨w,u,hw,?_,hu,hu₁.le,?_⟩
  · dsimp [w]
    nlinarith only [mul_lt_mul_of_pos_right hv₁ hell]
  · have hwdiv : w/ell = v := mul_div_cancel_right₀ v hell.ne'
    rw [hwdiv]
    refine ⟨?_,?_⟩
    · refine lt_trans ?_ he₀'
      rw [← ENNReal.ofReal_toReal he₀'.ne_top]
      exact (ENNReal.ofReal_lt_ofReal_iff heReal).mpr (by linarith)
    · intro W
      have hInv : Tendsto (fun L : ℝ ↦ L⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
      have h := hInv.const_mul W
      rw [mul_zero] at h
      exact h.eventually_lt_const (half_pos hw)

end

end ABG5
