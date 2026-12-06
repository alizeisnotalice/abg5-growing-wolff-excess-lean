module

public import ABG5.HighSeedContinuousReference
public import ABG5.G26RecordedNativeWitness

@[expose] public section

namespace ABG5.HighSeedReference

open ABG4.MixedSignedEndpoint ABG4.PhysicalMixedLayout
open Filter Harmonic MeasureTheory Metric Set
open ABG5.NormalWitness
open scoped Topology

noncomputable section

local notation "Amp" => Icc (0 : ℝ) 1
local notation "slope" => (1/16:ℝ)

def seedWitnessTailBound (η : ℝ) : ℝ := (8/7)*(4*(1+η))
def seedWitnessError (η : ℝ) (q m : ℕ) : ℝ :=
  8*(1+slope)*seedWitnessTailBound η*resetOctadicSide (q+m)

/-- The quantitative width test uses one cutoff chosen before the
continuous attenuation coordinate. -/
def SeedWitnessDepth (ρ η : ℝ) (q m : ℕ) : Prop :=
  let E := seedWitnessError η q m
  E+4*seedWitnessTailBound η*resetOctadicSide (q+m) < windowRadius ρ ∧
    (1+slope)*E < windowRadius ρ/8 ∧
    2*((1+slope)*E) < segmentTime 2 ρ ∧ 4*((1+slope)*E) < slope*segmentTime 2 ρ

theorem eventually_seedWitnessDepth {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η) (q : ℕ) :
    ∀ᶠ m in atTop, SeedWitnessDepth ρ η q m := by
  have hH : 0 < seedWitnessTailBound η := by unfold seedWitnessTailBound; positivity
  obtain ⟨m₀,h⟩ := exists_witness_octadic_depth 2 (a := slope) (l := 1)
    (by norm_num) hρ hH one_pos
  filter_upwards [eventually_ge_atTop m₀] with m hm
  obtain ⟨_,h₁,h₂,h₃,h₄⟩ := h (q+m) (by omega)
  simp only [terminalBlockSide,one_mul] at h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,h₄⟩

def seedWitnessChart (c : ℝ) {x : ℝ} (hx : 0 < x) : Ambient 3 ≃ₜ Ambient 3 :=
  exitSimilarity (x • planeEmbed (collarCenter c)) hx (LinearIsometryEquiv.refl ℝ _)

theorem seedWitnessChart_apply (c : ℝ) {x : ℝ} (hx : 0 < x) (z : Ambient 3) :
    seedWitnessChart c hx z = x • (planeEmbed (collarCenter c)+z) := by
  rw [seedWitnessChart,exitSimilarity_apply,LinearIsometryEquiv.coe_refl,id_eq,smul_add]

private theorem seedWitnessChart_dist (c : ℝ) {x : ℝ} (hx : 0 < x) (z y : Ambient 3) :
    dist (seedWitnessChart c hx z) (seedWitnessChart c hx y) = x*dist z y := by
  rw [seedWitnessChart_apply,seedWitnessChart_apply,dist_smul₀,dist_add_left,Real.norm_of_nonneg hx.le]

private theorem seed_affine_ball_coords {ρ : ℝ} (hρ : 0 < ρ) (i : Option (Fin 2)) {z : Ambient 3}
    (hz : z ∈ ball (panelCenter slope ρ 0 i) (affineRadius ρ)) :
    (∀ j : Fin 2, |z j.castSucc| < (9/4)*ρ) ∧ |z (Fin.last 2)| < (9/32)*ρ := by
  let p := panelCenter slope ρ 0 i
  have hClose (j : Fin 3) : |z j-p j| < ρ/4 := by
    have h := PiLp.dist_apply_le z p j
    rw [Real.dist_eq] at h
    exact h.trans_lt (mem_ball.mp hz)
  have hXY (j : Fin 2) : |p j.castSucc| ≤ 2*ρ := by
    cases i with
    | none =>
      change |(horizontalLayer 0 (EuclideanSpace.single (0 : Fin 2) (2*ρ))) j.castSucc| ≤ _
      simp only [horizontalLayer,WithLp.ofLp_toLp,Fin.snoc_castSucc,EuclideanSpace.single,PiLp.single_apply]
      split_ifs <;> simp [abs_of_nonneg hρ.le,show 0 ≤ 2*ρ by positivity]
    | some k =>
      change |(horizontalLayer (-(slope*ρ/2)) (EuclideanSpace.single k (ρ/2))) j.castSucc| ≤ _
      simp only [horizontalLayer,WithLp.ofLp_toLp,Fin.snoc_castSucc,EuclideanSpace.single,PiLp.single_apply]
      split_ifs
      · rw [abs_of_nonneg (by positivity : 0 ≤ ρ/2)]
        linarith
      · simp [hρ.le]
  have hZ : |p (Fin.last 2)| ≤ ρ/32 := by
    cases i <;> simp only [p,panelCenter,horizontalLayer_height,abs_zero,abs_neg]
    · positivity
    · rw [abs_of_nonneg (by positivity : 0 ≤ slope*ρ/2)]
      linarith
  have hAbs (j : Fin 3) : |z j| ≤ |z j-p j|+|p j| := by
    simpa only [sub_add_cancel] using abs_add_le (z j-p j) (p j)
  exact ⟨fun j ↦ by linarith [hAbs j.castSucc,hXY j,hClose j.castSucc],
    by linarith [hAbs (Fin.last 2),hClose (Fin.last 2)]⟩

private theorem seed_frozen_mem_affine
    {t : Ambient 2 → ℝ} {B : GeneratorBounds t} (s : G26PositiveInitialSeed B)
    (i : Option (Fin 2)) {z : Ambient 3}
    (hz : z ∈ ball (panelCenter slope s.radius 0 i) (affineRadius s.radius)) :
    planeEmbed (collarCenter s.collar)+z ∈ s.frozenPhase ↔
      0 < panelLinear slope i (z-panelCenter slope s.radius 0 i) := by
  have hCoords := (seed_affine_ball_coords s.radius_pos i hz).1
  have hPrism : dropLast (z+planeEmbed (collarCenter s.collar)) ∈ initialCollar s.collar := by
    apply collar_mem_of_center_box s.collar_pos s.collar_le
    intro j
    have hbase : dropLast (z+planeEmbed (collarCenter s.collar)) j-collarCenter s.collar j =
        z j.castSucc := by
      change z.ofLp j.castSucc+(planeEmbed (collarCenter s.collar)).ofLp j.castSucc-
        collarCenter s.collar j = z.ofLp j.castSucc
      simp only [planeEmbed,WithLp.ofLp_toLp,Fin.snoc_castSucc,add_sub_cancel_right]
    rw [hbase]
    linarith [hCoords j,s.radius_le,s.collar_pos]
  have hAff := fluid_iff_panel s.radius_pos slope 0 i hz
  rw [show planeEmbed (collarCenter s.collar)+z = z+planeEmbed (collarCenter s.collar) from
    add_comm _ _,← hAff,← tunableCollarWitness_translate_mem_iff]
  constructor
  · rintro (h | h)
    · exact h
    · by_contra hn
      obtain ⟨j,hj⟩ := mem_iUnion.mp h
      have hNotUpper := fun h' => hn (tunableCollarWitness_upper s.collar s.radius s.radius_pos.le h')
      have hFoot := (initialCut_support_and_depth B (resetOctadicSide_pos s.q)
        j (s.signs j) (s.flips j) s.depth ⟨hj,hNotUpper⟩).1
      exact Set.disjoint_left.mp (initialCollar_disjoint (resetOctadicSide_pos s.q) j) hPrism hFoot
  · exact Or.inl

private theorem seedWitnessChart_affineBall_subset_aperture
    {t : Ambient 2 → ℝ} {B : GeneratorBounds t} (s : G26PositiveInitialSeed B)
    {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) (i : Option (Fin 2)) :
    ball (panelCenter slope s.radius 0 i) (affineRadius s.radius) ⊆
      seedWitnessChart s.collar hx ⁻¹' resetDoublePyramid (sweepUnitBase 2) s.b := by
  intro z hz
  have h := seed_affine_ball_coords s.radius_pos i hz
  let c := s.collar
  let w := planeEmbed (collarCenter c)+z
  have hc : 0 < c := s.collar_pos
  have hCenter (j : Fin 2) : |collarCenter c j| ≤ 1/2-c/2 := by
    fin_cases j
    · have hp : 0 ≤ (2:ℝ)⁻¹-c/2 := by dsimp [c]; norm_num; linarith [s.collar_le]
      simp [collarCenter,EuclideanSpace.single,one_div,abs_of_nonneg hp]
    · simp [collarCenter,EuclideanSpace.single]
      linarith [s.collar_le]
  have hHoriz (j : Fin 2) : |w j.castSucc| ≤ 1/2-c/4 := by
    change |(planeEmbed (collarCenter c)+z) j.castSucc| ≤ _
    rw [PiLp.add_apply]
    simp only [planeEmbed,Fin.snoc_castSucc]
    exact (abs_add_le _ _).trans (by linarith [hCenter j,h.1 j,s.radius_le])
  have hVert : |w (Fin.last 2)| < (9/32)*s.radius := by
    change |(planeEmbed (collarCenter c)+z) (Fin.last 2)| < _
    rw [PiLp.add_apply]
    have h0 : (planeEmbed (collarCenter c)) (Fin.last 2) = 0 := by
      change Fin.snoc (α := fun _ : Fin 3 ↦ ℝ) (collarCenter c).ofLp 0 (Fin.last 2) = 0
      exact Fin.snoc_last _ _
    rw [h0,zero_add]
    exact h.2
  have hb : 0 < s.b := by rw [s.aperture_eq]; norm_num
  rw [mem_preimage,seedWitnessChart_apply,sweepUnitPyramid_mem_iff (by decide : 0 < 2) hb]
  intro j
  simp only [PiLp.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hx]
  have hzB := (mul_le_of_le_one_left (abs_nonneg (w (Fin.last 2))) hx₁).trans_lt hVert
  have hAw := (mul_le_of_le_one_left (abs_nonneg (w j.castSucc)) hx₁).trans (hHoriz j)
  have hVertRoom : (9/32)*s.radius < s.b*(c/4) := by
    rw [s.aperture_eq]
    linarith [s.radius_le]
  exact hzB.trans (hVertRoom.trans_le
    (mul_le_mul_of_nonneg_left (by linarith only [hAw]) hb.le))

private theorem seed_root_mem_frozen
    {t : Ambient 2 → ℝ} {B : GeneratorBounds t}
    (s : G26ContinuousInitialSeed B) (x : Amp) (hx : 0 < x.val) (z : Ambient 3) :
    seedWitnessChart s.seed.collar hx z ∈ s.literal.data.motion.base ∪ s.literal.data.motion.piece x [] ↔
      planeEmbed (collarCenter s.seed.collar)+z ∈ s.seed.frozenPhase := by
  let G := s.literal.data.motion
  let w := planeEmbed (collarCenter s.seed.collar)+z
  have hUp : x.val • w ∈ upperHalfSpace 2 ↔ w ∈ upperHalfSpace 2 := by
    change 0 < (x.val • w) (Fin.last 2) ↔ _
    rw [PiLp.smul_apply,smul_eq_mul,mul_pos_iff_of_pos_left hx]
    rfl
  have hPiece : x.val • w ∈ G.piece x [] ↔ w ∈ G.prototype := by
    rw [G.mem_piece_iff]
    simp only [ResetMotion.physicalWidth,ResetMotion.siteWidth_nil,one_mul,
      show G.amplitude x = x.val from s.literal.amplitude_eq x,hx,true_and,ResetMotion.wordMap]
    exact ⟨fun ⟨y,hy,he⟩ ↦ smul_right_injective _ hx.ne' he ▸ hy,fun hy ↦ ⟨w,hy,rfl⟩⟩
  have hEq : upperHalfSpace 2 ∪ G.prototype = s.seed.frozenPhase := by
    rw [show G.prototype = _ from s.literal.data.prototype_eq]
    exact s.seed.root.frozen_eq
  rw [seedWitnessChart_apply,s.literal.data.base_eq,mem_union]
  exact (or_congr hUp hPiece).trans (Iff.of_eq (congrArg (fun D : Set (Ambient 3) ↦ w ∈ D) hEq))

/-- The root aperture and every positive-width descendant of the literal
continuous seed carry the three independent signed slab tests. -/
theorem G26ContinuousInitialSeed.all_amplitude_word_bands
    {t : Ambient 2 → ℝ} {B : GeneratorBounds t} (s : G26ContinuousInitialSeed B)
    (hDepth : SeedWitnessDepth s.seed.radius s.seed.η s.seed.q s.seed.depth)
    (x : Amp) (hx : 0 < x.val) :
    let G := s.literal.data.motion
    let e := seedWitnessChart s.seed.collar hx
    let W := resetDoublePyramid (sweepUnitBase 2) s.seed.b
    let δ := (1+slope)*seedWitnessError s.seed.η s.seed.q s.seed.depth
    2*δ < segmentTime 2 s.seed.radius ∧ 4*δ < slope*segmentTime 2 s.seed.radius ∧
      ∀ w (hw : 0 < G.siteWidth x w), WindowBands slope s.seed.radius 0
        ((e.trans (G.wordSimilarity x w hw)) ⁻¹' frontier (G.fluid x)) (e ⁻¹' W) δ := by
  intro G e W δ
  let ρ := s.seed.radius
  let H := seedWitnessTailBound s.seed.η
  let S := resetOctadicSide (s.seed.q+s.seed.depth)
  let E := seedWitnessError s.seed.η s.seed.q s.seed.depth
  have hρ : 0 < ρ := s.seed.radius_pos
  have hη := s.seed.thin_pos
  have hH : 0 < H := by dsimp [H,seedWitnessTailBound]; positivity
  have hS : 0 < S := resetOctadicSide_pos _
  have hE : 0 ≤ E := by change 0 ≤ 8*(1+slope)*H*S; positivity
  obtain ⟨hRoom,hSmall,hThin₁,hThin₂⟩ := hDepth
  let D := e ⁻¹' G.fluid x
  let F := e ⁻¹' (G.base ∪ G.piece x [])
  have hLayout : G.CenteredFirstGeneration x s.seed.b s.seed.η := by
    simpa only [s.literal.aperture_width_eq] using s.literal.data.first_generation x
  have hWindows (i : Option (Fin 2)) :
      ball (panelCenter slope ρ 0 i) (windowRadius ρ) ⊆ e ⁻¹' W := by
    have hR : windowRadius ρ ≤ affineRadius ρ := by unfold windowRadius affineRadius; linarith
    exact (ball_subset_ball hR).trans (seedWitnessChart_affineBall_subset_aperture s.seed hx x.property.2 i)
  have hFrozen (i : Option (Fin 2)) (z : Ambient 3)
      (hz : z ∈ ball (panelCenter slope ρ 0 i) (affineRadius ρ)) :
      z ∈ F ↔ 0 < panelLinear slope i (z-panelCenter slope ρ 0 i) :=
    (seed_root_mem_frozen s x hx z).trans (seed_frozen_mem_affine s.seed i hz)
  have hFD : F ⊆ D := by
    intro z hz
    change e z ∈ G.base ∪ G.piece x [] at hz
    change e z ∈ G.fluid x
    rw [G.fluid_eq_motionDomain]
    exact hz.elim Or.inl (fun hz ↦ Or.inr (mem_iUnion.mpr ⟨[],hz⟩))
  have hWidth : ∀ i, G.ratio x i ≤ S :=
    fun i ↦ ((G.ratio_bounds x i).2).trans_eq s.literal.contraction_eq
  have hBound : G.heightBound/(1-G.contraction) ≤ H := by
    have hS' : S ≤ 1/8 := by
      change (8:ℝ)⁻¹^(s.seed.q+s.seed.depth) ≤ 1/8
      have hq := s.seed.q_pos
      calc
        _ ≤ (8:ℝ)⁻¹^(1:ℕ) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = _ := by norm_num
    rw [show G.contraction = S from s.literal.contraction_eq]
    have hPos : 0 < 1-S := by linarith
    apply (div_le_iff₀ hPos).mpr
    apply s.literal.heightBound_le.trans
    have hh : 0 ≤ (4*(1+s.seed.η))*(1/8-S) := mul_nonneg (by positivity) (sub_nonneg.mpr hS')
    dsimp only [H,seedWitnessTailBound]
    nlinarith only [hh]
  have hNear (z : Ambient 3) (hz : z ∈ closure D) :
      ∃ w ∈ closure F, dist z w ≤ H*S := by
    have hz' : e z ∈ closure (G.fluid x) := by
      change z ∈ closure (e ⁻¹' G.fluid x) at hz
      rwa [← e.preimage_closure] at hz
    obtain ⟨y,hy,hd⟩ :=
      G.shadow_frozen_root_of_first_width s.literal.data.mounted x hS.le hWidth hz'
    refine ⟨e.symm y,?_,?_⟩
    · change e.symm y ∈ closure (e ⁻¹' (G.base ∪ G.piece x []))
      rw [← e.preimage_closure]
      simpa only [mem_preimage,e.apply_symm_apply] using hy
    · apply (mul_le_mul_iff_of_pos_left hx).mp
      change dist (e z) y ≤ _ at hd
      rw [← seedWitnessChart_dist s.seed.collar hx z (e.symm y)]
      change dist (e z) (e (e.symm y)) ≤ _
      rw [e.apply_symm_apply]
      exact hd.trans (by
        rw [show G.amplitude x = x.val from s.literal.amplitude_eq x,mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBound hS.le) hx.le)
  have hError : (1+slope)*(H*S) < E := by
    change _ < 8*(1+slope)*H*S
    linarith only [mul_pos hH hS]
  have hRoom' : E+H*S ≤ windowRadius ρ := by
    change E+4*H*S < windowRadius ρ at hRoom
    linarith only [hRoom,mul_pos hH hS]
  have hCmp := phase_of_nested_shadow (a := slope) (by norm_num) hρ
    (mul_pos hH hS).le hFD hNear hError hRoom' hFrozen
  have hBands := windowBands_of_phase_comparison (by norm_num : (0:ℝ) ≤ slope) hρ hE
    ((G.open_fluid x).preimage e.continuous) hSmall hWindows hFrozen hCmp
  have hBands' : WindowBands slope ρ 0 (e ⁻¹' frontier (G.fluid x)) (e ⁻¹' W) δ := by
    change WindowBands slope ρ 0 (frontier (e ⁻¹' G.fluid x)) (e ⁻¹' W) δ at hBands
    rw [← e.preimage_frontier] at hBands
    exact hBands
  refine ⟨hThin₁,hThin₂,?_⟩
  intro w hw
  let Q := G.wordSimilarity x w hw
  have hEq := G.fluid_word_agrees_of_first_generation x W
    (hLayout.cap_subset G) (hLayout.wordMap_subset G)
    (hLayout.wordMap_disjoint G) (hLayout.wordMap_flat G) w hw
  have hFr := frontier_agrees_in_open (isOpen_resetDoublePyramid _ _) hEq
  rw [← Q.preimage_frontier] at hFr
  apply hBands'.transfer_on hρ
  change e ⁻¹' (Q ⁻¹' frontier (G.fluid x) ∩ W) =
    e ⁻¹' (frontier (G.fluid x) ∩ W)
  rw [hFr]

private theorem no_local_translation_on_seed_word
    {t : Ambient 2 → ℝ} {B : GeneratorBounds t} (s : G26ContinuousInitialSeed B)
    (hDepth : SeedWitnessDepth s.seed.radius s.seed.η s.seed.q s.seed.depth)
    (x : Amp) (hx : 0 < x.val)
    (w : List s.literal.data.Label) (hw : 0 < s.literal.data.motion.siteWidth x w)
    {U : Set (Ambient 3)}
    (hRoom : s.literal.data.motion.wordSimilarity x w hw ''
      resetDoublePyramid (sweepUnitBase 2) s.seed.b ⊆ U)
    {v : Ambient 3} (hv : LocallyTranslates (frontier (s.literal.data.motion.fluid x)) U v) :
    v = 0 := by
  let G := s.literal.data.motion
  let E := seedWitnessChart s.seed.collar hx
  let Q := G.wordSimilarity x w hw
  let T := E.trans Q
  let r := G.siteWidth x w
  let L := G.wordTurn w
  let u := (r*x.val)⁻¹ • L.symm v
  obtain ⟨h₁,h₂,hBands⟩ := s.all_amplitude_word_bands hDepth x hx
  have hu : r • L (x.val • u) = v := by
    rw [map_smul,smul_smul,show u = (r*x.val)⁻¹ • L.symm v from rfl,
      map_smul,L.apply_symm_apply,smul_smul,mul_inv_cancel₀ (mul_pos hw hx).ne',one_smul]
  have he (z : Ambient 3) (a : ℝ) :
      E (z+a • u) = E z+a • (x.val • u) := by
    rw [seedWitnessChart_apply,seedWitnessChart_apply]
    simp only [← add_assoc,smul_add]
    rw [smul_comm x.val a u]
  have hShift (z : Ambient 3) (a : ℝ) :
      T (z+a • u) = T z+a • v := by
    change Q (E (z+a • u)) = Q (E z)+a • v
    rw [he]
    change G.wordSimilarity x w hw (E z+a • (x.val • u)) =
      G.wordSimilarity x w hw (E z)+a • v
    simp only [ResetMotion.wordSimilarity,exitSimilarity_apply,map_add,map_smul,smul_add,add_assoc]
    have hu' : r • x.val • L u = v := by simpa only [map_smul] using hu
    rw [smul_comm r a,hu']
  have hPull : LocallyTranslates (T ⁻¹' frontier (G.fluid x))
      (E ⁻¹' resetDoublePyramid (sweepUnitBase 2) s.seed.b) u := by
    intro z hz
    have hzU : T z ∈ U := hRoom ⟨E z,hz.2,rfl⟩
    obtain ⟨ε,hε,hA⟩ := hv (T z) ⟨hz.1,hzU⟩
    refine ⟨ε,hε,fun a ha ↦ ?_⟩
    change T (z+a • u) ∈ frontier (G.fluid x)
    rw [hShift]
    exact hA a ha
  have hZero := no_local_translation (by norm_num : (0:ℝ) < slope) s.seed.radius_pos
    (isClosed_frontier.preimage T.continuous) (hBands w hw) h₁ h₂ hPull
  rw [hZero,smul_zero,map_zero,smul_zero] at hu
  exact hu.symm

/-- At every positive attenuation the actual seed reference has no
nonzero local translation on any patch meeting its observation frontier. -/
theorem G26ContinuousInitialSeed.no_local_translation_in_active_observation
    {t : Ambient 2 → ℝ} {B : GeneratorBounds t} (s : G26ContinuousInitialSeed B)
    (hDepth : SeedWitnessDepth s.seed.radius s.seed.η s.seed.q s.seed.depth)
    (x : Amp) (hx : 0 < x.val) {U : Set (Ambient 3)} (hU : IsOpen U)
    (hMeet : ((frontier (s.reference.domain x.val) ∩ frameCylinder (initialRootBox 2)) ∩ U).Nonempty)
    {v : Ambient 3} (hv : LocallyTranslates (frontier (s.reference.domain x.val)) U v) :
    v = 0 := by
  let r := s.literal.data
  let G := r.motion
  let T := horizontalTranslate (centeredAttenuationMidpoint 2)
  let P := T ⁻¹' U
  have hP : IsOpen P := hU.preimage T.continuous
  have hb : 0 < r.aperture_width := by linarith [r.thin_positive,r.thin_lt_aperture]
  have hηb : s.seed.η < r.aperture_width := by linarith [r.thin_positive,r.thin_lt_aperture]
  have hWorld : s.reference.domain x.val = T '' G.fluid x := r.world_domain x
  have hAp := centered_resetDoublePyramid_eq_rootDoublePyramid (n := 1) hb
  have hMeet' : (doublePyramidRoot (G.fluid x) 0 1 r.aperture_width ∩ P).Nonempty := by
    obtain ⟨y,⟨hyF,hyC⟩,hyU⟩ := hMeet
    rw [hWorld,← T.image_frontier] at hyF
    obtain ⟨z,hzF,rfl⟩ := hyF
    have hzC : z ∈ frameCylinder (centeredAttenuationRootBox 2) := by
      apply T.injective.mem_set_image.mp
      change T z ∈ horizontalTranslate (centeredAttenuationMidpoint 2) '' _
      rwa [horizontalTranslate_centeredAttenuationRootCylinder]
    have hW := centeredFrontier_inter_root_subset_aperture hηb
      (fun _ hz ↦ G.centered_frontier_thin_from_global_lower r.thin_positive.le x r.base_eq
        (r.lower_thin x) hz) ⟨hzF,hzC⟩
    exact ⟨z,⟨hzF,hAp ▸ hW⟩,hyU⟩
  have hShape : OutwardPhaseModels 2 s.seed.K s.seed.M s.seed.τ (G.fluid x) := by
    simpa only [s.literal.phase_constants_eq] using s.literal.data.phase x
  have hK : 1 ≤ s.seed.K := by linarith [s.seed.phase_K_ge]
  obtain ⟨cells,hCells⟩ := r.exists_centered_return_cells x
  obtain ⟨n,_,w,hw,hRoom,_,_⟩ := exists_full_reset_word_in_active_patch G x
    (by decide : 0 < 2) hK s.seed.root.phase_M s.seed.root.phase_τ_pos s.seed.root.phase_τ_bound hShape
    0 hb cells (by simpa only [hAp] using hCells) hP hMeet' 1
  have hSub : G.wordSimilarity x (List.ofFn w) hw ''
      resetDoublePyramid (sweepUnitBase 2) s.seed.b ⊆ P := by
    have hEqW : resetDoublePyramid (sweepUnitBase 2) s.seed.b =
        rootDoublePyramid (0 : Ambient 3) 1 r.aperture_width :=
      (congrArg (resetDoublePyramid (sweepUnitBase 2)) s.literal.aperture_width_eq.symm).trans hAp
    exact (image_mono hEqW.subset).trans (subset_closure.trans (hRoom.trans inter_subset_right))
  have hv' : LocallyTranslates (frontier (G.fluid x)) P v := by
    rw [hWorld,← T.image_frontier] at hv
    intro z hz
    obtain ⟨a,ha,hSteps⟩ := hv (T z) ⟨mem_image_of_mem T hz.1,hz.2⟩
    refine ⟨a,ha,fun t ht ↦ ?_⟩
    apply T.injective.mem_set_image.mp
    have hT : T (z+t • v) = T z+t • v := by
      simp only [T,horizontalTranslate_apply,add_assoc]
    rw [hT]
    exact hSteps t ht
  exact no_local_translation_on_seed_word s hDepth x hx (List.ofFn w) hw hSub hv'

/-- Choose the seed at one depth satisfying both the existing strict
score and the uniform positive-attenuation witness budget. -/
theorem exists_g26ContinuousInitialSeed_with_all_amplitude_witness
    {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (HS : HighSiteEstimates B) :
    ∃ s : G26ContinuousInitialSeed B,
      21667200125/1907769991315986 < s.reference.score 1 ∧
      ∀ x : Amp, 0 < x.val → ∀ U : Set (Ambient 3), IsOpen U →
        ((frontier (s.reference.domain x.val) ∩ frameCylinder (initialRootBox 2)) ∩ U).Nonempty →
        ∀ v : Ambient 3, LocallyTranslates (frontier (s.reference.domain x.val)) U v → v = 0 := by
  obtain ⟨s,hDepth⟩ := exists_g26PositiveInitialSeed_of_eventual_depth B HS SeedWitnessDepth
    (fun _ _ q hρ hη _ ↦ eventually_seedWitnessDepth hρ hη q)
  obtain ⟨r⟩ := s.exists_centeredLiteral
  let S : G26ContinuousInitialSeed B := ⟨s,r⟩
  refine ⟨S,S.full_score,fun x hx U hU hMeet v hv ↦ ?_⟩
  exact S.no_local_translation_in_active_observation hDepth x hx hU hMeet hv

/-- The same positive seed in the forward interface already satisfies
rigidity throughout positive attenuation. -/
theorem exists_g26PositiveReference_seed_rigid
    {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (HS : HighSiteEstimates B) :
    ∃ r : G26PositiveReference 0, 21667200125/1907769991315986 < r.data.reference.score 1 ∧
      G26ReferenceRigid r.data.reference := by
  obtain ⟨s,hScore,hRigidity⟩ := exists_g26ContinuousInitialSeed_with_all_amplitude_witness B HS
  exact ⟨s.toPositiveReference,hScore,hRigidity⟩

#print axioms eventually_seedWitnessDepth
#print axioms G26ContinuousInitialSeed.all_amplitude_word_bands
#print axioms G26ContinuousInitialSeed.no_local_translation_in_active_observation
#print axioms exists_g26ContinuousInitialSeed_with_all_amplitude_witness
#print axioms exists_g26PositiveReference_seed_rigid

end
end ABG5.HighSeedReference
