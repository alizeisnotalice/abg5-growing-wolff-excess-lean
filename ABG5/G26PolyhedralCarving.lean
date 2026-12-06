module

public import ABG5.G26PolyhedralAtlas
public import ABG5.AttenuationRootSiteCount

/-! The fixed maximal octadic labels on the actual polyhedral terminal atlas. -/

@[expose] public section

namespace ABG5

noncomputable section

open Harmonic Metric Set

variable {d : ℕ} {C : Type*} {chart : C → TiltedTerminalChart d}
  {A : ℝ} {minLevel : ℕ}

local notation "Sites" => TiltedTerminalSite chart (frameUnitOpenCube d)
  (IsometryEquiv.refl _) A minLevel

/-- The actual open base of a selected cube, recorded as a box. -/
def TiltedTerminalSite.packingBox (s : Sites) : Box (Fin d) :=
  ⟨fun j => (s.1.2.2 j : ℝ) * s.width, fun _ => s.width⟩

private theorem mem_packingBox_iff (s : Sites) (v : Ambient d) :
    v.ofLp ∈ frameInterior s.packingBox ↔ v ∈ resetOctadicCube s.1.2.1 s.1.2.2 := by
  simp only [frameInterior, TiltedTerminalSite.packingBox, resetOctadicCube,
    TiltedTerminalSite.width, mem_ofPred_eq, add_mul, one_mul]

private theorem packingBox_mem_patch (s : Sites) (hA : 0 < A) {v : Ambient d}
    (hv : v.ofLp ∈ frameInterior s.packingBox) : v ∈ (chart s.1.1).patch := by
  have h := (s.2.1.2 v ((mem_packingBox_iff s v).mp hv)).trans (min_le_left _ _)
  by_contra hnot
  rw [infDist_zero_of_mem hnot] at h
  exact (mul_pos hA (resetOctadicSide_pos _)).not_ge h

private def packingContainer (d : ℕ) (R : ℝ) : Box (Fin d) :=
  ⟨fun _ => -(R+1), fun _ => 2*(R+1)⟩

private theorem packingBox_subset_container (s : Sites) (hA : 0 < A) {R : ℝ}
    (hPatch : ∀ c v, v ∈ (chart c).patch → ∀ j : Fin d, |v j| ≤ R) :
    frameInterior s.packingBox ⊆ frameInterior (packingContainer d R) := by
  intro v hv j
  let u : Ambient d := WithLp.toLp 2 v
  have hu : u.ofLp ∈ frameInterior s.packingBox := hv
  have h := abs_le.mp (hPatch s.1.1 u (packingBox_mem_patch s hA hu) j)
  change -(R+1) < v j ∧ v j < -(R+1)+2*(R+1)
  change -R ≤ v j ∧ v j ≤ R at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private theorem disjoint_packingBoxes_on_face (c : C) :
    {s : Sites | s.1.1 = c}.PairwiseDisjoint (fun s => frameInterior s.packingBox) := by
  intro s hs t ht hst
  have hst' : (s.1.2.1,s.1.2.2) ≠ (t.1.2.1,t.1.2.2) := by
    intro h
    apply hst
    refine Subtype.ext ?_
    exact Prod.ext (hs.trans ht.symm) h
  have hChart : t.1.1 = s.1.1 := ht.trans hs.symm
  have ht' : ResetOctadicMaximal
      (resetOctadicClearance (chart s.1.1).patchᶜ (frameUnitOpenCube d) (chart s.1.1).pose
        (IsometryEquiv.refl _)) A minLevel t.1.2.1 t.1.2.2 := by
    rw [← hChart]
    exact t.2
  have hDis := resetOctadicMaximal_disjoint s.2 ht' hst'
  refine Set.disjoint_left.mpr fun v hv hw => ?_
  let w : Ambient d := WithLp.toLp 2 v
  exact Set.disjoint_left.mp hDis ((mem_packingBox_iff s w).mp hv)
    ((mem_packingBox_iff t w).mp hw)

/-- A geometric bound for every positive size threshold on the identical
physical labels used by the signed carving. -/
theorem TiltedTerminalSite.exists_geometric_packing_count [Fintype C] (hA : 0 < A)
    (hbChart : ∀ c, Bornology.IsBounded (chart c).patch) :
    ∃ R > (0 : ℝ), ∀ u > (0 : ℝ),
      let S := {s : Sites | u ≤ s.width}
      S.Finite ∧ (S.ncard : ℝ) ≤ (Fintype.card C : ℝ) * (2*(R+1))^d/u^d := by
  have hb : Bornology.IsBounded (⋃ c, (chart c).patch) := Bornology.isBounded_iUnion.mpr hbChart
  obtain ⟨R,hR,hRN⟩ := hb.exists_pos_norm_le
  have hPatch (c : C) (v : Ambient d) (hv : v ∈ (chart c).patch) (j : Fin d) :
      |v j| ≤ R :=
    ((Real.norm_eq_abs _).symm ▸ PiLp.norm_apply_le v j).trans (hRN v (mem_iUnion_of_mem c hv))
  refine ⟨R,hR,fun u hu => ?_⟩
  let S := {s : Sites | u ≤ s.width}
  let part (c : C) := {s : Sites | s.1.1 = c ∧ u ≤ s.width}
  have hS : S = ⋃ c, part c := by
    ext s
    exact ⟨fun hs => mem_iUnion.mpr ⟨s.1.1,rfl,hs⟩,
      fun hs => (mem_iUnion.mp hs).choose_spec.2⟩
  have hPart (c : C) : (part c).Finite ∧ ((part c).ncard : ℝ) ≤ (2*(R+1))^d/u^d := by
    apply finite_and_card_le_of_cube_packing (part c) TiltedTerminalSite.packingBox
      TiltedTerminalSite.width (r := 2*(R+1)) (by positivity) hu
      (root := packingContainer d R) (fun _ => rfl)
      (fun _ _ _ => rfl)
    · exact fun _ hs => hs.2
    · exact fun s _ => packingBox_subset_container s hA hPatch
    · exact fun s hs t ht hst => disjoint_packingBoxes_on_face c hs.1 ht.1 hst
  change S.Finite ∧ _
  refine ⟨hS ▸ finite_iUnion (fun c => (hPart c).1), ?_⟩
  calc
    (S.ncard : ℝ) ≤ ∑ c, ((part c).ncard : ℝ) := by
      rw [hS, ← Nat.cast_sum]
      exact_mod_cast Set.ncard_iUnion_le_of_fintype part
    _ ≤ ∑ _c : C, (2*(R+1))^d/u^d := Finset.sum_le_sum fun c _ => (hPart c).2
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

/-- The packing structure uses the same sites, cube widths, and support
as the physical carving. The chosen edge certificate is an explicit input
to this adapter. -/
theorem TiltedTerminalSite.exists_fixedTerminalFacePacking [Finite C] (hd : 0 < d)
    (hA : 0 < A) {b L : ℝ} (hb : 0 < b)
    (hbChart : ∀ c, Bornology.IsBounded (chart c).patch)
    {E : Type*} (cut : E → TerminalAffineCut (d+1))
    (hInside : ∀ s : Sites, s.support b ⊆ frameCylinder (initialRootBox d))
    (hNear : ∀ (s : Sites) z, z ∈ s.support b → ∃ j q,
      q ∈ (cut j).points ∧ dist z q < L*s.width)
    (hDis : Pairwise fun s t : Sites => Disjoint (s.support b) (t.support b)) :
    ∃ P : FixedTerminalPrototype d Sites E L, (∀ s, P.support s = s.support b) ∧
      (∀ s, P.side s = s.width) ∧ Nonempty (FixedTerminalFacePacking P C) := by
  have hPatchB : Bornology.IsBounded (⋃ c, (chart c).patch) := Bornology.isBounded_iUnion.mpr hbChart
  obtain ⟨R,hR,hRN⟩ := hPatchB.exists_pos_norm_le
  have hPatch (c : C) (v : Ambient d) (hv : v ∈ (chart c).patch) (j : Fin d) :
      |v j| ≤ R :=
    ((Real.norm_eq_abs _).symm ▸ PiLp.norm_apply_le v j).trans (hRN v (mem_iUnion_of_mem c hv))
  let P : FixedTerminalPrototype d Sites E L :=
    ⟨fun s => s.support b, TiltedTerminalSite.width, fun j => (cut j).direction,
      fun j => (cut j).anchor, fun j => (cut j).codim, hInside, hNear⟩
  refine ⟨P, fun _ => rfl, fun _ => rfl, ⟨?_⟩⟩
  refine ⟨fun s => s.1.1, fun c => (chart c).pose ∘ resetFrameBasePoint, ?_,
    TiltedTerminalSite.packingBox, fun _ => packingContainer d R,
    fun _ => 2*(R+1), fun _ => by positivity, fun _ _ => rfl, fun _ _ => rfl,
    fun s => packingBox_subset_container s hA hPatch, ?_, fun _ _ _ _ _ hst => hDis hst⟩
  · intro c
    apply Isometry.of_dist_eq
    intro x y
    change dist ((chart c).pose (resetFrameBasePoint x)) ((chart c).pose (resetFrameBasePoint y)) = _
    rw [(chart c).pose.dist_eq, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_castSucc]
    simp [resetFrameBasePoint]
  · intro s v hv
    have hCube := (mem_packingBox_iff s v).mp hv
    have hQne : (resetOctadicCube s.1.2.1 s.1.2.2)ᶜ.Nonempty := by
      let j : Fin d := ⟨0, hd⟩
      refine ⟨EuclideanSpace.single j ((s.1.2.2 j : ℝ)*s.width), fun h => ?_⟩
      exact (lt_irrefl ((s.1.2.2 j : ℝ)*s.width)) (by
        simpa [EuclideanSpace.single, TiltedTerminalSite.width] using (h j).1)
    have hQOpen : IsOpen (resetOctadicCube s.1.2.1 s.1.2.2) := by
      let I (j : Fin d) : Set (Ambient d) :=
        {x | (s.1.2.2 j : ℝ)*s.width < x j ∧ x j < ((s.1.2.2 j : ℝ)+1)*s.width}
      have hQ : resetOctadicCube s.1.2.1 s.1.2.2 = ⋂ j, I j := by
        ext p
        simp [resetOctadicCube, I, TiltedTerminalSite.width]
      rw [hQ]
      exact isOpen_iInter_of_finite fun j =>
        (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ j)).inter
          (isOpen_lt (PiLp.continuous_apply 2 _ j) continuous_const)
    have hDist : 0 < infDist v (resetOctadicCube s.1.2.1 s.1.2.2)ᶜ :=
      (hQOpen.isClosed_compl.notMem_iff_infDist_pos hQne).mp (by simpa)
    refine ⟨resetFrameBasePoint v, ?_, rfl⟩
    change |(resetFrameBasePoint v) (Fin.last d)| <
      b * infDist (dropLast (resetFrameBasePoint v)) (resetOctadicCube s.1.2.1 s.1.2.2)ᶜ
    rw [resetFrameBasePoint_drop]
    simpa [resetFrameBasePoint] using mul_pos hb hDist

/-- The actual frozen frontier in the root aperture is covered by the
selected cubes' full open supports away from the affine atlas seams and
all octadic grid cuts. -/
theorem TiltedTerminalSite.frozen_uncovered_subset_cuts
    {E : Type*} (seam : E → TerminalAffineCut (d+1)) {F : Set (Ambient (d+1))}
    {b η : ℝ} (hd : 0 < d) (hA : 0 < A) (hb : 0 < b)
    (hMark : frontier F ∩ resetDoublePyramid (frameUnitOpenCube d) η ⊆
      (⋃ c, (chart c).physicalPatch) ∪ ⋃ j, (seam j).points) :
    (frontier F ∩ resetDoublePyramid (frameUnitOpenCube d) η) \
      (⋃ s : Sites, s.support b) ⊆ tiltedTerminalCuts chart seam := by
  intro x hx
  rcases hMark hx.1 with hFace | hSeam
  · obtain ⟨c,hc⟩ := mem_iUnion.mp hFace
    by_contra hNot
    have hCuts (k : ℕ) (j : Fin d) (m : ℤ) : x ∉ ((chart c).gridCut k j m).points := by
      intro h
      exact hNot (Or.inr (mem_iUnion.mpr ⟨c, mem_iUnion.mpr
        ⟨k, mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨m, h⟩⟩⟩⟩))
    have hRoot : x ∈ (IsometryEquiv.refl _) '' resetDoublePyramid (frameUnitOpenCube d) η :=
      ⟨x,hx.1.2,rfl⟩
    obtain ⟨s,hs⟩ := TiltedTerminalSite.exists_mem_support_of_mem_patch (minLevel := minLevel)
      hd hc hRoot hCuts hA hb
    exact hx.2 (mem_iUnion.mpr ⟨s,hs⟩)
  · exact Or.inl hSeam


/-- Apply signed maximal octadic carving directly to the actual world
cap. Every selected cube has a full aperture, inside-positive orientation
and the same fixed labels for the size count and the exceptional cuts. -/
theorem exists_g26WorldCap_polyhedralCarving {n : ℕ}
    (D : Set (Ambient (n+1+1))) {V : Set (Ambient (n+1+1))}
    {A B U b η : ℝ} (minLevel : ℕ)
    (hA : 0 < A) (hB : 0 ≤ B) (hU : 0 < U) (hb : 0 < b) (hη : 0 ≤ η) (hBη : B < η)
    (hFit : b ≤ ((η-B)/(1+η))*A) (hDisk : (1+2*U)*(2*b) ≤ A)
    (hUniform : UniformPhaseModel (upperHalfSpace (n+1) ∪ g26CenteredCap D B) U)
    (hAffine : FiniteAffineSet (upperHalfSpace (n+1) ∪ g26WorldCap D B))
    (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    (hRoot : resetDoublePyramid (frameUnitOpenCube (n+1)) η ⊆ V) :
    let F := upperHalfSpace (n+1) ∪ g26WorldCap D B
    ∃ m : ℕ, ∃ T : Fin m → TerminalAffineTest (n+1+1),
      ∃ chart : TerminalFacetIndex T F V → TiltedTerminalChart (n+1),
        let J := TiltedTerminalSite chart (frameUnitOpenCube (n+1)) (IsometryEquiv.refl _) A minLevel
        (∀ c, Bornology.IsBounded (chart c).patch) ∧
        (∀ c, (chart c).InsidePositive F) ∧
        Pairwise (fun c c' => Disjoint (chart c).physicalPatch (chart c').physicalPatch) ∧
        (∀ s : J, (fun z => s.centralCenter+s.width • s.centralTurn z) ''
          resetDoublePyramid (terminalUnitBase (n+1)) b = s.support b) ∧
        (∀ s : J, s.support b ⊆ resetDoublePyramid (frameUnitOpenCube (n+1)) η) ∧
        Pairwise (fun s t : J => Disjoint (s.support b) (t.support b)) ∧
        (∀ (s : J) z, z ∈ resetDoublePyramid (sweepUnitBase (n+1)) b →
          (s.centralCenter+s.width • s.centralTurn z ∈ F ↔ z ∈ upperHalfSpace (n+1))) ∧
        ((frontier F ∩ resetDoublePyramid (frameUnitOpenCube (n+1)) η) \
          (⋃ s : J, s.support b) ⊆ tiltedTerminalCuts chart (terminalSeam T)) ∧
        ∃ K : ℝ, 0 ≤ K ∧ ∀ u > 0,
          {s : J | u ≤ s.width}.Finite ∧ ({s : J | u ≤ s.width}.ncard : ℝ) ≤ K/u^(n+1) := by
  intro F
  have hWorld : UniformPhaseModel F U := g26WorldCap_phase hUniform
  have hC : HasExteriorCorkscrews F :=
    hasExteriorCorkscrews_of_twoSidedPhaseBalls (by positivity) hWorld.corkscrews
  obtain ⟨m,T,chart,hBdd,_,hChartDis,hCover,hInterior⟩ :=
    hAffine.exists_tiltedTerminal_atlas (Nat.succ_pos n) hWorld.isOpen hC hV hVb
  have hSign (c) : (chart c).InsidePositive F := by
    obtain ⟨S,hS,hPS,hHalf⟩ := hInterior c
    exact (chart c).insidePositive_of_open_neighborhood hS hPS hHalf
  obtain ⟨hMount,hInside,hDis,hFlat⟩ :=
    g26WorldCap_signedTerminalGeometry (chart := chart) (minLevel := minLevel) D
      hA hB hU hb hη hBη hFit hDisk hUniform hSign hChartDis
  obtain ⟨r,hr,hCount⟩ := TiltedTerminalSite.exists_geometric_packing_count
    (minLevel := minLevel) hA hBdd
  refine ⟨m,T,chart,hBdd,hSign,hChartDis,hMount,hInside,hDis,hFlat,?_,?_⟩
  · exact TiltedTerminalSite.frozen_uncovered_subset_cuts (terminalSeam T)
      (Nat.succ_pos n) hA hb (tiltedTerminal_marking_of_atlas hRoot hCover)
  · refine ⟨(Fintype.card (TerminalFacetIndex T F V) : ℝ) * (2*(r+1))^(n+1),
      by positivity, hCount⟩

end

end ABG5
