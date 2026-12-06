module

public import ABG5.AttenuationFrameDisjoint

/-! Exact normalized first-generation geometry from signed central sites and the physical frame. -/

@[expose] public section

namespace ABG5

open Harmonic Set Metric
open scoped Pointwise

noncomputable section

local notation "Amplitude" => Icc (0 : ℝ) 1

variable {d : ℕ} {X I : Type*} [TopologicalSpace X]

private theorem attenuationUnitCenter_height (d : ℕ) :
    attenuationUnitCenter d (Fin.last d) = 0 := by
  simp [attenuationUnitCenter,resetFrameBasePoint]

theorem worldRootShift_mem_upperHalfSpace (z : Ambient (d+1)) :
    attenuationUnitCenter d+z ∈ upperHalfSpace d ↔ z ∈ upperHalfSpace d := by
  change 0 < (attenuationUnitCenter d+z) (Fin.last d) ↔ 0 < z (Fin.last d)
  rw [PiLp.add_apply,attenuationUnitCenter_height,zero_add]

theorem centralAttenuationPlacement_mem_upperHalfSpace {x : ℝ} (hx : 0 < x)
    (z : Ambient (d+1)) :
    centralAttenuationPlacement x z ∈ upperHalfSpace d ↔ z ∈ upperHalfSpace d := by
  change 0 < (centralAttenuationPlacement x z) (Fin.last d) ↔ 0 < z (Fin.last d)
  simp [centralAttenuationPlacement, horizontalLayer, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    mul_pos_iff_of_pos_left hx]

theorem centralAttenuationPlacement_injective {x : ℝ} (hx : 0 < x) :
    Function.Injective (@centralAttenuationPlacement d x) :=
  fun _ _ h ↦ smul_right_injective (Ambient (d+1)) hx.ne' (add_left_cancel h)

theorem ResetMotion.worldRootShift_piece_nil
    (G : ResetMotion (d+1) X I) (t : X) (cap : Set (Ambient (d+1)))
    (hCap : G.prototype = (fun z ↦ z-attenuationUnitCenter d) '' cap) :
    (fun z ↦ attenuationUnitCenter d+z) '' G.piece t [] =
      if 0 < G.amplitude t then centralAttenuationPlacement (G.amplitude t) '' cap else ∅ := by
  by_cases hPos : 0 < G.amplitude t
  · rw [ite_eq_left hPos]
    have hRoot : G.piece t [] = (fun z ↦ G.amplitude t • z) '' G.prototype := by
      ext y
      have hp : 0 < G.physicalWidth t [] := by simpa [ResetMotion.physicalWidth] using hPos
      rw [G.mem_piece_iff]
      simp only [mem_image,hp,true_and,ResetMotion.wordMap]
    rw [hRoot,hCap,image_image,image_image]
    congr 1
    funext z
    have he := centralAttenuationPlacement_sub_rootCenter (G.amplitude t) z
    change attenuationUnitCenter d + G.amplitude t • (z-attenuationUnitCenter d) =
      centralAttenuationPlacement (G.amplitude t) z
    rw [← he]
    abel
  · have hRoot : G.piece t [] = ∅ := by
      ext z
      rw [G.mem_piece_iff]
      have hp : ¬0 < G.physicalWidth t [] := by simpa [ResetMotion.physicalWidth] using hPos
      simp [hp]
    rw [hRoot,image_empty,ite_eq_right hPos]

/-- The physical frozen phase in world coordinates is exactly the old
cap scaled into the central box together with the original half-space. -/
theorem ResetMotion.worldRootShift_frozen
    (G : ResetMotion (d+1) X I) (t : X) (cap : Set (Ambient (d+1)))
    (hBase : G.base = upperHalfSpace d)
    (hCap : G.prototype = (fun z ↦ z-attenuationUnitCenter d) '' cap) (z : Ambient (d+1)) :
    z ∈ G.base ∪ G.piece t [] ↔ attenuationUnitCenter d+z ∈
      upperHalfSpace d ∪ (if 0 < G.amplitude t then centralAttenuationPlacement (G.amplitude t) '' cap else ∅) := by
  rw [← G.worldRootShift_piece_nil t cap hCap, hBase, mem_union, mem_union,
    worldRootShift_mem_upperHalfSpace]
  apply or_congr_right
  exact ((IsometryEquiv.addLeft (attenuationUnitCenter d)).injective.mem_set_image).symm

section Geometry

variable {n : ℕ} {Sites Edges Faces : Type*} {A L : ℝ}
    {P : FixedTerminalPrototype (n+1) Sites Edges L}
variable [Fintype Faces] (packing : FixedTerminalFacePacking P Faces)
    (hA : 0 < A) (minLevel : ℕ)
    (cap : Set (Ambient (n+1+1))) (hOpen : IsOpen cap)
    (center : Sites → Ambient (n+1+1))
    (turn : Sites → Ambient (n+1+1) ≃ₗᵢ[ℝ] Ambient (n+1+1))
    {R B C q : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hCap : ∀ x ∈ cap, ‖x‖ ≤ R)
    (hFlatBound : ∀ x : ℝ, ∀ i : AttenuationFlatSite (n+1), ‖attenuationFrameCenteredOffset x i‖ ≤ B)
    (hCenterBound : ∀ i, ‖center i - attenuationUnitCenter (n+1)‖ ≤ C)
    (hq : q < 1) (hSides : ∀ i, P.side i ∈ Icc (0 : ℝ) q)
    (hLevel : resetOctadicSide minLevel ≤ q)

local notation "G" => centeredAttenuationMotion packing hA minLevel cap hOpen center turn
  hR hB hC hCap hFlatBound hCenterBound hq hSides hLevel

theorem centeredAttenuationMotion_clockActive
    (x : Amplitude) (i : AttenuationLabel (n+1) Sites) (hi : 0 < (G).ratio x i) :
    attenuationRootSiteActive A minLevel x.val i := by
  have hp := attenuationClockSide_large P (A := A) x.property.1 hi minLevel
  have hMem : i ∈ {j | (G).ratio x i ≤ attenuationClockSide P A minLevel x.val j} := by
    change (G).ratio x i ≤ attenuationClockSide P A minLevel x.val i
    exact le_rfl
  rw [hp, attenuationRootLargeSites_eq_labels P x.property.1 hi] at hMem
  exact hMem.1

/-- Positive flat-frame and central words have the same signs as their
normalized coordinates. On a frame word this follows from the disjoint
physical cap and frame cylinders. On a central word the fixed signed
mark is transported by the positive physical homothety. -/
theorem centeredAttenuationMotion_firstLevel_flat
    (x : Amplitude) (i : AttenuationLabel (n+1) Sites) (b : ℝ) (hi : 0 < (G).ratio x i)
    (worldCap : Set (Ambient (n+1+1)))
    (hWorld : cap = (fun z ↦ z-attenuationUnitCenter (n+1)) '' worldCap)
    (hWorldRoot : worldCap ⊆ frameCylinder (initialRootBox (n+1)))
    (hCentralSite : ∀ j, (fun z ↦ center j + P.side j • turn j z) ''
      resetDoublePyramid (terminalUnitBase (n+1)) b = P.support j)
    (hCentralFlat : ∀ j u, u ∈ resetDoublePyramid (sweepUnitBase (n+1)) b →
      (center j+P.side j • turn j u ∈ upperHalfSpace (n+1) ∪ worldCap ↔ u ∈ upperHalfSpace (n+1)))
    (u : Ambient (n+1+1)) (hu : u ∈ resetDoublePyramid (sweepUnitBase (n+1)) b) :
    (G).wordMap x [i] u ∈ (G).base ∪ (G).piece x [] ↔ u ∈ (G).base := by
  have hBase : (G).base = upperHalfSpace (n+1) := rfl
  have hPr : (G).prototype = (fun z ↦ z-attenuationUnitCenter (n+1)) '' worldCap := hWorld
  let y := attenuationUnitCenter (n+1)+(G).wordMap x [i] u
  rw [(G).worldRootShift_frozen x worldCap hBase hPr, hBase]
  change y ∈ upperHalfSpace (n+1) ∪
    (if 0 < x.val then centralAttenuationPlacement x.val '' worldCap else ∅) ↔ _
  have hActive := centeredAttenuationMotion_clockActive packing hA minLevel cap hOpen center turn
    hR hB hC hCap hFlatBound hCenterBound hq hSides hLevel x i hi
  cases i with
  | inl j =>
      have hY : y ∈ attenuationRootSiteSupport P x.val b (.inl j) := by
        rw [← centeredAttenuationMotion_worldSupport packing hA minLevel cap hOpen center turn
          hR hB hC hCap hFlatBound hCenterBound hq hSides hLevel x (.inl j) b hi hCentralSite]
        refine ⟨(G).wordMap x [Sum.inl j] u, ?_, rfl⟩
        have hWidth : 0 < (G).siteWidth x [Sum.inl j] := by simpa using hi
        rw [ResetMotion.wordAperture,ite_eq_left hWidth]
        exact ⟨u,hu,rfl⟩
      rw [attenuationFrame_support_flat x.property hA j hActive.1 hActive.2 hWorldRoot hY]
      have hOffset := attenuationFrameCenteredOffset_eq_of_active x.property hA j hActive.1 hActive.2
      change 0 < (attenuationUnitCenter (n+1) +
        (attenuationFrameCenteredOffset x.val j + attenuationClockSide P A minLevel x.val (.inl j) • u))
          (Fin.last (n+1)) ↔ _
      rw [hOffset]
      change _ ↔ 0 < u (Fin.last (n+1))
      simp only [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,
        attenuationUnitCenter_height,zero_sub,sub_zero,zero_add]
      have hFoot : resetFrameBasePoint (attenuationFrameRelativeCenter x.val j) (Fin.last (n+1)) = 0 :=
        by simp [resetFrameBasePoint]
      rw [hFoot,zero_add]
      exact mul_pos_iff_of_pos_left (show 0 < attenuationClockSide P A minLevel x.val (.inl j) from hi)
  | inr j =>
      have hPos : 0 < x.val := hActive
      rw [ite_eq_left hPos]
      have hY : y = centralAttenuationPlacement x.val (center j+P.side j • turn j u) := by
        have hEq := centralAttenuationPlacement_sub_rootCenter x.val (center j+P.side j • turn j u)
        rw [show center j+P.side j • turn j u - attenuationUnitCenter (n+1) =
          (center j-attenuationUnitCenter (n+1))+P.side j • turn j u by abel,
          smul_add,smul_smul] at hEq
        change attenuationUnitCenter (n+1) +
          (x.val • (center j - attenuationUnitCenter (n+1)) +
            (x.val*P.side j) • turn j u) = _
        rw [← hEq]
        abel
      rw [hY,mem_union,centralAttenuationPlacement_mem_upperHalfSpace hPos,
        (centralAttenuationPlacement_injective hPos).mem_set_image,← mem_union]
      exact hCentralFlat j u hu


/-- The physical world support calculation supplies all normalized
first-level tests for the recursive centered motion. The only signed
placement input is the fixed central prototype before attenuation. -/
theorem centeredAttenuationMotion_firstLevel_geometry
    (x : Amplitude) {b η : ℝ} (hb : 0 < b) (hη : 0 < η) (hηb : η ≤ b) (hFit : b ≤ η*A)
    (worldCap : Set (Ambient (n+1+1)))
    (hWorld : cap = (fun z ↦ z-attenuationUnitCenter (n+1)) '' worldCap)
    (hCapThin : worldCap ⊆ resetDoublePyramid (frameUnitOpenCube (n+1)) η)
    (hCentralSite : ∀ j, (fun z ↦ center j + P.side j • turn j z) ''
      resetDoublePyramid (terminalUnitBase (n+1)) b = P.support j)
    (hCentralThin : ∀ j, P.support j ⊆ resetDoublePyramid (frameUnitOpenCube (n+1)) η)
    (hCentralDis : Pairwise fun i j ↦ Disjoint (P.support i) (P.support j))
    (hCentralFlat : ∀ j u, u ∈ resetDoublePyramid (sweepUnitBase (n+1)) b →
      (center j+P.side j • turn j u ∈ upperHalfSpace (n+1) ∪ worldCap ↔ u ∈ upperHalfSpace (n+1))) :
    let F := (G).activeMotion x
    let hp := (G).activeMotion_ratio_pos x
    let W := resetDoublePyramid (sweepUnitBase (n+1)) b
    (F.piece () [] ⊆ W) ∧
    (F.piece () [] \ upperHalfSpace (n+1) ⊆ closedThinPyramid 0 1 η) ∧
    (∀ i, F.placedWord () hp [i] '' W ⊆ W) ∧
    Pairwise (fun i j ↦ Disjoint
      (F.placedWord () hp [i] '' W) (F.placedWord () hp [j] '' W)) ∧
    (∀ i u, u ∈ W → (F.placedWord () hp [i] u ∈ F.base ∪ F.piece () [] ↔ u ∈ F.base)) ∧
    (∀ i, F.placedWord () hp [i] '' W ⊆ closedThinPyramid 0 1 η) := by
  let F := (G).activeMotion x
  let hp := (G).activeMotion_ratio_pos x
  let W := resetDoublePyramid (sweepUnitBase (n+1)) b
  let T := resetDoublePyramid (sweepUnitBase (n+1)) η
  let e := IsometryEquiv.addLeft (attenuationUnitCenter (n+1))
  have hTW : T ⊆ W := by
    intro z hz
    exact (show |z (Fin.last (n+1))| < η*resetWall (sweepUnitBase (n+1)) z from hz).trans_le
      (mul_le_mul_of_nonneg_right hηb infDist_nonneg)
  have hRet (S : Set (Ambient (n+1+1))) (hS : e '' S ⊆
      resetDoublePyramid (frameUnitOpenCube (n+1)) η) : S ⊆ T := by
    have he : e '' T = resetDoublePyramid (frameUnitOpenCube (n+1)) η := by
      change (fun z ↦ attenuationUnitCenter (n+1)+z) '' resetDoublePyramid (sweepUnitBase (n+1)) η = _
      rw [← terminalUnitBase_eq_sweepUnitBase]
      exact image_translate_terminalUnitPyramid η
    rw [← he] at hS
    exact fun z hz ↦ e.injective.mem_set_image.mp (hS (mem_image_of_mem e hz))
  have hCapInside : F.piece () [] ⊆ T := by
    rw [ResetMotion.activeMotion_piece]
    apply hRet
    have hPr : (G).prototype = (fun z ↦ z-attenuationUnitCenter (n+1)) '' worldCap := hWorld
    change (fun z ↦ attenuationUnitCenter (n+1)+z) '' (G).piece x [] ⊆ _
    rw [(G).worldRootShift_piece_nil x worldCap hPr]
    by_cases hx : 0 < x.val
    · change (if 0 < x.val then centralAttenuationPlacement x.val '' worldCap else ∅) ⊆ _
      rw [ite_eq_left hx]
      exact (image_mono hCapThin).trans (centralAttenuationPlacement_thinRoot x.property hx hη.le)
    · change (if 0 < x.val then centralAttenuationPlacement x.val '' worldCap else ∅) ⊆ _
      rw [ite_eq_right hx]
      exact empty_subset _
  have hWord (i : (G).ActiveSite x) (z : Ambient (n+1+1)) :
      F.placedWord () hp [i] z = (G).wordMap x [i.val] z := by
    rw [ResetMotion.placedWord,ResetMotion.wordSimilarity_apply,ResetMotion.activeMotion_wordMap]
    rfl
  have hWorldS (i : (G).ActiveSite x) :
      e '' (F.placedWord () hp [i] '' W) = attenuationRootSiteSupport P x.val b i.val := by
    have hu : 0 < (G).siteWidth x [i.val] := by simpa using i.property
    have hI : F.placedWord () hp [i] '' W = (G).wordAperture x W [i.val] := by
      rw [ResetMotion.wordAperture,ite_eq_left hu]
      exact congrArg (fun f : Ambient (n+1+1) → Ambient (n+1+1) ↦ f '' W) (funext (hWord i))
    rw [hI]
    exact centeredAttenuationMotion_worldSupport packing hA minLevel cap hOpen center turn
      hR hB hC hCap hFlatBound hCenterBound hq hSides hLevel x i.val b i.property hCentralSite
  have hAct (i : (G).ActiveSite x) : attenuationRootSiteActive A minLevel x.val i.val :=
    centeredAttenuationMotion_clockActive packing hA minLevel cap hOpen center turn
      hR hB hC hCap hFlatBound hCenterBound hq hSides hLevel x i.val i.property
  have hChildInside (i : (G).ActiveSite x) : F.placedWord () hp [i] '' W ⊆ T := by
    apply hRet
    rw [hWorldS]
    exact attenuationRootSiteSupport_subset_thinRoot P x.property hb hη.le hFit hCentralThin i.val (hAct i)
  refine ⟨hCapInside.trans hTW,fun _ hz ↦ unitResetDoublePyramid_subset_closedThin hη (hCapInside hz.1),
    fun i ↦ (hChildInside i).trans hTW, ?_, ?_,
    fun i ↦ (hChildInside i).trans (unitResetDoublePyramid_subset_closedThin hη)⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro p hpi hpj
    have hne : (⟨i.val,hAct i⟩ :
        {u : AttenuationLabel (n+1) Sites // attenuationRootSiteActive A minLevel x.val u}) ≠
        ⟨j.val,hAct j⟩ := fun he ↦ hij (Subtype.ext (congrArg
          (fun u : {u : AttenuationLabel (n+1) Sites // attenuationRootSiteActive A minLevel x.val u} ↦ u.val) he))
    have hDis := attenuationRootSiteSupport_pairwise_active P (b := b) x.property hA hCentralDis hne
    change Disjoint (attenuationRootSiteSupport P x.val b i.val)
      (attenuationRootSiteSupport P x.val b j.val) at hDis
    rw [← hWorldS i,← hWorldS j] at hDis
    exact Set.disjoint_left.mp hDis (mem_image_of_mem e hpi) (mem_image_of_mem e hpj)
  · intro i u hu
    rw [hWord,ResetMotion.activeMotion_piece]
    exact centeredAttenuationMotion_firstLevel_flat packing hA minLevel cap hOpen center turn hR hB hC
      hCap hFlatBound hCenterBound hq hSides hLevel x i.val b i.property worldCap hWorld
      (hCapThin.trans (by
        intro z hz
        have hc := resetDoublePyramid_subset_resetWallCylinder (frameUnitOpenCube (n+1))
          (IsometryEquiv.refl _) η ⟨z,hz,rfl⟩
        rwa [← attenuationRootCylinder_eq_resetWallCylinder] at hc))
      hCentralSite hCentralFlat u hu



/-- The exact G26 frame and its fixed central prototype give a mounted
varying motion, a uniform thin root and compact lower support, with one
cutoff uniformity constant valid across the closed parameter interval. -/
theorem centeredAttenuationMotion_uniform_geometry
    {b η K M ε : ℝ} (hη : 0 < η) (hηb : 2*η < b) (hFit : b ≤ η*A)
    (hK : 3 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hε : 0 ≤ ε)
    (hεK : ε ≤ 1/(16*K^2))
    (hResetSmall : 2*(4*η*(1+b)/(b-η)) ≤ 1)
    (hsmall : (4*η*(1+b)/(b-η))*(2*M) ≤ ε)
    (hProto : UniformPhaseModel (upperHalfSpace (n+1) ∪ cap) K)
    (worldCap : Set (Ambient (n+1+1)))
    (hWorld : cap = (fun z ↦ z-attenuationUnitCenter (n+1)) '' worldCap)
    (hCapThin : worldCap ⊆ resetDoublePyramid (frameUnitOpenCube (n+1)) η)
    (hCentralSite : ∀ j, (fun z ↦ center j + P.side j • turn j z) ''
      resetDoublePyramid (terminalUnitBase (n+1)) b = P.support j)
    (hCentralThin : ∀ j, P.support j ⊆ resetDoublePyramid (frameUnitOpenCube (n+1)) η)
    (hCentralDis : Pairwise fun i j ↦ Disjoint (P.support i) (P.support j))
    (hCentralFlat : ∀ j u, u ∈ resetDoublePyramid (sweepUnitBase (n+1)) b →
      (center j+P.side j • turn j u ∈ upperHalfSpace (n+1) ∪ worldCap ↔ u ∈ upperHalfSpace (n+1))) :
    (G).Mounted ∧
      (∀ t, (G).fluid t \ upperHalfSpace (n+1) ⊆ closedThinPyramid 0 1 η) ∧
      (∀ t, IsCompact (closure ((G).fluid t \ upperHalfSpace (n+1)))) ∧
      (∀ t, OutwardPhaseModels (n+1) K M ε ((G).fluid t)) ∧
      ∃ U : ℝ, 3 ≤ U ∧ ∀ t, SweepPredecessorGeometry (G) t U η := by
  have hb : 0 < b := by linarith
  have hηb' : η ≤ b := by linarith
  refine (G).centered_attenuation_geometry_of_active_layout (Nat.succ_pos _) rfl rfl
    hη hηb hK hM hε hεK hResetSmall hsmall hProto ?_
  intro x
  exact centeredAttenuationMotion_firstLevel_geometry packing hA minLevel cap hOpen center turn
    hR hB hC hCap hFlatBound hCenterBound hq hSides hLevel x hb hη hηb' hFit worldCap hWorld
    hCapThin hCentralSite hCentralThin hCentralDis hCentralFlat


end Geometry

end

end ABG5
