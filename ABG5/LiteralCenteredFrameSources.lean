module

public import ABG5.LiteralCenteredAttenuation
public import ABG5.FrameFlatResetSources
public import ABG5.AttenuationPrefixPower

@[expose] public section

namespace ABG5

open Harmonic Metric Set
open scoped Pointwise

noncomputable section

variable {d : ℕ}

private theorem frameEnvelope_of_fluid_floor [NeZero d]
    {D : Set (Ambient (d+1))} (hD : IsOpen D) (hUpper : upperHalfSpace d ⊆ D)
    (η : ℝ) (B : Box (Fin d))
    (hFloor : ∀ z ∈ D ∩ frameCylinder B, -(η*pitch B) ≤ planarHeight z) :
    FrameHeightEnvelope D η B := by
  intro z hz
  have hNot := hz.1
  rw [frontier, hD.interior_eq] at hNot
  have hHeight : planarHeight z ≤ 0 := le_of_not_gt fun hh => hNot.2 (hUpper hh)
  rw [abs_of_nonpos hHeight]
  apply neg_le.mp
  by_contra! h
  let V := frameCylinder B ∩ {z : Ambient (d+1) | planarHeight z < -(η*pitch B)}
  have hV : IsOpen V := (isOpen_frameCylinder B).inter
    (isOpen_lt continuous_planarHeight continuous_const)
  obtain ⟨y,hyV,hyD⟩ := mem_closure_iff.mp (frontier_subset_closure hz.1) V hV ⟨hz.2,h⟩
  exact (hFloor y ⟨hyD,hyV.1⟩).not_gt hyV.2

private theorem resetWall_image_horizontal_affine (p : Ambient d) {s : ℝ}
    (hs : 0 < s) (Q : Set (Ambient d)) (z : Ambient (d+1)) :
    resetWall ((fun y : Ambient d => p + s • y) '' Q) (resetFrameBasePoint p + s • z) =
      s * resetWall Q z := by
  let e : Ambient d ≃ Ambient d :=
    (LinearEquiv.smulOfNeZero ℝ (Ambient d) s hs.ne').toEquiv.trans (Equiv.addLeft p)
  have hComp : ((fun y : Ambient d => p + s • y) '' Q)ᶜ =
      (IsometryEquiv.addLeft p) '' (s • Qᶜ) := by
    change (e '' Q)ᶜ = _
    rw [← e.image_compl]
    change (fun y : Ambient d => p + s • y) '' Qᶜ = _
    rw [show (s • Qᶜ) = (fun y : Ambient d => s • y) '' Qᶜ from rfl, image_image]
    rfl
  have hDrop : dropLast (resetFrameBasePoint p + s • z) =
      p + s • dropLast z := by
    apply WithLp.ofLp_injective 2
    funext j
    simp [dropLast, resetFrameBasePoint, PiLp.add_apply, PiLp.smul_apply]
  unfold resetWall
  rw [hComp,hDrop]
  change infDist (IsometryEquiv.addLeft p (s • dropLast z))
    ((IsometryEquiv.addLeft p) '' (s • Qᶜ)) = _
  rw [Metric.infDist_image (IsometryEquiv.addLeft p).isometry, infDist_smul₀,
    Real.norm_of_nonneg hs.le]

private theorem planarHeight_horizontal_affine (p : Ambient d) (s : ℝ) (z : Ambient (d+1)) :
    planarHeight (resetFrameBasePoint p + s • z) = s * planarHeight z := by
  simp [planarHeight, resetFrameBasePoint, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

section Literal

local notation "Amplitude" => Icc (0 : ℝ) 1

variable {n : ℕ} {Sites Edges Faces : Type*} {A L : ℝ}
  {P : FixedTerminalPrototype (n+1) Sites Edges L}
variable [Fintype Faces] (packing : FixedTerminalFacePacking P Faces)
  (hA : 0 < A) (minLevel : ℕ)
  (cap : Set (Ambient ((n+1)+1))) (hOpen : IsOpen cap)
  (center : Sites → Ambient ((n+1)+1))
  (turn : Sites → Ambient ((n+1)+1) ≃ₗᵢ[ℝ] Ambient ((n+1)+1))
  {R D C q : ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D) (hC : 0 ≤ C)
  (hCap : ∀ z ∈ cap, ‖z‖ ≤ R)
  (hFlatBound : ∀ x : ℝ, ∀ i : AttenuationFlatSite (n+1), ‖attenuationFrameCenteredOffset x i‖ ≤ D)
  (hCenterBound : ∀ i, ‖center i - attenuationUnitCenter (n+1)‖ ≤ C)
  (hq : q < 1) (hSides : ∀ i, P.side i ∈ Icc (0 : ℝ) q)
  (hLevel : resetOctadicSide minLevel ≤ q)

local notation "G" => centeredAttenuationMotion packing hA minLevel cap hOpen center turn
  hR hD hC hCap hFlatBound hCenterBound hq hSides hLevel
local notation "Q" => sweepUnitBase (n+1)
local notation "T" => horizontalTranslate (centeredAttenuationMidpoint (n+1))
local notation "Label" => AttenuationLabel (n+1) Sites

/-- The frozen physical phase, including the genuinely empty inserted
cap at zero amplitude. -/
def attenuationWorldFrozen (x : ℝ) (worldCap : Set (Ambient (d+1))) : Set (Ambient (d+1)) :=
  upperHalfSpace d ∪ (if 0 < x then centralAttenuationPlacement x '' worldCap else ∅)

private theorem literal_worldFrozen_eq (x : Amplitude)
    (worldCap : Set (Ambient ((n+1)+1)))
    (hWorld : cap = (fun z => z - attenuationUnitCenter (n+1)) '' worldCap) :
    T '' ((G).base ∪ (G).piece x []) = attenuationWorldFrozen x.val worldCap :=
  centeredAttenuationMotion_worldFrozen_eq packing hA minLevel cap hOpen center turn
    hR hD hC hCap hFlatBound hCenterBound hq hSides hLevel x worldCap hWorld

private theorem literal_world_diff_frozen_subset (x : Amplitude) {b η : ℝ}
    (hLayout : (G).CenteredFirstGeneration x b η)
    (worldCap : Set (Ambient ((n+1)+1)))
    (hWorld : cap = (fun z => z - attenuationUnitCenter (n+1)) '' worldCap) :
    (G).centeredWorldDomain x \ attenuationWorldFrozen x.val worldCap ⊆
      ⋃ i, (G).centeredWorldAperture x b [i] := by
  rintro z ⟨⟨y,hy,rfl⟩,hn⟩
  have hNot : y ∉ (G).base ∪ (G).piece x [] := fun h => hn
    (literal_worldFrozen_eq packing hA minLevel cap hOpen center turn
      hR hD hC hCap hFlatBound hCenterBound hq hSides hLevel x worldCap hWorld ▸ mem_image_of_mem T h)
  obtain ⟨i,hi⟩ := mem_iUnion.mp ((G).fluid_diff_frozen_subset_first_apertures x _
    (hLayout.cap_subset (G)) (hLayout.wordMap_subset (G)) ⟨hy,hNot⟩)
  exact mem_iUnion.mpr ⟨i,mem_image_of_mem T hi⟩

private theorem literal_worldFlat_affine (x : Amplitude) (i : AttenuationFlatSite (n+1))
    (y : Ambient ((n+1)+1)) :
    T ((G).wordMap x [Sum.inl i] y) =
      resetFrameBasePoint (attenuationClampToUnit (attenuationFrameRelativeCenter x.val i)) +
        (G).ratio x (Sum.inl i) • y := by
  rw [horizontalTranslate_centeredAttenuation_apply]
  change attenuationUnitCenter (n+1) +
    (attenuationFrameCenteredOffset x.val i + (G).ratio x (Sum.inl i) • y) = _
  rw [attenuationFrameCenteredOffset]
  abel

private theorem literal_worldFlat_localChart (x : Amplitude) {b η : ℝ} (hη : 0 ≤ η)
    (i : AttenuationFlatSite (n+1)) (hi : 0 < (G).ratio x (Sum.inl i))
    (hLayout : (G).CenteredFirstGeneration x b η)
    (hThin : (G).fluid x \ upperHalfSpace (n+1) ⊆ closedThinPyramid 0 1 η)
    (worldCap : Set (Ambient ((n+1)+1)))
    (hWorld : cap = (fun z => z - attenuationUnitCenter (n+1)) '' worldCap) :
    let p := attenuationClampToUnit (attenuationFrameRelativeCenter x.val i)
    let s := (G).ratio x (Sum.inl i)
    let J := (fun v : Ambient (n+1) => p+s • v) '' Q
    let W := (G).centeredWorldAperture x b [Sum.inl i]
    ∃ chart : ThinOutwardResetChart (attenuationWorldFrozen x.val worldCap) ((G).centeredWorldDomain x) W b η,
      chart.base = J ∧ chart.pose = IsometryEquiv.refl _ := by
  intro p s J W
  let e := fun y : Ambient ((n+1)+1) => resetFrameBasePoint p+s • y
  have hs : 0 < s := hi
  have he (y : Ambient ((n+1)+1)) : e y = T ((G).wordMap x [Sum.inl i] y) :=
    (literal_worldFlat_affine packing hA minLevel cap hOpen center turn
      hR hD hC hCap hFlatBound hCenterBound hq hSides hLevel x i y).symm
  have hw : 0 < (G).siteWidth x [Sum.inl i] := by simpa using hi
  have hW : W = e '' resetDoublePyramid Q b := by
    change T '' (G).wordAperture x _ _ = _
    rw [ResetMotion.wordAperture, ite_eq_left hw, image_image]
    exact congrArg (fun f : Ambient ((n+1)+1) → Ambient ((n+1)+1) =>
      f '' resetDoublePyramid Q b) (funext (fun y => (he y).symm))
  have hSupport : W = resetDoublePyramid J b := hW.trans (image_resetDoublePyramid_affineScale p hs Q b)
  have hf (y : Ambient ((n+1)+1)) (hy : y ∈ resetDoublePyramid Q b) :
      e y ∈ attenuationWorldFrozen x.val worldCap ↔ y ∈ upperHalfSpace (n+1) := by
    rw [he, ← literal_worldFrozen_eq packing hA minLevel cap hOpen center turn
      hR hD hC hCap hFlatBound hCenterBound hq hSides hLevel x worldCap hWorld, (T).injective.mem_set_image]
    exact hLayout.wordMap_flat (G) (Sum.inl i) hi y hy
  have hAgree := (G).fluid_word_agrees_of_first_generation x _ (hLayout.cap_subset (G))
    (hLayout.wordMap_subset (G)) (hLayout.wordMap_disjoint (G)) (hLayout.wordMap_flat (G)) [Sum.inl i] hw
  let chart : ThinOutwardResetChart (attenuationWorldFrozen x.val worldCap) ((G).centeredWorldDomain x) W b η :=
    { base := J
      pose := IsometryEquiv.refl _
      support_eq := by change W = id '' _; rw [image_id,hSupport]
      flat := by
        intro z hz
        obtain ⟨y,hy,rfl⟩ : z ∈ e '' resetDoublePyramid Q b := hW ▸ (hSupport.symm ▸ hz)
        change e y ∈ attenuationWorldFrozen x.val worldCap ↔ 0 < planarHeight (e y)
        rw [hf y hy, show planarHeight (e y) = s*planarHeight y from planarHeight_horizontal_affine p s y,
          mul_pos_iff_of_pos_left hs]
        rfl
      thin := by
        intro z hz hzD hzF
        obtain ⟨y,hy,rfl⟩ : z ∈ e '' resetDoublePyramid Q b := hW ▸ (hSupport.symm ▸ hz)
        change e y ∈ (G).centeredWorldDomain x at hzD
        change e y ∉ attenuationWorldFrozen x.val worldCap at hzF
        rw [he, ResetMotion.centeredWorldDomain, (T).injective.mem_set_image] at hzD
        have hMem : y ∈ ((G).wordSimilarity x [Sum.inl i] hw) ⁻¹' (G).fluid x ∩ resetDoublePyramid Q b :=
          ⟨by simpa only [mem_preimage, (G).wordSimilarity_apply] using hzD,hy⟩
        rw [hAgree] at hMem
        have hY := centered_closedThinPyramid_height_le_resetWall hη
          (hThin ⟨hMem.1,fun h => hzF ((hf y hy).2 h)⟩)
        have hLo : -(η * resetWall Q y) ≤ planarHeight y := by
          change |planarHeight y| ≤ _ at hY
          exact (abs_le.mp hY).1
        change -(η * resetWall J (e y)) ≤ planarHeight (e y)
        rw [show resetWall J (e y) = s*resetWall Q y from resetWall_image_horizontal_affine p hs Q y,
          show planarHeight (e y) = s*planarHeight y from planarHeight_horizontal_affine p s y]
        convert mul_le_mul_of_nonneg_left hLo hs.le using 1
        ring }
  exact ⟨chart,rfl,rfl⟩


private theorem literal_worldAperture_ratio_pos (x : Amplitude) {b : ℝ} {i : Label}
    {z : Ambient ((n+1)+1)} (hz : z ∈ (G).centeredWorldAperture x b [i]) :
    0 < (G).ratio x i := by
  by_contra hn
  have hw : ¬ 0 < (G).siteWidth x [i] := by simpa using hn
  simp only [ResetMotion.centeredWorldAperture, ResetMotion.wordAperture, ite_eq_right hw,
    image_empty, notMem_empty] at hz

private theorem literal_worldFlat_support_raw (x : Amplitude) {b : ℝ} (i : AttenuationFlatSite (n+1))
    (hi : 0 < (G).ratio x (Sum.inl i))
    (hCentralSite : ∀ j, (fun z => center j + P.side j • turn j z) ''
      resetDoublePyramid (terminalUnitBase (n+1)) b = P.support j) :
    (G).centeredWorldAperture x b [Sum.inl i] ⊆
      frameCylinder (frameCubeAt (initialFrameBox x.val i.1.val) i.2.1) := by
  have hActive := centeredAttenuationMotion_clockActive packing hA minLevel cap hOpen
    center turn hR hD hC hCap hFlatBound hCenterBound hq hSides hLevel x (Sum.inl i) hi
  have hS := centeredAttenuationMotion_worldAperture_eq packing hA minLevel cap hOpen
    center turn hR hD hC hCap hFlatBound hCenterBound hq hSides hLevel x b (Sum.inl i) hCentralSite
  rw [ite_eq_left (show 0 < attenuationClockSide P A minLevel x.val (Sum.inl i) from hi)] at hS
  rw [hS]
  exact hActive.1.support_subset_raw_cube hA hActive.2 _ (fun _ => rfl)

private theorem literal_worldCentral_support_slot (x : Amplitude) {b : ℝ} (i : Sites)
    (hi : 0 < (G).ratio x (Sum.inr i))
    (hCentralSite : ∀ j, (fun z => center j + P.side j • turn j z) ''
      resetDoublePyramid (terminalUnitBase (n+1)) b = P.support j) :
    (G).centeredWorldAperture x b [Sum.inr i] ⊆ frameCylinder (initialCenterBox x.val (n+1)) := by
  have hx := centeredAttenuationMotion_clockActive packing hA minLevel cap hOpen
    center turn hR hD hC hCap hFlatBound hCenterBound hq hSides hLevel x (Sum.inr i) hi
  have hS := centeredAttenuationMotion_worldAperture_eq packing hA minLevel cap hOpen
    center turn hR hD hC hCap hFlatBound hCenterBound hq hSides hLevel x b (Sum.inr i) hCentralSite
  rw [ite_eq_left (show 0 < attenuationClockSide P A minLevel x.val (Sum.inr i) from hi)] at hS
  rw [hS]
  exact centralAttenuationPlacement_subset_centerCylinder hx (P.inside i)

private theorem outerFrame_disjoint_center (x : Amplitude) (m : InitialFrameLabel d) :
    Disjoint (frameCylinder (initialFrameBox x.val m.val)) (frameCylinder (initialCenterBox x.val d)) := by
  rw [← initialFrameBox_center]
  exact Set.disjoint_left.mpr (fun _ h₁ h₂ =>
    (Set.disjoint_left.mp (initialFrameBox_pairwise_disjoint x.property m.property)) h₁ h₂)

private theorem attenuationWorldFrozen_flat_on_outer [NeZero d] (x : Amplitude) (m : InitialFrameLabel d)
    (worldCap : Set (Ambient (d+1))) (hCap : worldCap ⊆ frameCylinder (initialRootBox d))
    {z : Ambient (d+1)} (hz : z ∈ frameCylinder (initialFrameBox x.val m.val)) :
    z ∈ attenuationWorldFrozen x.val worldCap ↔ z ∈ upperHalfSpace d := by
  unfold attenuationWorldFrozen
  by_cases hp : 0 < x.val
  · rw [ite_eq_left hp]
    constructor
    · rintro (hu | hc)
      · exact hu
      · exact (Set.disjoint_left.mp (outerFrame_disjoint_center x m) hz
          (centralAttenuationPlacement_subset_centerCylinder hp hCap hc)).elim
    · exact Or.inl
  · rw [ite_eq_right hp,union_empty]

/-- At any subzero fluid point of an outer recursive call, the true
replacement lies in a flat positive-clock chart whose base belongs to
one of that call's descendant raw cubes. -/
theorem centeredAttenuationMotion_worldFrameThinResetSources
    (x : Amplitude) (m : InitialFrameLabel (n+1)) (w : FrameWord (Fin (n+1)))
    {b η : ℝ} (hb : 0 < b) (hη : 0 ≤ η)
    (hLayout : (G).CenteredFirstGeneration x b η)
    (hThin : (G).fluid x \ upperHalfSpace (n+1) ⊆ closedThinPyramid 0 1 η)
    (worldCap : Set (Ambient ((n+1)+1)))
    (hWorld : cap = (fun z => z - attenuationUnitCenter (n+1)) '' worldCap)
    (hCapWorld : worldCap ⊆ frameCylinder (initialRootBox (n+1)))
    (hCentralSite : ∀ j, (fun z => center j + P.side j • turn j z) ''
      resetDoublePyramid (terminalUnitBase (n+1)) b = P.support j) :
    FrameThinResetSources (attenuationWorldFrozen x.val worldCap) ((G).centeredWorldDomain x)
      η (frameBoxAt (initialFrameBox x.val m.val) w) := by
  intro z hz hNeg
  let B := initialFrameBox x.val m.val
  have hB := initialFrameBox_width_nonneg x.property m.val
  have hzFrame : z ∈ frameCylinder B := frameInterior_boxAt_subset hB w hz.2
  have hzF : z ∉ attenuationWorldFrozen x.val worldCap := fun hf =>
    hNeg.not_gt ((attenuationWorldFrozen_flat_on_outer x m worldCap hCapWorld hzFrame).mp hf)
  have hApertures := literal_world_diff_frozen_subset packing hA minLevel cap hOpen center turn
    hR hD hC hCap hFlatBound hCenterBound hq hSides hLevel x hLayout worldCap hWorld ⟨hz.1,hzF⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hApertures
  have hPos := literal_worldAperture_ratio_pos packing hA minLevel cap hOpen center turn
    hR hD hC hCap hFlatBound hCenterBound hq hSides hLevel x hi
  cases i with
  | inr i =>
      have hzCenter := literal_worldCentral_support_slot packing hA minLevel cap hOpen center turn
        hR hD hC hCap hFlatBound hCenterBound hq hSides hLevel x i hPos hCentralSite hi
      exact (Set.disjoint_left.mp (outerFrame_disjoint_center x m) hzFrame hzCenter).elim
  | inl i =>
      have hRaw := literal_worldFlat_support_raw packing hA minLevel cap hOpen center turn
        hR hD hC hCap hFlatBound hCenterBound hq hSides hLevel x i hPos hCentralSite
      have hzRaw := hRaw hi
      have hzOuter : z ∈ frameCylinder (initialFrameBox x.val i.1.val) :=
        frameInterior_cube_subset (initialFrameBox_width_nonneg x.property i.1.val) i.2.1 hzRaw
      have hLabel : i.1.val = m.val := by
        by_contra hn
        exact Set.disjoint_left.mp (initialFrameBox_pairwise_disjoint x.property hn) hzOuter hzFrame
      have hzRaw' : z ∈ frameCylinder (frameCubeAt B i.2.1) := by
        simpa only [hLabel,B] using hzRaw
      obtain ⟨v,hv⟩ := frameCubeAt_eq_descendant_of_mem hB i.2.1 w hzRaw' hz.2
      obtain ⟨chart,hBase,hPose⟩ := literal_worldFlat_localChart packing hA minLevel cap hOpen center turn
        hR hD hC hCap hFlatBound hCenterBound hq hSides hLevel x hη i hPos hLayout hThin worldCap hWorld
      have hOpenBase : IsOpen chart.base := by
        rw [hBase]
        let p := attenuationClampToUnit (attenuationFrameRelativeCenter x.val i)
        let s := (G).ratio x (Sum.inl i)
        exact ((Homeomorph.addLeft p).isOpenMap.comp (isOpenMap_smul₀ (show s ≠ 0 from hPos.ne')))
          Q (isOpen_centered_unit_base (n+1))
      refine ⟨hzF,v,(G).centeredWorldAperture x b [Sum.inl i],b,chart,hi,?_ ,?_⟩
      · intro u
        rw [hPose]
        rfl
      · rintro p ⟨a,ha,rfl⟩
        rw [hPose]
        change (dropLast (horizontalLayer 0 a)).ofLp ∈ frameInterior (frameCubeAt (frameBoxAt B w) v)
        have hd : dropLast (horizontalLayer 0 a) = a := by
          change Harmonic.dropLast (horizontalLayer 0 a) = a
          exact dropLast_horizontalLayer 0 a
        have hPosWall : 0 < resetWall chart.base (horizontalLayer 0 a) := by
          change 0 < infDist (dropLast (horizontalLayer 0 a)) chart.baseᶜ
          rw [hd]
          have hNe : chart.baseᶜ.Nonempty := by
            rw [hBase]
            let p := attenuationClampToUnit (attenuationFrameRelativeCenter x.val i)
            let s := (G).ratio x (Sum.inl i)
            let e : Ambient (n+1) ≃ Ambient (n+1) :=
              (LinearEquiv.smulOfNeZero ℝ (Ambient (n+1)) s hPos.ne').toEquiv.trans (Equiv.addLeft p)
            change (e '' Q)ᶜ.Nonempty
            rw [← e.image_compl]
            exact sweepUnitBase_compl_nonempty.image e
          exact (hOpenBase.isClosed_compl.notMem_iff_infDist_pos hNe).mp (by simpa using ha)
        have hzPyr : horizontalLayer 0 a ∈ resetDoublePyramid chart.base b := by
          change |planarHeight (horizontalLayer 0 a)| < _
          rw [show planarHeight (horizontalLayer 0 a) = 0 from horizontalLayer_height _ _,abs_zero]
          exact mul_pos hb hPosWall
        have hPhysical : horizontalLayer 0 a ∈ (G).centeredWorldAperture x b [Sum.inl i] := by
          rw [chart.support_eq,hPose]
          exact mem_image_of_mem (IsometryEquiv.refl _) hzPyr
        rw [← hv, ← hLabel]
        exact hRaw hPhysical


private theorem literal_world_upper (x : Amplitude) :
    upperHalfSpace (n+1) ⊆ (G).centeredWorldDomain x := by
  rw [← horizontalTranslate_image_upperHalfSpace (centeredAttenuationMidpoint (n+1))]
  exact image_mono ((G).base_subset_fluid x)

private theorem centralPlacement_height_le {x η : ℝ} (hx : 0 < x) (hη : 0 ≤ η)
    {z : Ambient ((n+1)+1)}
    (hz : z ∈ centralAttenuationPlacement x '' resetDoublePyramid (frameUnitOpenCube (n+1)) η) :
    -(η*x) ≤ planarHeight z := by
  obtain ⟨y,hy,rfl⟩ := hz
  have hGap := resetWall_initialRoot_le_facetGap y (dropLast_mem_of_frameResetPyramid hy) (0 : Fin (n+1))
  have hGap' : pyramidWallGap (attenuationUnitCenter (n+1)) 1 0 y ≤ 1 :=
    (sub_le_self _ (abs_nonneg _)).trans (by norm_num)
  have hY : |planarHeight y| ≤ η := hy.le.trans (mul_le_of_le_one_right hη (hGap.trans hGap'))
  have hHeight : planarHeight (centralAttenuationPlacement x y) = x*planarHeight y := by
    simp [planarHeight, centralAttenuationPlacement, horizontalLayer, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hHeight, mul_comm η x, ← mul_neg]
  exact mul_le_mul_of_nonneg_left (abs_le.mp hY).1 hx.le

/-- The lower thin pyramid gives the literal unit observation height
bound, with the same aperture constant under the midpoint shift. -/
theorem centeredAttenuationMotion_worldRootHeightEnvelope (x : Amplitude) {η : ℝ} (hη : 0 ≤ η)
    (hThin : (G).fluid x \ upperHalfSpace (n+1) ⊆ closedThinPyramid 0 1 η) :
    FrameHeightEnvelope ((G).centeredWorldDomain x) η (initialRootBox (n+1)) := by
  apply frameEnvelope_of_fluid_floor ((G).isOpen_centeredWorldDomain x)
    (literal_world_upper packing hA minLevel cap hOpen center turn
      hR hD hC hCap hFlatBound hCenterBound hq hSides hLevel x)
  rintro _ ⟨⟨z,hz,rfl⟩,-⟩
  rw [initialRootBox_pitch, mul_one, show planarHeight (T z) = planarHeight z from horizontalTranslate_height _ _]
  by_cases hUp : z ∈ upperHalfSpace (n+1)
  · exact (neg_nonpos.mpr hη).trans (show 0 ≤ planarHeight z from hUp.le)
  · have h := (hThin ⟨hz,hUp⟩ (0 : Fin (n+1))).2
    rw [show pyramidHeight 0 z = |planarHeight z| by simp [pyramidHeight,planarHeight]] at h
    have hGap : pyramidWallGap 0 1 (0 : Fin (n+1)) z ≤ 1 :=
      (sub_le_self _ (abs_nonneg _)).trans (by norm_num)
    exact (abs_le.mp (h.trans (mul_le_of_le_one_right hη hGap))).1

/-- All subzero fluid in the center box comes from the scaled cap or
from a positive-clock central word. Their heights scale by the actual
attenuation amplitude, including when the center box degenerates. -/
theorem centeredAttenuationMotion_worldCenterHeightEnvelope
    (x : Amplitude) {b η : ℝ} (hη : 0 ≤ η)
    (hLayout : (G).CenteredFirstGeneration x b η)
    (worldCap : Set (Ambient ((n+1)+1)))
    (hWorld : cap = (fun z => z - attenuationUnitCenter (n+1)) '' worldCap)
    (hCapThin : worldCap ⊆ resetDoublePyramid (frameUnitOpenCube (n+1)) η)
    (hCentralSite : ∀ j, (fun z => center j + P.side j • turn j z) ''
      resetDoublePyramid (terminalUnitBase (n+1)) b = P.support j)
    (hCentralThin : ∀ j, P.support j ⊆ resetDoublePyramid (frameUnitOpenCube (n+1)) η) :
    FrameHeightEnvelope ((G).centeredWorldDomain x) η (initialCenterBox x.val (n+1)) := by
  apply frameEnvelope_of_fluid_floor ((G).isOpen_centeredWorldDomain x)
    (literal_world_upper packing hA minLevel cap hOpen center turn
      hR hD hC hCap hFlatBound hCenterBound hq hSides hLevel x)
  intro z hz
  rw [initialCenterBox_pitch]
  by_cases hHeight : 0 ≤ planarHeight z
  · exact (neg_nonpos.mpr (mul_nonneg hη x.property.1)).trans hHeight
  by_cases hFrozen : z ∈ attenuationWorldFrozen x.val worldCap
  · have hNot : z ∉ upperHalfSpace (n+1) := fun hh => hHeight hh.le
    have hCap := hFrozen.resolve_left hNot
    by_cases hx : 0 < x.val
    · rw [ite_eq_left hx] at hCap
      exact centralPlacement_height_le hx hη (image_mono hCapThin hCap)
    · rw [ite_eq_right hx] at hCap
      exact hCap.elim
  · have hApertures := literal_world_diff_frozen_subset packing hA minLevel cap hOpen center turn
      hR hD hC hCap hFlatBound hCenterBound hq hSides hLevel x hLayout worldCap hWorld ⟨hz.1,hFrozen⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hApertures
    have hPos := literal_worldAperture_ratio_pos packing hA minLevel cap hOpen center turn
      hR hD hC hCap hFlatBound hCenterBound hq hSides hLevel x hi
    cases i with
    | inl i =>
        have hRaw := literal_worldFlat_support_raw packing hA minLevel cap hOpen center turn
          hR hD hC hCap hFlatBound hCenterBound hq hSides hLevel x i hPos hCentralSite hi
        have hzOuter : z ∈ frameCylinder (initialFrameBox x.val i.1.val) :=
          frameInterior_cube_subset (initialFrameBox_width_nonneg x.property i.1.val) i.2.1 hRaw
        exact (Set.disjoint_left.mp (outerFrame_disjoint_center x i.1) hzOuter hz.2).elim
    | inr i =>
        have hx := centeredAttenuationMotion_clockActive packing hA minLevel cap hOpen
          center turn hR hD hC hCap hFlatBound hCenterBound hq hSides hLevel x (Sum.inr i) hPos
        rw [centeredAttenuationMotion_worldAperture_eq packing hA minLevel cap hOpen
          center turn hR hD hC hCap hFlatBound hCenterBound hq hSides hLevel x b (Sum.inr i) hCentralSite,
          ite_eq_left (show 0 < attenuationClockSide P A minLevel x.val (Sum.inr i) from hPos)] at hi
        exact centralPlacement_height_le hx hη (image_mono (hCentralThin i) hi)

/-- The three geometric data required for the physical attenuation score
follow from the same literal first-generation layout and thin prototype
used to construct the rooted world experiment. -/
theorem centeredAttenuationMotion_worldScoreGeometry {b η : ℝ} (hb : 0 < b) (hη : 0 ≤ η)
    (hLayout : ∀ x, (G).CenteredFirstGeneration x b η)
    (hThin : ∀ x, (G).fluid x \ upperHalfSpace (n+1) ⊆ closedThinPyramid 0 1 η)
    (worldCap : Set (Ambient ((n+1)+1)))
    (hWorld : cap = (fun z => z - attenuationUnitCenter (n+1)) '' worldCap)
    (hCapThin : worldCap ⊆ resetDoublePyramid (frameUnitOpenCube (n+1)) η)
    (hCentralSite : ∀ j, (fun z => center j + P.side j • turn j z) ''
      resetDoublePyramid (terminalUnitBase (n+1)) b = P.support j)
    (hCentralThin : ∀ j, P.support j ⊆ resetDoublePyramid (frameUnitOpenCube (n+1)) η) :
    (∀ x, FrameHeightEnvelope ((G).centeredWorldDomain x) η (initialRootBox (n+1))) ∧
    (∀ x, FrameHeightEnvelope ((G).centeredWorldDomain x) η (initialCenterBox x.val (n+1))) ∧
    (∀ x (m : InitialFrameLabel (n+1)) w,
      FrameThinResetSources (attenuationWorldFrozen x.val worldCap) ((G).centeredWorldDomain x) η
        (frameBoxAt (initialFrameBox x.val m.val) w)) := by
  have hCapWorld : worldCap ⊆ frameCylinder (initialRootBox (n+1)) := by
    intro z hz
    rw [attenuationRootCylinder_eq_resetWallCylinder]
    exact resetDoublePyramid_subset_resetWallCylinder _ (IsometryEquiv.refl _) η ⟨z,hCapThin hz,rfl⟩
  exact ⟨fun x => centeredAttenuationMotion_worldRootHeightEnvelope packing hA minLevel cap hOpen
    center turn hR hD hC hCap hFlatBound hCenterBound hq hSides hLevel x hη (hThin x),
    fun x => centeredAttenuationMotion_worldCenterHeightEnvelope packing hA minLevel cap hOpen
      center turn hR hD hC hCap hFlatBound hCenterBound hq hSides hLevel x hη (hLayout x)
      worldCap hWorld hCapThin hCentralSite hCentralThin,
    fun x m w => centeredAttenuationMotion_worldFrameThinResetSources packing hA minLevel cap hOpen
      center turn hR hD hC hCap hFlatBound hCenterBound hq hSides hLevel x m w hb hη (hLayout x) (hThin x)
      worldCap hWorld hCapWorld hCentralSite⟩

end Literal

end

end ABG5
