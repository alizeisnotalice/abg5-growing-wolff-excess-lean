module

public import ABG5.FrameWhitneyPlanarFlux

@[expose] public section

namespace ABG5

open Harmonic MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {n : ℕ}

def frameWhitneySmallSupports (b : Box (Fin (n+1))) (A a : ℝ) (minLevel : ℕ) (u : ℝ) :
    Set (Ambient ((n+1)+1)) :=
  ⋃ w : {w : FrameWord (Fin (n+1)) // 0 < frameCubeSide b w},
    ⋃ ki : {ki : ℕ × Grid (n+1) //
        FrameWhitneyMaximal minLevel ki.1 ki.2 A ∧ frameCubeSide b w.val*resetOctadicSide ki.1 ≤ u},
      resetDoublePyramid
        (frameWhitneyBase (frameCubeAt b w.val).corner (frameCubeSide b w.val) ki.val.1 ki.val.2) a

theorem frameWhitneySmallSupports_subset_frameCylinder {b : Box (Fin (n+1))}
    (hb : ∀ i, 0 ≤ b.width i) {A a u : ℝ} (hA : 0 < A) (minLevel : ℕ) :
    frameWhitneySmallSupports b A a minLevel u ⊆ frameCylinder b := by
  intro x hx
  obtain ⟨w, hw⟩ := mem_iUnion.mp hx
  obtain ⟨ki, hki⟩ := mem_iUnion.mp hw
  exact frameInterior_cube_subset hb w.val
    (ki.property.1.support_subset_raw_cube hA w.property _ (fun _ => rfl) hki)

/-- The actual planar entrance measure has a power bound for the physical
Whitney sites of the recursively subdivided frame. The bound treats all
cutoffs below a fixed relative threshold. -/
theorem uniform_actual_frame_whitney_tail {K M τ η A a : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hη : 0 ≤ η) (hA : 0 < A) (ha : 0 < a) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ {D : Set (Ambient ((n+1)+1))} (hD : IsOpen D)
        (_shape : OutwardPhaseModels (n+1) K M τ D)
        (b : Box (Fin (n+1))) (_hs : 0 < pitch b)
        (_hTwo : ∃ a, ∀ i, b.width i = pitch b ∨ b.width i = a)
        (_hHeight : ∀ w : FrameWord (Fin (n+1)), 0 < pitch (frameBoxAt b w) →
          FrameHeightEnvelope D η (frameBoxAt b w))
        (minLevel : ℕ) {u : ℝ} (_hu : 0 < u)
        (_hCut : u/pitch b < (resetOctadicSide minLevel)^2),
        planarEntranceMeasure hD (frameWhitneySmallSupports b A a minLevel u) ≤
          ENNReal.ofReal (C*(u/pitch b)^δ)*planarEntranceMeasure hD (frameCylinder b) := by
  obtain ⟨C₀, γ, hC₀, hγ, hLocal⟩ :=
    uniform_frameWhitney_support_flux (n := n) hK hM hτ hτK hη hA ha
  obtain ⟨β, hβ, hRaw⟩ := uniform_actual_frame_tail (n := n) hK hM hτ hτK hη
  let δ := min (β/2) (γ/2)
  have hδ : 0 < δ := lt_min (half_pos hβ) (half_pos hγ)
  refine ⟨1+C₀, δ, by positivity, hδ, ?_⟩
  intro D hD shape b hs hTwo hHeight minLevel u hu hCut
  let μ := planarEntranceMeasure hD
  let J := {w : FrameWord (Fin (n+1)) // 0 < frameCubeSide b w}
  let cube (w : J) := frameCylinder (frameCubeAt b w.val)
  let tail (w : J) := ⋃ ki : {ki : ℕ × Grid (n+1) //
      FrameWhitneyMaximal minLevel ki.1 ki.2 A ∧ frameCubeSide b w.val*resetOctadicSide ki.1 ≤ u},
    resetDoublePyramid
      (frameWhitneyBase (frameCubeAt b w.val).corner (frameCubeSide b w.val) ki.val.1 ki.val.2) a
  let v := u/pitch b
  let t := pitch b*Real.sqrt v
  have hv : 0 < v := div_pos hu hs
  have hSqrt : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have ht : 0 < t := mul_pos hs hSqrt
  have hTv : t/pitch b = Real.sqrt v := mul_div_cancel_left₀ _ hs.ne'
  have huv : u/t = Real.sqrt v := by
    apply (div_eq_iff ht.ne').mpr
    calc
      _ = pitch b*v := by dsimp [v]; field_simp
      _ = _ := by dsimp [t]; nlinarith only [congrArg (fun x : ℝ => pitch b*x) (Real.sq_sqrt hv.le)]
  have hSide : 0 < resetOctadicSide minLevel := resetOctadicSide_pos _
  have hSqrtCut : Real.sqrt v < resetOctadicSide minLevel := by
    rw [← Real.sqrt_sq hSide.le]
    exact Real.sqrt_lt_sqrt hv.le hCut
  have hv₁ : v ≤ 1 := hCut.le.trans (pow_le_one₀ hSide.le
    (pow_le_one₀ (by norm_num : 0 ≤ (8:ℝ)⁻¹) (by norm_num : (8:ℝ)⁻¹ ≤ 1)))
  have hb (i : Fin (n+1)) : 0 ≤ b.width i := hs.le.trans (Finset.inf'_le _ (Finset.mem_univ i))
  have hCube (w : J) : cube w ⊆ frameCylinder b :=
    fun _ h => frameInterior_cube_subset hb w.val h
  have hMeas (w : J) : MeasurableSet (cube w) := (isOpen_frameCylinder _).measurableSet
  have hDis : Pairwise (fun w w' : J => Disjoint (cube w) (cube w')) := by
    intro w w' hne
    exact Set.disjoint_left.mpr fun x hx hx' =>
      Set.disjoint_left.mp (frameInterior_pairwise hb (fun h => hne (Subtype.ext h))) hx hx'
  have hSubset (w : J) : tail w ⊆ cube w := by
    intro x hx
    obtain ⟨ki, hki⟩ := mem_iUnion.mp hx
    exact ki.property.1.support_subset_raw_cube hA w.property _ (fun _ => rfl) hki
  have hLarge (w : J) (hw : t < frameCubeSide b w.val) :
      μ (tail w) ≤ ENNReal.ofReal (C₀*(u/frameCubeSide b w.val)^γ)*μ (cube w) := by
    let s := frameCubeSide b w.val
    have hCut' : u < s * resetOctadicSide minLevel := by
      have hCut'' : u/t < resetOctadicSide minLevel := huv.symm ▸ hSqrtCut
      exact ((div_lt_iff₀ ht).mp hCut'').trans
        (by nlinarith [mul_lt_mul_of_pos_left hw hSide])
    have hRawHeight : FrameHeightEnvelope D η (frameCubeAt b w.val) := by
      have hWidth (i : Fin (n+1)) : (frameCubeAt b w.val).width i = s := rfl
      have hPitch : pitch (frameCubeAt b w.val) = s :=
        Finset.inf'_eq_of_forall _ _ (fun i _ => hWidth i)
      intro x hx
      have hx' : x ∈ frameCylinder (frameBoxAt b w.val) := by
        intro i
        have hUpper := (hx.2 i).2
        change x i.castSucc < (frameBoxAt b w.val).corner i + pitch (frameBoxAt b w.val) at hUpper
        have hle : pitch (frameBoxAt b w.val) ≤ (frameBoxAt b w.val).width i :=
          Finset.inf'_le _ (Finset.mem_univ i)
        exact ⟨(hx.2 i).1, hUpper.trans_le (by linarith)⟩
      rw [hPitch]
      exact hHeight w.val w.property x ⟨hx.1, hx'⟩
    exact hLocal hD shape _ w.property (fun _ => rfl) hRawHeight minLevel hu hCut'
  have hSplit := frameWhitney_union_mass_le μ (frameCylinder b) cube tail
    (fun w => frameCubeSide b w.val) hCube hMeas hDis hSubset hu ht hγ.le hC₀.le hLarge
  let small := ⋃ w : {w : FrameWord (Fin (n+1)) // frameCubeSide b w ≤ t},
    frameInterior (frameCubeAt b w.val)
  have hSmallMeas : MeasurableSet small := MeasurableSet.iUnion fun w =>
    (isOpen_frameInterior (frameCubeAt b w.val)).measurableSet
  have hSmallIn : small ⊆ frameInterior b := iUnion_subset fun w =>
    frameInterior_cube_subset hb w.val
  have hSmallCover : (⋃ w : {w : J // frameCubeSide b w.val ≤ t}, cube w.val) ⊆
      (fun x : Ambient ((n+1)+1) => (dropLast x).ofLp) ⁻¹' small := by
    intro x hx
    obtain ⟨w, hw⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨w.val.val,w.property⟩, hw⟩
  have hSmall := (hRaw hD shape b hs hTwo hHeight).1 t ht
  rw [projectedFrameMeasure_apply hD b hSmallMeas hSmallIn,
    projectedFrameMeasure_apply hD b (isOpen_frameInterior b).measurableSet subset_rfl] at hSmall
  change μ ((fun x : Ambient ((n+1)+1) => (dropLast x).ofLp) ⁻¹' small) ≤
    ENNReal.ofReal ((t/pitch b)^β)*μ (frameCylinder b) at hSmall
  change μ (⋃ w : J, tail w) ≤ ENNReal.ofReal ((1+C₀)*v^δ)*μ (frameCylinder b)
  refine hSplit.trans ((add_le_add_left ((measure_mono hSmallCover).trans hSmall) _).trans ?_)
  rw [hTv, huv, Real.sqrt_eq_rpow, ← Real.rpow_mul hv.le, ← Real.rpow_mul hv.le,
    ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  have hβ' : δ ≤ (1/2)*β := by dsimp [δ]; linarith [min_le_left (β/2) (γ/2)]
  have hγ' : δ ≤ (1/2)*γ := by dsimp [δ]; linarith [min_le_right (β/2) (γ/2)]
  have hβBound := Real.rpow_le_rpow_of_exponent_ge hv hv₁ hβ'
  have hγBound := Real.rpow_le_rpow_of_exponent_ge hv hv₁ hγ'
  nlinarith [mul_le_mul_of_nonneg_left hγBound hC₀.le]

/-- For a fixed relative Whitney cutoff the power estimate holds at all
positive test sides. Above the cutoff the enclosing frame mass suffices. -/
theorem uniform_actual_frame_whitney_tail_all_scales {K M τ η A a : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hη : 0 ≤ η) (hA : 0 < A) (ha : 0 < a) (minLevel : ℕ) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ {D : Set (Ambient ((n+1)+1))} (hD : IsOpen D)
        (_shape : OutwardPhaseModels (n+1) K M τ D)
        (b : Box (Fin (n+1))) (_hs : 0 < pitch b)
        (_hTwo : ∃ a, ∀ i, b.width i = pitch b ∨ b.width i = a)
        (_hHeight : ∀ w : FrameWord (Fin (n+1)), 0 < pitch (frameBoxAt b w) →
          FrameHeightEnvelope D η (frameBoxAt b w))
        {u : ℝ} (_hu : 0 < u),
        planarEntranceMeasure hD (frameWhitneySmallSupports b A a minLevel u) ≤
          ENNReal.ofReal (C*(u/pitch b)^δ)*planarEntranceMeasure hD (frameCylinder b) := by
  obtain ⟨C₀, δ, hC₀, hδ, hTail⟩ := uniform_actual_frame_whitney_tail (n := n)
    hK hM hτ hτK hη hA ha
  let r := (resetOctadicSide minLevel)^2
  have hr : 0 < r := pow_pos (resetOctadicSide_pos _) _
  let C := max C₀ (r^δ)⁻¹
  have hC : 0 < C := hC₀.trans_le (le_max_left _ _)
  refine ⟨C, δ, hC, hδ, ?_⟩
  intro D hD shape b hs hTwo hHeight u hu
  by_cases h : u/pitch b < r
  · exact (hTail hD shape b hs hTwo hHeight minLevel hu h).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (Real.rpow_nonneg (div_nonneg hu.le hs.le) _))) _)
  · have hb (i : Fin (n+1)) : 0 ≤ b.width i := hs.le.trans (Finset.inf'_le _ (Finset.mem_univ i))
    have h₁ : 1 ≤ C*(u/pitch b)^δ := by
      have hp : 0 < r^δ := Real.rpow_pos_of_pos hr _
      calc
        _ = (r^δ)⁻¹ * r^δ := (inv_mul_cancel₀ hp.ne').symm
        _ ≤ C*(u/pitch b)^δ := mul_le_mul (le_max_right _ _)
          (Real.rpow_le_rpow hr.le (le_of_not_gt h) hδ.le) (le_of_lt hp) hC.le
    apply (measure_mono (frameWhitneySmallSupports_subset_frameCylinder hb hA minLevel)).trans
    simpa only [ENNReal.ofReal_one, one_mul] using
      mul_le_mul_left (ENNReal.ofReal_le_ofReal h₁) (planarEntranceMeasure hD (frameCylinder b))

/-- In a flat insertion array the exact reset depth and base placement
supply the envelope for the complete Whitney power estimate. -/
theorem uniform_actual_flat_frame_whitney_tail {K M τ η A a : ℝ}
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hη : 0 ≤ η) (hA : 0 < A) (ha : 0 < a) (minLevel : ℕ) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ {J : Type*} {F : Set (Ambient ((n+1)+1))} (b : Box (Fin (n+1)))
        (_hs : 0 < pitch b) (_hTwo : ∃ a, ∀ i, b.width i = pitch b ∨ b.width i = a)
        (_hFlat : ∀ z ∈ frameCylinder b, z ∈ F ↔ 0 < planarHeight z)
        (P : J → Set (Ambient (n+1))) (inserted : J → Set (Ambient ((n+1)+1)))
        (_hDisjoint : Pairwise fun j k => Disjoint (P j) (P k))
        (_hSupport : ∀ j, inserted j ⊆ resetDoublePyramid (P j) a)
        (_hThin : ∀ j z, z ∈ inserted j → -(η * resetWall (P j) z) ≤ planarHeight z)
        (_hBase : ∀ j, (∃ p ∈ P j, p.ofLp ∈ frameInterior b) →
          ∃ v : FrameWord (Fin (n+1)), P j ⊆ {p | p.ofLp ∈ frameInterior (frameCubeAt b v)})
        (_hUpper : upperHalfSpace (n+1) ⊆ F)
        (hOpen : IsOpen (F ∪ ⋃ j, inserted j))
        (_hShape : OutwardPhaseModels (n+1) K M τ (F ∪ ⋃ j, inserted j))
        {u : ℝ} (_hu : 0 < u),
        planarEntranceMeasure hOpen (frameWhitneySmallSupports b A a minLevel u) ≤
          ENNReal.ofReal (C*(u/pitch b)^δ)*planarEntranceMeasure hOpen (frameCylinder b) := by
  obtain ⟨C, δ, hC, hδ, hTail⟩ := uniform_actual_frame_whitney_tail_all_scales (n := n)
    hK hM hτ hτK hη hA ha minLevel
  refine ⟨C, δ, hC, hδ, ?_⟩
  intro J F b hs hTwo hFlat P inserted hDisjoint hSupport hThin hBase hUpper hOpen shape u hu
  have hb (i : Fin (n+1)) : 0 ≤ b.width i := hs.le.trans (Finset.inf'_le _ (Finset.mem_univ i))
  exact hTail hOpen shape b hs hTwo
    (frameHeightEnvelope_of_flat_insertions hb hFlat P inserted hη hDisjoint
      hSupport hThin hBase hOpen hUpper) hu

end

end ABG5
