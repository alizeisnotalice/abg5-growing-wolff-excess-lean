module

public import ABG5.AttenuationResetReference

/-!
# Planar motion columns for the mounted attenuation
-/

@[expose] public section

namespace ABG5

open Filter Harmonic MeasureTheory Metric Set
open scoped ENNReal Topology InnerProductSpace

noncomputable section

variable {n : ℕ}

/-- A larger compact footprint can record the planar points of a root
observation patch as well as the changing domain itself. -/
def PlanarMotionAlong.enlargeFootprint
    {domains : ℕ → Set (Ambient (n+1))} {D : Set (Ambient (n+1))}
    (m : PlanarMotionAlong domains D) {K : Set (Ambient n)} (hK : IsCompact K)
    (hSub : m.footprint ⊆ K) : PlanarMotionAlong domains D where
  open_stages := m.open_stages
  open_limit := m.open_limit
  sides := m.sides
  corkscrews := m.corkscrews
  floor := m.floor
  lower_stages := m.lower_stages
  lower_limit := m.lower_limit
  footprint := K
  compact_footprint := hK
  exterior_stages j x hx := m.exterior_stages j x (fun hm => hx (hSub hm))
  exterior_limit x hx := m.exterior_limit x (fun hm => hx (hSub hm))

def unitRootClosedProjection (n : ℕ) : Set (Ambient n) :=
  WithLp.toLp 2 '' Set.pi univ (fun _ : Fin n => Icc (0:ℝ) 1)

theorem isCompact_unitRootClosedProjection :
    IsCompact (unitRootClosedProjection n) :=
  (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)

private theorem mem_unitRootClosedProjection_of_mem_cylinder {z : Ambient (n+1)}
    (hz : z ∈ frameCylinder (initialRootBox n)) :
    dropLast z ∈ unitRootClosedProjection n := by
  refine ⟨(dropLast z).ofLp, fun i _ => ?_, WithLp.toLp_ofLp 2 (dropLast z)⟩
  exact ⟨(hz i).1.le, by simpa [initialRootBox] using (hz i).2.le⟩

private theorem dropLast_planeEmbed_eq (x : Ambient n) : dropLast (planeEmbed x) = x := by
  change Harmonic.dropLast (planeEmbed x) = x
  rw [← horizontalLayer_zero x, dropLast_horizontalLayer]

/-- The affine base-edge extensions of the literal initial root. -/
def initialRootEdge (q : Fin (n+1) × Bool) : TerminalAffineCut ((n+1)+1) where
  direction := pyramidWallDirection q.1
  anchor := horizontalLayer 0 (EuclideanSpace.single q.1 (if q.2 then 1 else 0))
  codim := pyramidWallDirection_codim q.1

/-- A planar point on the wall of the literal root belongs to one of
its finite affine base-edge extensions. -/
theorem initialRootCylinder_frontier_plane_subset_edges :
    frontier (frameCylinder (initialRootBox (n+1))) ∩ {z | z (Fin.last (n+1)) = 0} ⊆
      ⋃ q, (initialRootEdge q).points := by
  let B := frameCylinder (initialRootBox (n+1))
  intro z hz
  have hN : z ∉ B := by
    have he := hz.1
    rw [frontier, (isOpen_frameCylinder _).interior_eq] at he
    exact he.2
  have hZero : z (Fin.last (n+1)) = 0 := hz.2
  have hBox (j : Fin (n+1)) : z j.castSucc ∈ Icc (0:ℝ) 1 := by
    apply closure_minimal _ ((isClosed_Icc (a := 0) (b := 1)).preimage (PiLp.continuous_apply 2 _ _))
      (frontier_subset_closure hz.1)
    intro y hy
    have hu := (hy j).2.le
    change y j.castSucc ≤ (0:ℝ)+1 at hu
    exact ⟨(hy j).1.le, by simpa only [zero_add] using hu⟩
  have hWall : ∃ j : Fin (n+1), z j.castSucc = 0 ∨ z j.castSucc = 1 := by
    by_contra! hNo
    apply hN
    intro j
    change 0 < z j.castSucc ∧ z j.castSucc < 0 + 1
    rw [zero_add]
    exact ⟨lt_of_le_of_ne (hBox j).1 (hNo j).1.symm,
      lt_of_le_of_ne (hBox j).2 (hNo j).2⟩
  obtain ⟨j, hWall⟩ := hWall
  have hAux (upper : Bool) (hj : z j.castSucc = if upper then 1 else 0) :
      z ∈ (initialRootEdge (j,upper)).points := by
    let v : Ambient (n+1) := EuclideanSpace.single j (if upper then 1 else 0)
    let o := horizontalLayer 0 v
    have ho : pyramidWallOrigin o 0 j true = o := by
      simp [pyramidWallOrigin, EuclideanSpace.single]
    change z - o ∈ pyramidWallDirection j
    rw [← ho]
    change z ∈ pyramidWallEdge o 0 j true
    rw [mem_pyramidWallEdge_iff]
    constructor
    · have hej : o j.castSucc = (if upper then 1 else 0) := by
        have hDrop : Harmonic.dropLast o = v := dropLast_horizontalLayer 0 v
        have hEval : o j.castSucc = v j := congrArg (fun q : Ambient (n+1) => q j) hDrop
        rw [hEval]
        simp [v, EuclideanSpace.single]
      simpa only [ite_true, zero_div, add_zero, hej] using hj
    · simpa only [o, horizontalLayer_height] using hZero
  rcases hWall with hL | hU
  · exact mem_iUnion.mpr ⟨(j,false), hAux false hL⟩
  · exact mem_iUnion.mpr ⟨(j,true), hAux true hU⟩

/-- The planar wall of the literal root cylinder has zero actual flux.
Its intersection with the repeated frontier lies on the affine base edges. -/
theorem planarEntranceMeasure_frontier_initialRootCylinder_eq_zero
    {D : Set (Ambient ((n+1)+1))} (hD : IsOpen D) {K M τ : ℝ}
    (hShape : OutwardPhaseModels (n+1) K M τ D)
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    (hCover : frontier D ⊆ frameCylinder (initialRootBox (n+1)) ∪
      {z | z.ofLp (Fin.last (n+1)) = 0}) :
    planarEntranceMeasure hD (frontier (frameCylinder (initialRootBox (n+1)))) = 0 := by
  let B := frameCylinder (initialRootBox (n+1))
  have hSub : frontier B ∩ frontier D ⊆ ⋃ q, (initialRootEdge q).points := by
    intro z hz
    have hN : z ∉ B := by
      have he := hz.1
      rw [frontier, (isOpen_frameCylinder _).interior_eq] at he
      exact he.2
    exact initialRootCylinder_frontier_plane_subset_edges ⟨hz.1, (hCover hz.2).resolve_left hN⟩
  obtain ⟨floor, hFloor⟩ := hShape.lower
  have hFront := planarEntranceMeasure_ae_frontier hD hShape.upper hFloor
  calc
    _ = planarEntranceMeasure hD (frontier B ∩ frontier D) :=
      measure_congr (hFront.mono fun _ hz => ⟨fun h => ⟨h,hz⟩, And.left⟩)
    _ = 0 := measure_mono_null hSub (measure_iUnion_null fun q =>
      (initialRootEdge q).planarEntranceMeasure_eq_zero hD hShape hK hM hτ hτK)

namespace ResetMotion

variable {X I : Type*} [TopologicalSpace X] (G : ResetMotion ((n+1)+1) X I)

/-- The actual repeated fluid supplies the compact-side motion even at
zero attenuation. Only the limiting bilateral geometry is needed for
corkscrews in the entrance convergence argument. -/
def UnitRootGeometry.planarMotionAlong {η K M τ : ℝ} (h : G.UnitRootGeometry η)
    (hShape : ∀ x, OutwardPhaseModels (n+1) K M τ (G.fluid x))
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    {s : ℕ → X} {x : X} (hs : Tendsto s atTop (𝓝 x)) :
    PlanarMotionAlong (G.fluid ∘ s) (G.fluid x) := by
  have hM₀ : 1 ≤ M := by nlinarith
  have hτ₀ : τ ≤ 1/(4*K) := hτK.trans
    (one_div_le_one_div_of_le (by positivity) (by nlinarith))
  have hBalls := twoSidedPhaseBalls_of_local_comparison (G.open_fluid x)
    hK hM₀ hτ hτ₀ (hShape x).localModels
  have hC := hasExteriorCorkscrews_of_twoSidedPhaseBalls (by positivity) hBalls
  exact (G.planarMotionAlong h.base h.mounted hs hC).enlargeFootprint
    ((isCompact_closedBall 0 _).union isCompact_unitRootClosedProjection) subset_union_left

/-- The fixed observed root is a valid moving-patch column of the actual
planar experiment. Its wall is null, including at both endpoints. -/
theorem UnitRootGeometry.initialRootPatchMotion {η K M τ : ℝ} (h : G.UnitRootGeometry η)
    (hShape : ∀ x, OutwardPhaseModels (n+1) K M τ (G.fluid x))
    (hK : 1 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ) (hτK : τ ≤ 1/(16*K^2))
    {s : ℕ → X} {x : X} (hs : Tendsto s atTop (𝓝 x)) :
    let B := frameCylinder (initialRootBox (n+1))
    PlanarPatchMotion (h.planarMotionAlong G hShape hK hM hτ hτK hs) (fun _ => B) B := by
  intro B
  have hOut (p : Ambient (n+1))
      (hp : p ∉ (h.planarMotionAlong G hShape hK hM hτ hτK hs).footprint) :
      planeEmbed p ∉ B := by
    intro hpB
    have he := mem_unitRootClosedProjection_of_mem_cylinder hpB
    rw [dropLast_planeEmbed_eq] at he
    exact hp (Or.inr he)
  exact ⟨fun _ => (isOpen_frameCylinder _).measurableSet, (isOpen_frameCylinder _).measurableSet,
    ⟨fun _ _ hK => Eventually.of_forall fun _ => hK.trans interior_subset,
      fun _ _ hK => Eventually.of_forall fun _ => hK⟩,
    fun _ => hOut, hOut,
    planarEntranceMeasure_frontier_initialRootCylinder_eq_zero (G.open_fluid x) (hShape x) hK hM hτ hτK
      (h.frontier_subset_root_or_plane G x)⟩

end ResetMotion

end
end ABG5
