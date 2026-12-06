module

public import ABG5.OctadicFrozenLayout

/-! Actual slice localization on every positive-amplitude G26 cell. -/

@[expose] public section

namespace ABG5

open Harmonic Set

noncomputable section

/-- Every positive-amplitude slice agrees in its actual microcell with
the old *physical* truncation at the true signed scale. This includes the
two ramps and their junctions with the constant-amplitude product. The
auxiliary Euclidean truncation of the bounded prototype cancels exactly. -/
theorem g26FrozenMicrocell_exact_positive_slice
    {n : ℕ} {X J : Type*} [TopologicalSpace X] (G : ResetMotion (n+1) X J) (u : X)
    {K b : ℝ} (P : SweepPredecessorGeometry G u K b)
    (hK : 1 ≤ K) (hb : 0 ≤ b) (hb₁ : b ≤ 1/8) (hn : 0 < n) (m : ℕ)
    {l : ℝ} (hl : 0 < l) (c : ℝ) {W : ℝ} (hW : 0 < W)
    (σ : g26CellIndices n l c → Equiv.Perm (Fin n)) (flip : g26CellIndices n l c → Fin n → Bool)
    (i : g26CellIndices n l c) (x : Ambient (n+1+1))
    (hx : dropLast (dropLast x) ∈ sweepMicrocell (g26LatticeOrigin n) l i) :
    let F := g26FrozenMicrocellArray G u P hK hb hb₁ hn m hl c hW σ flip
    let p := capAmplitude F.lo F.hi F.width (x (Fin.last (n+1)))
    ∀ hp : 0 < p, x ∈ F.domain ↔
      dropLast x ∈ exitSimilarity (F.centers i) (mul_pos hl hp) (sweepSignedOrientation (σ i) (flip i)) ''
        G.widthCutoff u m := by
  intro F p hp
  let y := x (Fin.last (n+1))
  let z := dropLast x
  let A := F.centers i
  let O := sweepSignedOrientation (σ i) (flip i)
  let E := exitSimilarity A (mul_pos hl hp) O
  let E₀ := exitSimilarity 0 hl O
  have hPlace (v : Ambient (n+1)) : E v = A+p • E₀ v := by
    change A+(l*p) • O v = A+p • (0+l • O v)
    rw [zero_add,smul_smul,mul_comm l p]
  have hExact₀ : upperHalfSpace n ∪ F.prototypes i = E₀ '' G.widthCutoff u m := by
    change upperHalfSpace n ∪ sweepPhysicalPrototype G u m b hl (σ i) (flip i) = _
    have h := sweepPhysicalPrototype_exact_cutoff G u m hb hn P (0 : Ambient (n+1))
      (PiLp.zero_apply ..) hl (σ i) (flip i)
    simpa only [zero_add,image_id'] using h
  have hUpper : E '' upperHalfSpace n = upperHalfSpace n :=
    sweep_horizon_similarity_image A (F.center_height i) (mul_pos hl hp) (σ i) (flip i)
  change x ∈ F.domain ↔ z ∈ E '' G.widthCutoff u m
  constructor
  · rintro (h | ⟨hP,j,v,hv,he⟩)
    · rw [← hUpper] at h
      exact image_mono (P.upper_base.trans (by intro w hw; exact Or.inl hw)) h
    · have hv' : z ∈ physicalCapSite F.centers F.prototypes
          (capAmplitude F.lo F.hi F.width) y j := ⟨hP,v,hv,he⟩
      have hFoot := F.supported y j z hv'
      have hj : i = j := by
        by_contra hne
        exact Set.disjoint_left.mp (F.disjoint y hne) hx hFoot
      subst j
      have hV : v ∈ E₀ '' G.widthCutoff u m := hExact₀ ▸ Or.inr hv
      obtain ⟨w,hw,rfl⟩ := hV
      refine ⟨w,hw,?_⟩
      rw [hPlace]
      exact he.symm
  · rintro ⟨w,hw,he⟩
    have hV : E₀ w ∈ upperHalfSpace n ∪ F.prototypes i :=
      hExact₀.symm ▸ mem_image_of_mem E₀ hw
    rcases hV with hV | hV
    · apply Or.inl
      have h : w ∈ upperHalfSpace n := by
        have hh := sweep_horizon_similarity_image (0 : Ambient (n+1))
          (PiLp.zero_apply ..) hl (σ i) (flip i)
        have hm : E₀ w ∈ E₀ '' upperHalfSpace n := hh.symm ▸ hV
        exact E₀.injective.mem_set_image.mp hm
      change z ∈ upperHalfSpace n
      rw [← he,← hUpper]
      exact mem_image_of_mem E h
    · apply Or.inr
      exact ⟨hp,i,E₀ w,hV,he.symm.trans (hPlace w)⟩

/-- Reflection exchanges the actual rising and falling cap ramps. -/
theorem capAmplitude_transverse_reflection (lo hi w y : ℝ) :
    capAmplitude lo hi w y = capAmplitude (-hi) (-lo) w (-y) := by
  unfold capAmplitude
  rw [show -y- -hi = hi-y by ring,show -lo- -y = y-lo by ring,min_comm (hi-y) (y-lo)]

/-- The middle slice has exact amplitude one at both of its junctions. -/
theorem capAmplitude_eq_one_of_middle {lo hi w y : ℝ} (hw : 0 < w)
    (hLo : lo+w ≤ y) (hHi : y+w ≤ hi) : capAmplitude lo hi w y = 1 := by
  have h : w ≤ min (y-lo) (hi-y) := le_min (by linarith) (by linarith)
  have h' : 1 ≤ min (y-lo) (hi-y)/w := (le_div_iff₀ hw).mpr (by simpa using h)
  rw [capAmplitude,min_eq_right h',max_eq_left zero_le_one]

end

end ABG5
