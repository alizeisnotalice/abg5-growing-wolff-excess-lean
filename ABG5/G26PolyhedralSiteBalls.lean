module

public import ABG5.G26PolyhedralEdges
public import ABG5.G26AffinePrototype
public import ABG5.SimilarityReturnWindows

/-! Uniform positive inside balls in the full signed octadic apertures. -/

@[expose] public section

namespace ABG5

open Harmonic Metric Set

noncomputable section

private theorem inwardUnitBall_subset {d : ℕ} (hd : 0 < d) {b : ℝ} (hb : 0 < b) :
    ball (horizontalLayer (b/4) (0 : Ambient d)) (min (1/8) (b/8)) ⊆
      resetDoublePyramid (sweepUnitBase d) b ∩ upperHalfSpace d := by
  intro z hz
  let p := horizontalLayer (b/4) (0 : Ambient d)
  have hdist : dist z p < min (1/8) (b/8) := hz
  have ht : |z (Fin.last d)-b/4| < b/8 := by
    have h := (PiLp.dist_apply_le z p (Fin.last d)).trans_lt
      (hdist.trans_le (min_le_right _ _))
    simpa [Real.dist_eq, p, horizontalLayer] using h
  have ht' := abs_lt.mp ht
  have hPos : 0 < z (Fin.last d) := by linarith [ht'.1]
  refine ⟨(sweepUnitPyramid_mem_iff hd hb z).mpr ?_, hPos⟩
  intro i
  have hc : |z i.castSucc| < 1/8 := by
    have h := (PiLp.dist_apply_le z p i.castSucc).trans_lt
      (hdist.trans_le (min_le_left _ _))
    simpa [Real.dist_eq, p, horizontalLayer] using h
  rw [abs_of_pos hPos]
  linarith [mul_lt_mul_of_pos_left hc hb, ht'.2]

/-- The normalized signed placement gives a Euclidean ball of radius
`min (1/8) (b/8)` times the actual side inside every selected aperture
and inside the fluid. -/
theorem TiltedTerminalSite.central_insideBall_of_signed {d : ℕ} {C : Type*}
    {chart : C → TiltedTerminalChart d} {A : ℝ} {minLevel : ℕ}
    (s : TiltedTerminalSite chart (frameUnitOpenCube d) (IsometryEquiv.refl _) A minLevel)
    {F : Set (Ambient (d+1))} (hd : 0 < d) {b : ℝ} (hb : 0 < b)
    (hFlat : ∀ z ∈ resetDoublePyramid (sweepUnitBase d) b,
      s.centralCenter+s.width • s.centralTurn z ∈ F ↔ z ∈ upperHalfSpace d) :
    ball (s.centralCenter+s.width • s.centralTurn (horizontalLayer (b/4) (0 : Ambient d)))
      (s.width * min (1/8) (b/8)) ⊆ F ∩ s.support b := by
  have hs : 0 < s.width := resetOctadicSide_pos _
  let e := exitSimilarity s.centralCenter hs s.centralTurn
  change ball (e (horizontalLayer (b/4) (0 : Ambient d))) (s.width * min (1/8) (b/8)) ⊆ _
  rw [← image_ball_exitSimilarity]
  rintro x ⟨z,hz,rfl⟩
  have h := inwardUnitBall_subset hd hb hz
  refine ⟨(hFlat z h.1).mpr h.2,?_⟩
  rw [← s.centralPlacement_support b, terminalUnitBase_eq_sweepUnitBase]
  exact ⟨z,h.1,rfl⟩

end

end ABG5
