module

public import ABG5.G26NativeRecordAssembly
public import ABG5.G26PositiveBranchNonflat
public import ABG5.G26StaticCutAtlas

/-! The static and positive-branch records describe the same physical root. -/

@[expose] public section

namespace ABG5

open Harmonic HighSeedReference Metric Set

noncomputable section

variable {k : ℕ} {η₀ : ℝ} {cap₀ : Set (Space k)} {p₀ : Space k}
  {old : G26LiteralReferenceData k η₀ cap₀ p₀} {hOldThin : η₀ ≤ 1/8}
  (R : G26SuccessorNativeRequest old hOldThin)

local notation "pitch" => g26OctadicPitch R.q
local notation "collar" => (R.w/4)
local notation "swap" => capVerticalSwap (k+2)

/-- The two actual tip cuts transported to the centered root. -/
def G26SuccessorNativeRequest.centeredTipCut (s : Bool) : TerminalAffineCut (k+1+3) :=
  g26CenteredTipCut (k+2) (if s then 1/2-collar else -(1/2)+collar)

set_option maxHeartbeats 1600000 in
/-- The static collar, cell rims, and exact tips join the positive
records of the same frozen array. -/
theorem G26SuccessorNativeRequest.records_of_positiveBranchAtlas
    (T : G26NativeCutAtlas k pitch) {radius tipFactor : ℝ}
    (hRadius : 0 ≤ radius) (hTip : 0 ≤ tipFactor)
    (hPositive : ∀ m j x (i : g26CellIndices (k+2) pitch collar),
      x ∈ frontier (R.frozen m).domain → ¬ HasFlatGerm (R.frozen m).domain x →
      dropLast (dropLast x) ∈ sweepMicrocell (g26LatticeOrigin (k+2)) pitch i →
      0 < capAmplitude (R.frozen m).lo (R.frozen m).hi (R.frozen m).width (x (Fin.last (k+3))) →
      T.EarlyOrTip R.centeredTipCut radius tipFactor m j (swap x)) :
    Nonempty (G26RecordedNativeFamily k R.frozen pitch collar R.B R.η R.A R.K R.M R.τ R.q) := by
  let V := G26NativeCutAtlas.static k pitch collar
  let ρ := g26StaticCutRadius k pitch R.η
  have hρ : 0 < ρ := g26StaticCutRadius_pos _ _ _
  have hpitch : 0 < pitch := resetOctadicSide_pos _
  refine R.records_of_nativeCutAtlas (T.join V) R.centeredTipCut
    (r₀ := max radius ρ) (hRadius.trans (le_max_left _ _)) hTip ?_
  intro m j z hz hzObs hNo
  let zc := (IsometryEquiv.addLeft (attenuationUnitCenter (k+3))).symm z
  rcases R.static_nonflat_world m hz hzObs hNo with ⟨i,hiCut,hiBall⟩ | ⟨s,hs⟩ | ⟨i,hi,hp,hFrontier⟩
  · left
    refine ⟨0,Nat.zero_le _,Sum.inr i,hiCut,(mem_ball.mp hiBall).le.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (terminalBlockSide_pos hpitch _).le
  · right
    refine ⟨s,?_⟩
    have hMem : zc ∈ (R.centeredTipCut s).points := by
      rw [G26SuccessorNativeRequest.centeredTipCut, g26CenteredTipCut_points]
      change swap zc ∈ terminalCapTipPlane (if s then 1/2-collar else -(1/2)+collar)
      rwa [← R.static_tip_eq m s]
    rw [infDist_zero_of_mem hMem]
    exact mul_nonneg hTip (terminalBlockSide_pos hpitch _).le
  · let x := swap zc
    let y := x (Fin.last (k+3))
    let P := R.frozen m
    have hWidth := P.width_pos
    have hp' : 0 < capAmplitude P.lo P.hi P.width y := hp
    rw [capAmplitude,lt_max_iff] at hp'
    have hPos := (lt_min_iff.mp (hp'.resolve_right (lt_irrefl _))).1
    rw [lt_div_iff₀ hWidth,zero_mul,lt_min_iff] at hPos
    have hAfter : P.lo < (dropLast zc) (Fin.last (k+2)) := by
      have hy : y = (dropLast zc) (Fin.last (k+2)) := by
        simp [y,x,capVerticalSwap,signedPoint,dropLast]
      rw [← hy]
      linarith [hPos.1]
    have hCollar : g26WitnessCenter (k+2) collar (Fin.last (k+2))+pitch/16 ≤ P.lo := by
      linarith [R.witness_separated m]
    have hBare := g26_world_nonflat_to_ordinarySweep P hCollar (R.witnessed_geometry m).2.1 hz hNo hAfter
    have hBack : swap x = zc := capVerticalSwap_involutive _ _
    have h := hPositive m j x i hFrontier hBare.2 hi hp
    rw [hBack] at h
    rcases h with ⟨e,he,q,hqCut,hqBall⟩ | ht
    · exact Or.inl ⟨e,he,Sum.inl q,hqCut,hqBall.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (terminalBlockSide_pos hpitch _).le)⟩
    · exact Or.inr ht

end

end ABG5
