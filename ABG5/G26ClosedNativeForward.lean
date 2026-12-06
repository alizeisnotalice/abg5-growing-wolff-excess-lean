module

public import ABG5.G26ActualJunctionFactory
public import ABG5.G26Forward
public import ABG5.G26NativeRecordGlue

/-! The actual G26 rule supplies terminal records for every marked predecessor. -/

@[expose] public section

namespace ABG5

/-- Static cuts, the two ramps, the plateau, and its endpoints provide
one physical record family for each literal request of the marked rule. -/
theorem g26_nativeForwardRecords : G26NativeForwardRecords := by
  intro k r R
  obtain ⟨T, radius, tipFactor, hRadius, hTip, hRecord⟩ :=
    exists_g26_actual_positive_native_atlas r.data r.thin_enough R r.contraction_le
      r.full_frozen_affine r.full_piece_thin
  exact R.records_of_positiveBranchAtlas T hRadius.le hTip.le hRecord

end ABG5
