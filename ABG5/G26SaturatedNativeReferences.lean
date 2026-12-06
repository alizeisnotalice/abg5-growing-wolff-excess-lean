module

public import ABG5.G26RecordedNativeFamily
public import ABG5.G26SaturatedTerminalPacking

/-! The native references on the same saturated atlas as the records. -/

@[expose] public section

namespace ABG5

open Harmonic HighSeedReference Set

noncomputable section

/-- This is the physical chart and reference portion of
`G26RecordedNativeFamily`, with the genuine relative-frontier clause
retained for the later uniform record cover. -/
theorem exists_g26_saturated_native_references
    {k : ℕ} {ι : Type} {a C : ℝ} (F : ℕ → FrozenCapArray (k+2) ι a C)
    {l c B η A K M τ : ℝ} {q : ℕ} (hq : 0 < q)
    (hB : 0 < B) (hA : 0 < A) (hBη : B < η) (hη₁ : 2*η < 1)
    (hFit : 1 ≤ η*A) (hDisk : (1+2*K)*(2*1) ≤ A)
    (hCentralFit : 1 ≤ ((η-B)/(1+η))*A)
    (hK : 3 ≤ K) (hM : (K+3)*(32*K) ≤ M) (hτ : 0 ≤ τ)
    (hτK : τ ≤ 1/(16*K^2)) (hResetSmall : 2*(4*η*(1+1)/(1-η)) ≤ 1)
    (hSmall : (4*η*(1+1)/(1-η))*(2*M) ≤ τ)
    (p : ℕ → Space (k+1)) (hp : ∀ m, p m ∈ upperHalfSpace (k+3))
    (hProto : ∀ m, UniformPhaseModel
      (upperHalfSpace (k+3) ∪ g26CenteredCap ((F m).withG26Witness l c) B) K)
    (hAffine : ∀ m, FiniteAffineSet
      (upperHalfSpace (k+3) ∪ g26WorldCap ((F m).withG26Witness l c) B)) :
    ∃ Faces : ℕ → Type, ∃ chart : ∀ m, Faces m → TiltedTerminalChart (k+3),
      ∃ _ : ∀ m, G26LiteralChartReferenceData (k+1) η
        (g26CenteredCap ((F m).withG26Witness l c) B) (p m) (chart m) A 1 (q+m) K M τ,
      (∀ m i, (chart m i).InsidePositive (upperHalfSpace (k+3) ∪ g26WorldCap ((F m).withG26Witness l c) B)) ∧
      (∀ m (s : G26TerminalSites (chart m) A (q+m)),
        s.support 1 ⊆ resetDoublePyramid (frameUnitOpenCube (k+3)) η) ∧
      ∀ m i v, v ∈ frontier (chart m i).patch →
        (chart m i).pose (resetFrameBasePoint v) ∈ terminalRootObservation (k+2) η →
        ¬ HasFlatGerm (upperHalfSpace (k+3) ∪ g26WorldCap ((F m).withG26Witness l c) B)
          ((chart m i).pose (resetFrameBasePoint v)) := by
  have hLocal m : ∃ Faces : Type, ∃ chart : Faces → TiltedTerminalChart (k+3),
      ∃ _ : G26LiteralChartReferenceData (k+1) η
        (g26CenteredCap ((F m).withG26Witness l c) B) (p m) chart A 1 (q+m) K M τ,
      (∀ i, (chart i).InsidePositive (upperHalfSpace (k+3) ∪ g26WorldCap ((F m).withG26Witness l c) B)) ∧
      (∀ s : G26TerminalSites chart A (q+m),
        s.support 1 ⊆ resetDoublePyramid (frameUnitOpenCube (k+3)) η) ∧
      ∀ i v, v ∈ frontier (chart i).patch →
        (chart i).pose (resetFrameBasePoint v) ∈ terminalRootObservation (k+2) η →
        ¬ HasFlatGerm (upperHalfSpace (k+3) ∪ g26WorldCap ((F m).withG26Witness l c) B)
          ((chart i).pose (resetFrameBasePoint v)) := by
    let D := (F m).withG26Witness l c
    obtain ⟨s,T,Faces,hFinite,chart,hSign,hChartDis,hMark,hNonflat,hInside,L,hL,P,hSupport,hSide,⟨packing⟩⟩ :=
      exists_g26WorldCap_saturatedTerminalPacking D (q+m) hA hB.le (by linarith : 0 < K)
        one_pos hBη hCentralFit hDisk (hProto m) (hAffine m)
    let _ : Fintype Faces := hFinite
    let _ : Fintype (TerminalSeamIndex T ⊕ (Fin (k+3) × Bool)) := Fintype.ofFinite _
    obtain ⟨data⟩ := exists_g26_literal_centered_reference_data_of_terminal_charts D
      ((F m).isOpen_withG26Witness l c) hB hA hBη hη₁ hFit hDisk hCentralFit
      hK hM hτ hτK hResetSmall hSmall (hProto m) (by omega : 0 < q+m)
      chart hL packing hSupport hSide hSign hChartDis (terminalSeam T) hMark (p m) (hp m)
    exact ⟨Faces,chart,data,hSign,hInside,hNonflat⟩
  choose Faces chart native hSign hInside hNonflat using hLocal
  exact ⟨Faces,chart,native,hSign,hInside,hNonflat⟩

end

end ABG5
