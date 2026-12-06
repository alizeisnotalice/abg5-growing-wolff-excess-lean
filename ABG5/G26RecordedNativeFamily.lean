module

public import ABG5.G26CapRaiseGeometry
public import ABG5.G26IndexedSweptSupports
public import ABG5.G26SuccessorReferences
public import ABG5.G26WitnessFlux

@[expose] public section

namespace ABG5

open Filter Harmonic MeasureTheory Metric Set
open scoped ENNReal Topology

noncomputable section

/-- Native cap references at all cutoff depths and the terminal records
for their actual full-amplitude encoder. -/
structure G26RecordedNativeFamily (k : ℕ) {ι : Type} {a C : ℝ}
    (F : ℕ → FrozenCapArray (k+2) ι a C)
    (l c B η A K M τ : ℝ) (q : ℕ) where
  Faces : ℕ → Type
  chart : ∀ m, Faces m → TiltedTerminalChart (k+3)
  pole : ℕ → Space (k+1)
  native : ∀ m, G26LiteralChartReferenceData (k+1) η
    (g26CenteredCap ((F m).withG26Witness l c) B) (pole m) (chart m) A 1 (q+m) K M τ
  records : ∀ {Ce ae : ℝ}
    (S : OctadicIndexedSweptCoding (fun m ↦ (native m).data.FullSite)
      (fun m ↦ capPlanarEntranceMeasure (native m).data.isOpen_sweptPhase)
      (g26SweptObservation (k+1) 1) ((8:ℝ)^q) Ce ae 1),
    (∀ m, S.code m = (native m).data.fullActiveCode ∘ g26SweptCoordinateSwap (k+1)) →
    (∀ m i, S.age m i = ((native m).terminalFullEquiv.symm i).1.2.1 - (q+m)) →
    Nonempty (OctadicIndexedSweptTerminalRecords.{0,0}
      (fun m ↦ (native m).data.isOpen_sweptPhase) (g26SweptObservation (k+1) 1) S)

end

end ABG5
