module

public import ABG5.CenteredAttenuationPhysicalRootMotion
public import ABG5.CenteredReferenceTranslation

@[expose] public section

namespace ABG5

open Harmonic MeasureTheory Set
noncomputable section
variable {n : ℕ}

def centeredAttenuationMidpoint (d : ℕ) : Ambient d :=
  WithLp.toLp 2 (fun _ => 1/2)

/-- The horizontal midpoint translation carries the centered observation
cylinder to the literal unit observation cylinder. -/
theorem horizontalTranslate_centeredAttenuationRootCylinder (d : ℕ) :
    horizontalTranslate (centeredAttenuationMidpoint d) ''
      frameCylinder (centeredAttenuationRootBox d) = frameCylinder (initialRootBox d) := by
  let T := horizontalTranslate (centeredAttenuationMidpoint d)
  have hCoord (y : Ambient (d+1)) (i : Fin d) : (T y) i.castSucc = (1:ℝ)/2 + y i.castSucc := by
    simp [T, horizontalTranslate_apply, PiLp.add_apply, planeEmbed, centeredAttenuationMidpoint]
  change T '' frameCylinder (centeredAttenuationRootBox d) = frameCylinder (initialRootBox d)
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨y,hy,rfl⟩ i
    have hl := (hy i).1
    have hu := (hy i).2
    change -(1/2:ℝ) < y i.castSucc at hl
    change y i.castSucc < -(1/2:ℝ)+1 at hu
    change 0 < (T y) i.castSucc ∧ (T y) i.castSucc < 0+1
    rw [hCoord]
    constructor <;> linarith
  · intro z hz
    obtain ⟨y,rfl⟩ := T.surjective z
    refine ⟨y, ?_, rfl⟩
    intro i
    have hl := (hz i).1
    have hu := (hz i).2
    change 0 < (T y) i.castSucc at hl
    change (T y) i.castSucc < 0+1 at hu
    rw [hCoord] at hl hu
    change -(1/2:ℝ) < y i.castSucc ∧ y i.castSucc < -(1/2:ℝ)+1
    constructor <;> linarith

def PhysicalRootMotion.translateCenteredAttenuation {X I : Type*}
    [TopologicalSpace X] [MeasurableSpace I] {root : X → ProbabilityMeasure (ℕ → I)}
    (physical : PhysicalRootMotion n root) : PhysicalRootMotion n root :=
  physical.horizontalTranslate (centeredAttenuationMidpoint n)

theorem PhysicalRootMotion.translateCenteredAttenuation_rootPatch {X I : Type*}
    [TopologicalSpace X] [MeasurableSpace I] {root : X → ProbabilityMeasure (ℕ → I)}
    (physical : PhysicalRootMotion n root) {x : X}
    (hRoot : physical.rootPatch x = frameCylinder (centeredAttenuationRootBox n)) :
    physical.translateCenteredAttenuation.rootPatch x = frameCylinder (initialRootBox n) := by
  change Harmonic.horizontalTranslate (centeredAttenuationMidpoint n) '' physical.rootPatch x = _
  rw [hRoot, horizontalTranslate_centeredAttenuationRootCylinder]

end

end ABG5
