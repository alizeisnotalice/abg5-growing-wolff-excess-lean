module

public import ABG5.Recursion

@[expose] public section

namespace ABG5.Example
open Set

def box (k : ℕ) : Set (Point k) := {x | ∀ i, |x i| < 1}

theorem box_section (k : ℕ) : Section (box k) (box (k+1)) := by
  ext x
  constructor
  · intro h i
    have hi := h i.castSucc
    simpa [zeroEmbed] using hi
  · intro h i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [zeroEmbed]
    · simpa [zeroEmbed] using h j

/-- A runnable test of the abstract recursion on nested boxes. Here the
real-valued score is a label carried by the state. -/
def rule : MarkedRule where
  Ref _ := Unit
  State _ := ℝ
  domain {k} _ := box k
  actual t := t
  mark _ := ()
  high _ := 1
  profile _ t := t
  profile_cont _ := continuousOn_id
  profile_zero _ := rfl
  profile_one _ := rfl
  seed := ()
  seed_pos := by norm_num
  raise _ _ := ()
  raise_bound := by intro k r ε h; linarith
  initial t := t
  initial_mark _ := rfl
  initial_actual _ := rfl
  glue _ _ t := t
  glue_mark := by intro k s r t ht; exact Subsingleton.elim _ _
  glue_section := by intro k s r t _; exact box_section k
  glue_lower := by intro k s r t ht; exact le_rfl
  glue_upper := by intro k s r t ht; exact (le_max_right _ _).trans (le_max_right s _)

example : ∃ s : ℕ → ℝ, StrictMono s ∧ ∀ k, Section (box k) (box (k+1)) := by
  obtain ⟨q,s,_,_,_,_,_,hs,_,hm⟩ := rule.marked_forward
  exact ⟨s, hm, hs⟩

example : (lower 1 0, target 1 0, upper 1 0, lower 1 1) =
    (1/4, 5/16, 3/8, 5/8) := by norm_num [lower, target, upper]

def unitWindow (k : ℕ) : ℚ × ℚ × ℚ :=
  let d := (1:ℚ)/2^k
  (1 - (3/4)*d, 1 - (11/16)*d, 1 - (5/8)*d)

theorem unitWindow_eq (k : ℕ) : unitWindow k = (lower 1 k, target 1 k, upper 1 k) := rfl

end ABG5.Example

/-- Print the first four rational windows of the nested-box example. -/
def main : IO Unit := do
  IO.println "dimension  lower  target  upper"
  for k in List.range 4 do
    let (lower, target, upper) := ABG5.Example.unitWindow k
    IO.println s!"{k+3}          {lower}  {target}  {upper}"
