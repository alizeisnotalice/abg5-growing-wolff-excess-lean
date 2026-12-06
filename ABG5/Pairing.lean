module

public import ABG5.Geometry
public import Mathlib.Data.Fintype.Card

@[expose] public section
namespace ABG5

noncomputable def partialFlag (s a : ℝ) (j : ℕ) : Bool := decide (clipped s a j < s)

noncomputable def partnerIndex (s a : ℝ) (j : ℕ) : ℕ :=
  if partialFlag s a j then j-1 else j

private theorem partial_ne_zero {s a : ℝ} (hs : 0 < s) (ha : s ≤ a) {j : ℕ}
    (h : partialFlag s a j = true) : j ≠ 0 := by
  intro hj
  subst j
  simp [partialFlag, clipped, min_eq_left ha, max_eq_right hs.le] at h

/-- Decrementing every truncated index sends any positive partial box to a
full box. This needs no assumption on the number of distinct parent widths. -/
theorem partner_full {s a : ℝ} (hs : 0 < s) (ha : s ≤ a) {j : ℕ}
    (hj : 0 < clipped s a j) : clipped s a (partnerIndex s a j) = s := by
  rcases h : partialFlag s a j with _ | _
  · have h' : s ≤ clipped s a j := by simpa [partialFlag] using h
    unfold partnerIndex
    rw [h]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact le_antisymm (max_le hs.le (min_le_left _ _)) h'
  · have hj' := partial_ne_zero hs ha h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj'
    have hm : 0 < a-(m+1:ℕ)*s := by
      unfold clipped at hj
      rcases lt_max_iff.mp hj with hh | hh
      · exact (lt_irrefl _ hh).elim
      · exact hh.trans_le (min_le_right _ _)
    simp only [partnerIndex, h, ↓reduceIte, Nat.add_one_sub_one, clipped]
    push_cast at hm
    rw [add_mul, one_mul] at hm
    rw [min_eq_left (by linarith), max_eq_right hs.le]

private theorem partner_inj {s a : ℝ} (hs : 0 < s) (ha : s ≤ a) {i j : ℕ}
    (hp : partnerIndex s a i = partnerIndex s a j)
    (hf : partialFlag s a i = partialFlag s a j) : i = j := by
  cases hi : partialFlag s a i with
  | false => simpa [partnerIndex, hi, ← hf] using hp
  | true =>
    have hj : partialFlag s a j = true := hf.symm.trans hi
    have hi' := partial_ne_zero hs ha hi
    have hj' := partial_ne_zero hs ha hj
    simp only [partnerIndex, hi, hj, ↓reduceIte] at hp
    omega

/-- Each full d-dimensional box has at most 2^d-1 partial partners, by
injection into the nonempty coordinate masks. -/
theorem partner_count {d : ℕ} {s : ℝ} (hs : 0 < s) (a : Fin d → ℝ) (ha : ∀ i, s ≤ a i)
    (S : Finset (Fin d → ℕ)) (z : Fin d → ℕ)
    (hpartner : ∀ j ∈ S, ∀ i, partnerIndex s (a i) (j i) = z i)
    (hpart : ∀ j ∈ S, ∃ i, partialFlag s (a i) (j i) = true) :
    S.card ≤ 2^d - 1 := by
  classical
  let mask (j : Fin d → ℕ) := fun i => partialFlag s (a i) (j i)
  let T : Finset (Fin d → Bool) := Finset.univ.erase (fun _ => false)
  have hmap (j) (hj : j ∈ S) : mask j ∈ T := by
    obtain ⟨i,hi⟩ := hpart j hj
    apply Finset.mem_erase.mpr
    refine ⟨?_, Finset.mem_univ _⟩
    intro h
    have := congrFun h i
    simp [mask, hi] at this
  have hinj : Set.InjOn mask S := by
    intro j hj j' hj' h
    funext i
    exact partner_inj hs (ha i) ((hpartner j hj i).trans (hpartner j' hj' i).symm) (congrFun h i)
  have hcard := Finset.card_le_card_of_injOn mask hmap hinj
  simpa [T] using hcard

end ABG5
