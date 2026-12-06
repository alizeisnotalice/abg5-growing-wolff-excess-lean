module

public import ABG5.G26RecordedNativeWitness
public import ABG5.OutwardReferenceVertical

@[expose] public section

namespace ABG5

open Filter Harmonic MeasureTheory NormalWitness Set

noncomputable section

local notation "full" => (⟨1, by simp⟩ : Icc (0:ℝ) 1)

/-- Positive attenuations of the active reference have no nonzero local
translation direction on an open patch meeting the root boundary. -/
abbrev G26ReferenceRigid {k : ℕ} (r : OutwardReference k (Fin.last (k+2))) : Prop :=
  ∀ (x : Icc (0:ℝ) 1), 0 < x.val → ∀ U : Set (Space k), IsOpen U →
    ((frontier (r.domain x.val) ∩ frameCylinder (initialRootBox (k+2))) ∩ U).Nonempty →
    ∀ v : Space k, LocallyTranslates (frontier (r.domain x.val)) U v → v = 0

/-- A positive marked reference retains its physical prototype for the next
literal sweep. The final bounded domain is stored by the forward rule. -/
structure G26PositiveReference (k : ℕ) where
  thinness : ℝ
  cap : Set (Space k)
  pole : Space k
  data : G26LiteralReferenceData k thinness cap pole
  thin_enough : thinness ≤ 1/8
  affine : FiniteAffineSet cap
  cap_inside : cap ⊆ resetDoublePyramid (sweepUnitBase (k+2)) thinness
  full_amplitude : data.motion.amplitude full = 1
  contraction_le : data.motion.contraction ≤ 1/8
  positive_score : 0 < data.reference.score 1
  rigid_after_seed : 0 < k → G26ReferenceRigid data.reference

theorem G26PositiveReference.full_piece_eq {k : ℕ} (r : G26PositiveReference k) :
    r.data.motion.piece full [] = r.cap := by
  ext x
  rw [r.data.motion.mem_piece_iff,r.data.prototype_eq,ResetMotion.physicalWidth,
    ResetMotion.siteWidth_nil,r.full_amplitude]
  simp only [one_mul,zero_lt_one,true_and,one_smul]
  change (∃ y ∈ r.cap, y = x) ↔ x ∈ r.cap
  exact ⟨fun ⟨y,hy,he⟩ ↦ he ▸ hy, fun h ↦ ⟨x,h,rfl⟩⟩

theorem G26PositiveReference.full_piece_thin {k : ℕ} (r : G26PositiveReference k) :
    r.data.motion.piece full [] ⊆ resetDoublePyramid (sweepUnitBase (k+2)) r.thinness :=
  r.full_piece_eq.symm ▸ r.cap_inside

theorem G26PositiveReference.full_frozen_affine {k : ℕ} (r : G26PositiveReference k) :
    FiniteAffineSet (r.data.motion.base ∪ r.data.motion.piece full []) := by
  rw [r.full_piece_eq,r.data.base_eq]
  exact (FiniteAffineSet.upper _).union r.affine

/-- The same construction provides native records for each marked predecessor. -/
abbrev G26NativeForwardRecords : Prop :=
  ∀ {k : ℕ} (r : G26PositiveReference k), G26NativeRecordConstructor r.data r.thin_enough

theorem G26PositiveReference.exists_next
    (records : G26NativeForwardRecords) {k : ℕ} (r : G26PositiveReference k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s : G26PositiveReference (k+1), r.data.reference.score 1 - ε < s.data.reference.score 1 := by
  obtain ⟨R,N,hScore⟩ := exists_g26_actual_successor_family_of_native_records
    r.data r.thin_enough r.affine r.positive_score (records r) hε
  obtain ⟨m₀,hRigid⟩ := R.eventually_native_world_no_local_translation N
  obtain ⟨m,⟨hPos,hRaise,_,hAffine⟩,hm⟩ := (hScore.and (eventually_ge_atTop m₀)).exists
  let s := (N.native m).data
  have hClock : s.motion.contraction ≤ 1/8 := by
    change (N.native m).data.motion.contraction ≤ 1/8
    rw [(N.native m).contraction_eq]
    change ((8:ℝ)⁻¹)^(R.q+m) ≤ 1/8
    have hq := R.q_pos
    simpa only [pow_one,one_div] using pow_le_pow_of_le_one (by norm_num : 0 ≤ (8:ℝ)⁻¹)
      (by norm_num) (show 1 ≤ R.q+m by omega)
  have hInside : g26CenteredCap ((R.frozen m).withG26Witness (g26OctadicPitch R.q) (R.w/4)) R.B ⊆
      resetDoublePyramid (sweepUnitBase (k+3)) R.η :=
    inter_subset_right.trans (resetDoublePyramid_mono_aperture _ R.B_lt_eta.le)
  exact ⟨⟨R.η, _, N.pole m, s, R.eta_le_eighth, s.prototype_eq ▸ hAffine, hInside,
    (N.native m).full_amplitude_eq, hClock, hPos,
    fun _ ↦ hRigid m hm⟩,hRaise⟩

/-- Choose each positive unattenuated successor by the admissible loss and
use the original vertical coordinate when adding a zero section. -/
def G26PositiveReference.forwardRule (seed : G26PositiveReference 0)
    (records : G26NativeForwardRecords) : MarkedPhysicalRule :=
  MarkedPhysicalRule.ofLastVerticalExists G26PositiveReference (fun r ↦ r.data.reference)
    seed seed.positive_score (by
      intro k r ε hε
      exact (r.exists_next records hε).imp fun _ h ↦ h.le)

/-- The unattenuated marks follow the single physical successor rule.
Each bounded output uses the selected positive attenuation of its mark. -/
theorem g26_marked_forward (seed : G26PositiveReference 0)
    (records : G26NativeForwardRecords) :
    let R := seed.forwardRule records
    ∃ (q : ℚ) (r : (k : ℕ) → G26PositiveReference k) (a : ℕ → ℝ)
      (s : (k : ℕ) → OutwardBoxState k),
      0 < q ∧ r 0 = seed ∧
      (∀ k, a k ∈ Ioc (0:ℝ) 1 ∧ (s k).score = (R.family (r k)).score (a k)) ∧
      (∀ k, (s k).score = (target q k : ℝ)) ∧
      (∀ k, reserve q k ≤ (R.family (r k)).score 1) ∧
      (∀ k, r (k+1) = R.raise (r k) (loss q k)) ∧
      (∀ k, (s (k+1)).pole = euclideanZero (s k).pole) ∧
      (∀ k, euclideanZero ⁻¹' (s (k+1)).domain = (s k).domain) ∧
      (∀ k, G26ReferenceRigid (r (k+1)).data.reference) ∧
      (∀ k, 0 < (s k).score) ∧ StrictMono (fun k ↦ (s k).score) := by
  let R := seed.forwardRule records
  obtain ⟨q,r,a,s,hq,hSeed,hScore,hTarget,hRes,hRaise,hPole,hSection,hPos,hStrict⟩ :=
    R.marked_physical_forward
  change ∃ (q : ℚ) (r : (k : ℕ) → R.Ref k) (a : ℕ → ℝ)
      (s : (k : ℕ) → OutwardBoxState k), _
  refine ⟨q,r,a,s,hq,hSeed,?_,hTarget,hRes,hRaise,hPole,hSection,
    fun k ↦ (r (k+1)).rigid_after_seed (Nat.zero_lt_succ k),hPos,hStrict⟩
  intro k
  have hNonzero : a k ≠ 0 := by
    intro h
    have hz := (hScore k).2
    rw [h] at hz
    exact (hPos k).ne' (hz.trans (R.family (r k)).score_zero)
  exact ⟨⟨lt_of_le_of_ne (hScore k).1.1 hNonzero.symm,(hScore k).1.2⟩,(hScore k).2⟩

/-- Apply the exact Brownian section theorem to the literal G26 marked rule.
The inputs are the positive physical seed and its native recording construction. -/
theorem g26_brownian_physical_forward (seed : G26PositiveReference 0)
    (records : G26NativeForwardRecords) :
    ∃ (D : (k : ℕ) → Set (Space k)) (p : (k : ℕ) → Space k),
      (∀ k, IsOpen (D k) ∧ IsConnected (D k) ∧ Bornology.IsBounded (D k) ∧ p k ∈ D k) ∧
      (∀ k, euclideanZero ⁻¹' D (k+1) = D k) ∧
      (∀ k, IsProbabilityMeasure (harmonicMeasure (D k) (p k)) ∧
        harmonicMeasure (D k) (p k) (frontier (D k))ᶜ = 0) ∧
      (∀ k, 0 < wolff (D k) (p k)) ∧ StrictMono (fun k ↦ wolff (D k) (p k)) :=
  (seed.forwardRule records).brownian_physical_forward

/-- The active reference is rigid at every positive attenuation at
every dimension, including the initial seed. The ordinary exit laws and
the exact sections are those of the same recursively selected states. -/
theorem g26_witnessed_brownian_forward (seed : G26PositiveReference 0)
    (hSeedRigid : G26ReferenceRigid seed.data.reference) (records : G26NativeForwardRecords) :
    let R := seed.forwardRule records
    ∃ (q : ℚ) (r : (k : ℕ) → G26PositiveReference k) (a : ℕ → ℝ)
      (s : (k : ℕ) → OutwardBoxState k),
      0 < q ∧ r 0 = seed ∧
      (∀ k, a k ∈ Ioc (0:ℝ) 1 ∧ (s k).score = (R.family (r k)).score (a k)) ∧
      (∀ k, (s k).score = (target q k : ℝ)) ∧
      (∀ k, r (k+1) = R.raise (r k) (loss q k)) ∧
      (∀ k, G26ReferenceRigid (r k).data.reference) ∧
      (∀ k, IsOpen (s k).domain ∧ IsConnected (s k).domain ∧
        Bornology.IsBounded (s k).domain ∧ (s k).pole ∈ (s k).domain) ∧
      (∀ k, (s (k+1)).pole = euclideanZero (s k).pole) ∧
      (∀ k, euclideanZero ⁻¹' (s (k+1)).domain = (s k).domain) ∧
      (∀ k, IsProbabilityMeasure (harmonicMeasure (s k).domain (s k).pole) ∧
        harmonicMeasure (s k).domain (s k).pole (frontier (s k).domain)ᶜ = 0) ∧
      (∀ k, 0 < (s k).score) ∧ StrictMono (fun k ↦ (s k).score) := by
  obtain ⟨q,r,a,s,hq,hSeed,hScore,hTarget,_,hRaise,hPole,hSection,hRigid,hPos,hStrict⟩ :=
    g26_marked_forward seed records
  refine ⟨q,r,a,s,hq,hSeed,hScore,hTarget,hRaise,?_,?_,hPole,hSection,?_,hPos,hStrict⟩
  · intro k
    cases k with
    | zero =>
      exact (congrArg (fun u : G26PositiveReference 0 ↦ G26ReferenceRigid u.data.reference) hSeed).mpr hSeedRigid
    | succ k => exact hRigid k
  · intro k
    obtain ⟨hOpen,hConn,hBound⟩ := (s k).open_connected_bounded
    exact ⟨hOpen,hConn,hBound,(s k).pole_domain⟩
  · intro k
    obtain ⟨hOpen,_,hBound⟩ := (s k).open_connected_bounded
    exact ⟨harmonicMeasure_isProbabilityMeasure (by omega) _ hOpen hBound,
      harmonicMeasure_frontier_compl hOpen (s k).pole_domain⟩

end

end ABG5
