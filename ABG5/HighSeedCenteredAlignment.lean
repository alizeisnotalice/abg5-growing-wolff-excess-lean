module

public import ABG5.HighSeedG26Seed
public import ABG5.G26IndexedSweptRoot

@[expose] public section

namespace ABG5

open Harmonic Metric Set

noncomputable section

/-- Reindexing the exact first-letter similarities preserves every
recursive physical piece and hence the full reset domain. -/
theorem ResetMotion.fluid_eq_of_labelEquiv {n : ℕ} {X Y I J : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (G : ResetMotion n X I) (R : ResetMotion n Y J) (t : X) (u : Y) (e : I ≃ J)
    (hBase : G.base = R.base) (hProto : G.prototype = R.prototype)
    (hAmp : G.amplitude t = R.amplitude u)
    (hSide : ∀ i, G.ratio t i = R.ratio u (e i))
    (hPlace : ∀ i z, G.wordMap t [i] z = R.wordMap u [e i] z) :
    G.fluid t = R.fluid u := by
  have hWord (w : List I) (z : Ambient n) :
      G.wordMap t w z = R.wordMap u (w.map e) z := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      change G.wordMap t ([i]++w) z = R.wordMap u ([e i]++w.map e) z
      rw [G.wordMap_append,R.wordMap_append,ih,hPlace]
  have hWidth (w : List I) : G.siteWidth t w = R.siteWidth u (w.map e) := by
    induction w with
    | nil => rfl
    | cons i w ih => simp only [List.map_cons,G.siteWidth_cons,R.siteWidth_cons,hSide,ih]
  have hPiece (w : List I) : G.piece t w = R.piece u (w.map e) := by
    ext x
    rw [G.mem_piece_iff,R.mem_piece_iff,ResetMotion.physicalWidth,ResetMotion.physicalWidth,
      hWidth,hAmp,hProto]
    simp only [hWord]
  rw [G.fluid_eq_motionDomain,R.fluid_eq_motionDomain]
  change G.base ∪ (⋃ w, G.piece t w) = R.base ∪ (⋃ w, R.piece u w)
  rw [hBase]
  congr 1
  ext x
  constructor
  · intro hx
    obtain ⟨w,hw⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨w.map e,hPiece w ▸ hw⟩
  · intro hx
    obtain ⟨w,hw⟩ := mem_iUnion.mp hx
    have hMap : (w.map e.symm).map e = w := by simp [List.map_map,Function.comp_def]
    refine mem_iUnion.mpr ⟨w.map e.symm,?_⟩
    rwa [hPiece,hMap]

namespace HighSeedReference

/-- The literal horizontal translation to the world cube preserves the
wall distance used in the octadic site clearance. -/
theorem initialSeed_worldWall (x : Ambient 3) :
    resetWall (frameUnitOpenCube 2) (attenuationUnitCenter 2+x) =
      resetWall (sweepUnitBase 2) x := by
  let c : Ambient 2 := WithLp.toLp 2 (fun _ : Fin 2 => (1/2:ℝ))
  let e := IsometryEquiv.addLeft c
  have hBase : frameUnitOpenCube 2 = e '' sweepUnitBase 2 := by
    ext y
    obtain ⟨v,rfl⟩ := e.surjective y
    rw [e.injective.mem_set_image]
    change (∀ i : Fin 2, 0 < (c+v) i ∧ (c+v) i < 1) ↔ ∀ i : Fin 2, |v i| < 1/2
    simp only [PiLp.add_apply,c,abs_lt]
    constructor <;> intro h i <;> obtain ⟨h₁,h₂⟩ := h i <;> constructor <;> linarith
  have hComp : (frameUnitOpenCube 2)ᶜ = e '' (sweepUnitBase 2)ᶜ := by
    rw [hBase]
    ext y
    obtain ⟨z,rfl⟩ := e.surjective y
    simp only [mem_compl_iff,e.injective.mem_set_image]
  have hDrop : dropLast (attenuationUnitCenter 2+x) = e (dropLast x) := by
    apply WithLp.ofLp_injective 2
    funext j
    simp [attenuationUnitCenter,resetFrameBasePoint,dropLast,c,e,PiLp.add_apply]
  rw [resetWall,resetWall,hComp,hDrop,Metric.infDist_image e.isometry]

/-- Move the maximal chart to the world box without changing the
relative chart, octadic coordinates, or orientation. -/
def initialSeed_worldChart (c : TiltedTerminalChart 2) : TiltedTerminalChart 2 where
  pose := c.pose.trans (IsometryEquiv.addLeft (attenuationUnitCenter 2))
  patch := c.patch
  isOpen_patch := c.isOpen_patch
  patch_compl_nonempty := c.patch_compl_nonempty

/-- The same pairs of level and integer address are maximal admissible
sites before and after transporting the marked root to the world box. -/
def initialSeed_worldSiteEquiv {C : Type} (chart : C → TiltedTerminalChart 2)
    (A : ℝ) (level : ℕ) :
    TiltedTerminalSite chart (sweepUnitBase 2) (IsometryEquiv.refl _) A level ≃
      G26TerminalSites (fun i => initialSeed_worldChart (chart i)) A level :=
  Equiv.subtypeEquivRight fun w => by
    have h : resetOctadicClearance (chart w.1).patchᶜ (sweepUnitBase 2) (chart w.1).pose
        (IsometryEquiv.refl _) =
        resetOctadicClearance (initialSeed_worldChart (chart w.1)).patchᶜ
          (frameUnitOpenCube 2) (initialSeed_worldChart (chart w.1)).pose (IsometryEquiv.refl _) := by
      funext v
      change min (infDist v (chart w.1).patchᶜ) (resetWall (sweepUnitBase 2) ((chart w.1).pose (resetFrameBasePoint v))) =
        min (infDist v (chart w.1).patchᶜ)
          (resetWall (frameUnitOpenCube 2) (attenuationUnitCenter 2+(chart w.1).pose (resetFrameBasePoint v)))
      rw [initialSeed_worldWall]
    change ResetOctadicMaximal _ A level w.2.1 w.2.2 ↔ ResetOctadicMaximal _ A level w.2.1 w.2.2
    rw [h]

theorem initialSeed_worldSite_width {C : Type} (chart : C → TiltedTerminalChart 2)
    (A : ℝ) (level : ℕ)
    (s : TiltedTerminalSite chart (sweepUnitBase 2) (IsometryEquiv.refl _) A level) :
    (initialSeed_worldSiteEquiv chart A level s).width = s.width := rfl

theorem initialSeed_worldSite_pose {C : Type} (chart : C → TiltedTerminalChart 2)
    (A : ℝ) (level : ℕ)
    (s : TiltedTerminalSite chart (sweepUnitBase 2) (IsometryEquiv.refl _) A level) (z : Ambient 3) :
    (initialSeed_worldSiteEquiv chart A level s).centeredPose z =
      attenuationUnitCenter 2+s.centeredPose z := rfl

theorem initialSeed_worldSite_support {C : Type} (chart : C → TiltedTerminalChart 2)
    (A : ℝ) (level : ℕ)
    (s : TiltedTerminalSite chart (sweepUnitBase 2) (IsometryEquiv.refl _) A level) (b : ℝ) :
    (initialSeed_worldSiteEquiv chart A level s).support b =
      (IsometryEquiv.addLeft (attenuationUnitCenter 2)) '' s.support b := by
  rw [TiltedTerminalSite.support,TiltedTerminalSite.support,image_image]
  rfl

/-- The centered motion at amplitude one agrees with the positive seed
whenever its supplied world charts identify the literal local similarities.
The native chart poses and scale are the data needed for that comparison. -/
theorem G26PositiveInitialSeed.centeredFull_eq_of_letter_geometry
    {t : Ambient 2 → ℝ} {B : ABG4.PhysicalMixedLayout.GeneratorBounds t}
    (s : G26PositiveInitialSeed B)
    {F : Set (Ambient 3)} {p : Ambient 3} {C : Type} {charts : C → TiltedTerminalChart 2}
    (r : G26LiteralChartReferenceData 0 s.η (g26CenteredCap F s.root.capWidth) p charts s.A
      s.b (s.q+s.depth) s.K s.M s.τ)
    (hProto : s.root.motion.prototype = g26CenteredCap F s.root.capWidth)
    (e : (TiltedTerminalSite s.root.chart (sweepUnitBase 2) (IsometryEquiv.refl _) s.A (s.q+s.depth))
      ≃ G26TerminalSites charts s.A (s.q+s.depth))
    (hSide : ∀ i, i.width = (e i).width)
    (hPlace : ∀ i z, s.root.motion.wordMap () [i] z =
      r.data.fullActiveMotion.wordMap () [r.terminalFullEquiv (e i)] z) :
    s.root.motion.fluid () = r.data.motion.fluid (⟨1, by simp⟩ : Icc (0:ℝ) 1) := by
  rw [← r.data.fullActiveMotion_fluid]
  apply s.root.motion.fluid_eq_of_labelEquiv r.data.fullActiveMotion () ()
    (e.trans r.terminalFullEquiv)
  · exact s.root.layout.base_eq.trans r.data.base_eq.symm
  · exact hProto.trans r.data.prototype_eq.symm
  · exact s.root.amplitude.trans r.full_amplitude_eq.symm
  · intro i
    have hg : s.root.motion.ratio () i = i.width := by
      simpa only [ResetMotion.siteWidth_cons,ResetMotion.siteWidth_nil,mul_one] using (s.root.literal i).1
    have hr : r.data.fullActiveMotion.ratio () (r.terminalFullEquiv (e i)) = (e i).width := by
      simpa only [Equiv.symm_apply_apply,TiltedTerminalSite.width] using
        r.terminalFullEquiv_ratio (r.terminalFullEquiv (e i))
    exact hg.trans ((hSide i).trans hr.symm)
  · exact hPlace

/-- Translating the seed's own panels preserves every active first
letter at the centered reference's full amplitude. -/
theorem G26PositiveInitialSeed.centeredFull_eq
    {t : Ambient 2 → ℝ} {B : ABG4.PhysicalMixedLayout.GeneratorBounds t}
    (s : G26PositiveInitialSeed B) {p : Ambient 3}
    (r : G26LiteralChartReferenceData 0 s.η
      (g26CenteredCap
        (initialArray B (resetOctadicSide_pos s.q) (tunableCollarWitness s.collar s.radius)
          s.signs s.flips s.depth) s.root.capWidth) p
      (fun i => initialSeed_worldChart (s.root.chart i)) s.A s.b (s.q+s.depth) s.K s.M s.τ) :
    s.root.motion.fluid () = r.data.motion.fluid (⟨1, by simp⟩ : Icc (0:ℝ) 1) := by
  let e := initialSeed_worldSiteEquiv s.root.chart s.A (s.q+s.depth)
  refine s.centeredFull_eq_of_letter_geometry r s.root.prototype_eq e
    (fun i => (initialSeed_worldSite_width _ _ _ i).symm) ?_
  intro i z
  let j := e i
  let o := attenuationUnitCenter 2
  have hWorld : r.data.fullActiveMotion.wordMap () [r.terminalFullEquiv j] z =
      (j.centralCenter-o)+j.width • j.centralTurn z := by
    exact r.terminal_wordMap_full j z
  have hJ : j.centeredPose (j.width • z) = j.centralCenter+j.width • j.centralTurn z :=
    by
      simpa only [TiltedTerminalSite.centeredPose,resetOctadicCenteredPose_apply,
        TiltedTerminalSite.centralCenter,TiltedTerminalSite.width,TiltedTerminalSite.centralTurn,
        terminalSiteCenter,resetOctadicCenter] using
        terminalSitePlacement_eq_affine (initialSeed_worldChart (s.root.chart j.1.1)).pose j.1.2.1 j.1.2.2 z
  have hSeed : s.root.motion.wordMap () [i] z = i.centeredPose (i.width • z) := by
    have h := s.root.motion.placedWordPose_smul () s.root.marked.ratio_pos [i] z
    rw [(s.root.literal i).1,(s.root.literal i).2,ResetMotion.placedWord,
      s.root.motion.wordSimilarity_apply] at h
    exact h.symm
  have hWidth : j.width = i.width := initialSeed_worldSite_width _ _ _ i
  have hPose : j.centeredPose (j.width • z) = o+i.centeredPose (i.width • z) := by
    rw [hWidth]
    exact initialSeed_worldSite_pose _ _ _ i _
  change s.root.motion.wordMap () [i] z = r.data.fullActiveMotion.wordMap () [r.terminalFullEquiv j] z
  rw [hWorld,hSeed,sub_add_eq_add_sub,← hJ,hPose,add_comm o,add_sub_cancel_right]

/-- An installed centered continuation on the translated seed atlas has
the same positive endpoint score as the constructed actual seed. -/
theorem G26PositiveInitialSeed.centered_reference_score
    {t : Ambient 2 → ℝ} {B : ABG4.PhysicalMixedLayout.GeneratorBounds t}
    (s : G26PositiveInitialSeed B)
    (r : G26LiteralChartReferenceData 0 s.η
      (g26CenteredCap
        (initialArray B (resetOctadicSide_pos s.q) (tunableCollarWitness s.collar s.radius)
          s.signs s.flips s.depth) s.root.capWidth)
      (horizontalTranslate (centeredAttenuationMidpoint 2) s.pole)
      (fun i => initialSeed_worldChart (s.root.chart i)) s.A s.b (s.q+s.depth) s.K s.M s.τ) :
    r.data.reference.score 1 = wolff (s.root.motion.fluid ()) s.pole := by
  let one : Icc (0:ℝ) 1 := ⟨1,by simp⟩
  have hWorld : r.data.reference.domain 1 = r.data.motion.centeredWorldDomain one :=
    r.data.world_domain one
  rw [OutwardReference.score,r.data.pole_eq,hWorld,ResetMotion.centeredWorldDomain,
    ← s.centeredFull_eq r]
  exact wolff_horizontalTranslate (k := 0) _ (s.root.motion.open_fluid ()) s.pole

end HighSeedReference
end
end ABG5
