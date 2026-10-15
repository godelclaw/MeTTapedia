import Mettapedia.GraphTheory.FourColor.L0CanonicalObstruction

/-! # A trapped class supplies one smaller-path colouring pattern

The second canonical path reading can be moved to the first using actual
current components and a global palette switch. The terminal pattern still
does not finish the larger rim. It supplies a proper witness for the
smaller path, suitable for inspecting the original source's coloured cycles.
-/

namespace Mettapedia.GraphTheory.FourColor.L0CanonicalSourceField

open Color FullereneL0ColourContract L0RimCoclosure L0CanonicalObstruction
open L0PentagonTrapExtraction L0JunctionPlacement L0AuxiliaryPathTransport
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTangleCutParity
open GoertzelV24PortTanglePhysicalKempeClosure GoertzelV24HexagonPairingTargetAwareBoundary
open GoertzelV24PhysicalKempeNoncrossingClosure PortTangleKempeHistory PortTangleKempeRestriction
open scoped Matrix

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false

def middleWord (stage : Bool) : Word :=
  if stage then ![blue,purple,blue,purple,red,red] else ![blue,red,blue,red,red,red]

def middlePair (stage : Bool) : TaitColorPair := if stage then .bluePurple else .redPurple

def middleMate (stage : Bool) : Fin 6 → Fin 6 :=
  if stage then ![1,0,3,2,4,5] else ![0,3,2,1,5,4]

private def ActiveMiddle (stage : Bool) (m : Fin 6 → Fin 6) : Prop :=
  ∀ p, m p ≠ p ↔ middleWord stage p = (middlePair stage).colors.1 ∨
    middleWord stage p = (middlePair stage).colors.2

private instance (stage : Bool) (m : Fin 6 → Fin 6) : Decidable (ActiveMiddle stage m) := by
  unfold ActiveMiddle
  infer_instance

private instance (m : Fin 6 → Fin 6) : Decidable (IsNoncrossingMatching m) := by
  unfold IsNoncrossingMatching ChordsCross
  infer_instance

private theorem finite_middle_mate : ∀ (stage : Bool) (m : Equiv.Perm (Fin 6)),
    (∀ p, m (m p) = p) → ActiveMiddle stage m → IsNoncrossingMatching m →
      (∀ p, ¬ FinishingTest (rawSwap (middleWord stage) (middlePair stage) {p,m p})) →
        ∀ p, m p = middleMate stage p := by
  decide +kernel

theorem first_profile_extends_path : OldExtension (exteriorWord false) ![purple,blue,red] := by
  decide +kernel

theorem first_profile_not_ready : ¬ Ready (exteriorWord false) := by
  have noTest : ¬ FinishingTest (exteriorWord false) := by decide +kernel
  exact fun ready => noTest ((finishingTest_iff _).mpr ready)

private def flippedFirst : Word := ![purple,blue,blue,purple,red,red]

section Physical
variable {V I : Type} (E : PortTangle V I (Fin 6))
  [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

private theorem middle_mate_forced (cubic : IsCubic E) (c : Coloring E) (proper : IsProper c)
    (stage : Bool) (shape : word c = middleWord stage)
    (noncrossing : IsNoncrossingMatching (physicalMate E cubic c proper (middlePair stage)))
    (trapped : ∀ last, History E c last → ¬ Ready (word last)) :
    physicalMate E cubic c proper (middlePair stage) = middleMate stage := by
  let pair := middlePair stage
  let m := physicalMate E cubic c proper pair
  have inv : Function.Involutive m := physicalMate_involutive E cubic c proper pair
  let permutation : Equiv.Perm (Fin 6) := ⟨m,m,inv,inv⟩
  have active : ActiveMiddle stage m := by
    intro p
    have observed : m p ≠ p ↔ pairActiveDart c pair (.inr p) := by
      constructor
      · intro ne
        by_contra inactive
        exact ne (physicalMate_eq_self_of_inactive E cubic c proper pair p inactive)
      · exact physicalMate_ne_of_active E cubic c proper pair p
    rw [observed]
    change pairActiveColor pair (word c p) ↔ _
    rw [shape]
    simp [pair,pairActiveColor,Color.twoColor]
  have avoid (p : Fin 6) : ¬ FinishingTest (rawSwap (middleWord stage) pair {p,m p}) := by
    intro ready
    have h := trapped (boundarySwitch E c pair {p,m p}) (boundarySwitch_history E c pair {p,m p})
    rw [boundarySwitch_word E cubic c proper pair {p,m p} (paired_closed m inv p),shape] at h
    exact h ((finishingTest_iff _).mp ready)
  exact funext (finite_middle_mate stage permutation inv active noncrossing avoid)

private noncomputable def rootSwitch (cubic : IsCubic E) (c : Coloring E) (proper : IsProper c)
    (pair : TaitColorPair) (p : Fin 6) : Coloring E :=
  boundarySwitch E c pair {p,physicalMate E cubic c proper pair p}

private theorem rootSwitch_history (cubic : IsCubic E) (c : Coloring E) (proper : IsProper c)
    (pair : TaitColorPair) (p : Fin 6) : History E c (rootSwitch E cubic c proper pair p) :=
  boundarySwitch_history E c pair _

private theorem rootSwitch_word (cubic : IsCubic E) (c : Coloring E) (proper : IsProper c)
    (pair : TaitColorPair) (p : Fin 6) :
    word (rootSwitch E cubic c proper pair p) =
      rawSwap (word c) pair {p,physicalMate E cubic c proper pair p} :=
  boundarySwitch_word E cubic c proper pair _
    (paired_closed _ (physicalMate_involutive E cubic c proper pair) p)

/-- The second reading is not a separate geometric case: permanent failure
supplies legal current switches to the first reading in the same class.
The terminal reading is still outside the rim-finishing domain. -/
theorem second_to_first (cubic : IsCubic E) (c : Coloring E) (proper : IsProper c)
    (shape : word c = exteriorWord true)
    (noncrossing : ∀ (d : Coloring E) (hd : IsProper d) pair,
      IsNoncrossingMatching (orderedPhysicalMate (Equiv.refl _) E cubic d hd pair))
    (trapped : ∀ last, History E c last → ¬ Ready (word last)) :
    ∃ d : Coloring E, History E c d ∧ IsProper d ∧ word d = exteriorWord false := by
  have firstMate := physical_mate_forced E cubic c proper true shape .redBlue
    (noncrossing c proper .redBlue) trapped
  let c1 := rootSwitch E cubic c proper .redBlue 1
  have h1 : History E c c1 := rootSwitch_history E cubic c proper .redBlue 1
  have p1 : IsProper c1 := History.isProper E h1 proper
  have w1 : word c1 = middleWord false := by
    rw [rootSwitch_word,shape,firstMate]
    decide +kernel
  have trap1 (last : Coloring E) (next : History E c1 last) : ¬ Ready (word last) :=
    trapped last (History.trans E h1 next)
  have secondMate := middle_mate_forced E cubic c1 p1 false w1
    (noncrossing c1 p1 (middlePair false)) trap1
  change physicalMate E cubic c1 p1 .redPurple = middleMate false at secondMate
  let c2 := rootSwitch E cubic c1 p1 .redPurple 1
  have step2 : History E c1 c2 := rootSwitch_history E cubic c1 p1 .redPurple 1
  have h2 : History E c c2 := History.trans E h1 step2
  have p2 : IsProper c2 := History.isProper E h2 proper
  have w2 : word c2 = middleWord true := by
    rw [rootSwitch_word,w1,secondMate]
    decide +kernel
  have trap2 (last : Coloring E) (next : History E c2 last) : ¬ Ready (word last) :=
    trapped last (History.trans E h2 next)
  have thirdMate := middle_mate_forced E cubic c2 p2 true w2
    (noncrossing c2 p2 (middlePair true)) trap2
  change physicalMate E cubic c2 p2 .bluePurple = middleMate true at thirdMate
  let c3 := rootSwitch E cubic c2 p2 .bluePurple 0
  have step3 : History E c2 c3 := rootSwitch_history E cubic c2 p2 .bluePurple 0
  have h3 : History E c c3 := History.trans E h2 step3
  have p3 : IsProper c3 := History.isProper E h3 proper
  have w3 : word c3 = flippedFirst := by
    rw [rootSwitch_word,w2,thirdMate]
    decide +kernel
  let d := globalSwitch E c3 .bluePurple
  have history : History E c d := History.trans E h3 (globalSwitch_history E c3 .bluePurple)
  refine ⟨d,history,History.isProper E history proper,?_⟩
  funext p
  change (globalSwitch E c3 .bluePurple).color (.inr p) = _
  rw [globalSwitch_color]
  change Color.swap blue purple (word c3 p) = _
  rw [w3]
  fin_cases p <;> decide +kernel

/-- Every hypothetically trapped class supplies a complete reached field
with the first canonical word, an actual smaller-path witness and the three
forced mates. Neither canonical reading is assumed on the input field. -/
theorem trapped_class_supplies_source_field (cubic : IsCubic E)
    (initial : Coloring E) (proper : IsProper initial)
    (noncrossing : ∀ (c : Coloring E) (hc : IsProper c) pair,
      IsNoncrossingMatching (orderedPhysicalMate (Equiv.refl _) E cubic c hc pair))
    (trapped : ∀ last, History E initial last → ¬ Ready (word last)) :
    ∃ c : Coloring E, ∃ currentProper : IsProper c,
      History E initial c ∧ word c = exteriorWord false ∧
      OldExtension (word c) ![purple,blue,red] ∧
      ∀ pair, physicalMate E cubic c currentProper pair = boundaryMate false pair := by
  obtain ⟨joined,joinedProper,history,canonical,kind,wordShape,reading,mates⟩ :=
    trapped_class_supplies_joint_profile E cubic initial proper noncrossing trapped
  let current := exteriorView E joined
  have currentProper : IsProper current := field_proper E joined joinedProper
  have currentTrap (last : Coloring E) (next : History E current last) : ¬ Ready (word last) :=
    trapped last (History.trans E history next)
  have normal : ∃ d : Coloring E, History E current d ∧ IsProper d ∧ word d = exteriorWord false := by
    cases kind
    · exact ⟨current,.nil current,currentProper,wordShape⟩
    · exact second_to_first E cubic current currentProper wordShape noncrossing currentTrap
  obtain ⟨c,tail,cp,shape⟩ := normal
  have reached := History.trans E history tail
  refine ⟨c,cp,reached,shape,?_,?_⟩
  · rw [shape]
    exact first_profile_extends_path
  · intro pair
    exact physical_mate_forced E cubic c cp false shape pair (noncrossing c cp pair)
      (fun last next => trapped last (History.trans E reached next))

/-- Every proper input reaches a genuine rim witness or the single
canonical smaller-path field with all three current mates fixed. The
canonical branch remains a geometric obstruction to resolve. -/
theorem rim_or_source_profile (cubic : IsCubic E)
    (initial : Coloring E) (proper : IsProper initial)
    (noncrossing : ∀ (c : Coloring E) (hc : IsProper c) pair,
      IsNoncrossingMatching (orderedPhysicalMate (Equiv.refl _) E cubic c hc pair)) :
    ∃ c : Coloring E, ∃ currentProper : IsProper c,
      History E initial c ∧
      ((∃ x, NewExtension (word c) x) ∨
        word c = exteriorWord false ∧ OldExtension (word c) ![purple,blue,red] ∧
          ∀ pair, physicalMate E cubic c currentProper pair = boundaryMate false pair) := by
  classical
  by_cases ready : ∃ current, History E initial current ∧ Ready (word current)
  · obtain ⟨current,history,finishing⟩ := ready
    have cp := History.isProper E history proper
    obtain ⟨c,history',currentProper,x,extension⟩ :=
      physical_ready_repair E (Equiv.refl _) cubic current cp finishing (noncrossing current cp)
    exact ⟨c,currentProper,History.trans E history history',Or.inl ⟨x,extension⟩⟩
  · have trapped (last : Coloring E) (history : History E initial last) : ¬ Ready (word last) :=
      fun finishing => ready ⟨last,history,finishing⟩
    obtain ⟨c,cp,history,shape,extension,mates⟩ :=
      trapped_class_supplies_source_field E cubic initial proper noncrossing trapped
    exact ⟨c,cp,history,Or.inr ⟨shape,extension,mates⟩⟩

end Physical

end Mettapedia.GraphTheory.FourColor.L0CanonicalSourceField
