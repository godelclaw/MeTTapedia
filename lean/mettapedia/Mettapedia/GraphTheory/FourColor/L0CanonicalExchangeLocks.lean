import Mettapedia.GraphTheory.FourColor.L0CanonicalSourceField

/-! # All three matchings forced after the two marked source switches

Permanent avoidance constrains the complete intermediate fields, including
the third colour pair. Each branch starts from the same supplied canonical
source field and uses its actual current component. The two branches are
alternative histories; no independent marginal choices are glued together.

The resulting joint constraints are necessary, not sufficient, for a
permanently avoiding class. No geometric contradiction or repair supply is
asserted here.
-/

namespace Mettapedia.GraphTheory.FourColor.L0CanonicalExchangeLocks

open Color FullereneL0ColourContract L0RimCoclosure L0CanonicalObstruction
open L0CanonicalSourceField
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTangleCutParity
open GoertzelV24PortTanglePhysicalKempeClosure GoertzelV24HexagonPairingTargetAwareBoundary
open GoertzelV24PhysicalKempeNoncrossingClosure PortTangleKempeHistory

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false

def markedPair (right : Bool) : TaitColorPair := if right then .bluePurple else .redBlue
def markedPort (right : Bool) : Fin 6 := if right then 2 else 0

def exchangeWord (right : Bool) : Word :=
  if right then ![blue,purple,blue,purple,red,red]
  else ![red,purple,purple,blue,red,blue]

def exchangeMate (right : Bool) (pair : TaitColorPair) : Fin 6 → Fin 6 :=
  match pair with
  | .redBlue => if right then ![5,1,4,3,2,0] else ![5,1,2,4,3,0]
  | .redPurple => if right then ![0,3,2,1,5,4] else ![4,2,1,3,0,5]
  | .bluePurple => if right then ![1,0,3,2,4,5] else ![0,5,3,2,4,1]

private def Active (right : Bool) (pair : TaitColorPair) (m : Fin 6 → Fin 6) : Prop :=
  ∀ p, m p ≠ p ↔ exchangeWord right p = pair.colors.1 ∨
    exchangeWord right p = pair.colors.2

private instance (right : Bool) (pair : TaitColorPair) (m : Fin 6 → Fin 6) :
    Decidable (Active right pair m) := by
  unfold Active
  infer_instance

private instance (m : Fin 6 → Fin 6) : Decidable (IsNoncrossingMatching m) := by
  unfold IsNoncrossingMatching ChordsCross
  infer_instance

private theorem finite_mates : ∀ (right : Bool) (pair : TaitColorPair)
    (m : Equiv.Perm (Fin 6)),
    (∀ p, m (m p) = p) → Active right pair m → IsNoncrossingMatching m →
      (∀ p, ¬ FinishingTest (rawSwap (exchangeWord right) pair {p,m p})) →
        ∀ p, m p = exchangeMate right pair p := by
  decide +kernel

section Physical
variable {V I : Type} (E : PortTangle V I (Fin 6))
  [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

/-- The six actual component switches suffice to force the exchange mate. -/
theorem exchange_mate_forced_of_no_single_switch
    (cubic : IsCubic E) (c : Coloring E) (proper : IsProper c)
    (right : Bool) (shape : word c = exchangeWord right) (pair : TaitColorPair)
    (noncrossing : IsNoncrossingMatching (physicalMate E cubic c proper pair))
    (avoidSwitch : ∀ p, ¬ Ready (word (boundarySwitch E c pair
      {p,physicalMate E cubic c proper pair p}))) :
    physicalMate E cubic c proper pair = exchangeMate right pair := by
  let m := physicalMate E cubic c proper pair
  have inv : Function.Involutive m := physicalMate_involutive E cubic c proper pair
  let permutation : Equiv.Perm (Fin 6) := ⟨m,m,inv,inv⟩
  have active : Active right pair m := by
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
    simp [pairActiveColor,Color.twoColor]
  have avoid (p : Fin 6) : ¬ FinishingTest (rawSwap (exchangeWord right) pair {p,m p}) := by
    intro ready
    have h := avoidSwitch p
    rw [boundarySwitch_word E cubic c proper pair {p,m p} (paired_closed m inv p),shape] at h
    exact h ((finishingTest_iff _).mp ready)
  exact funext (finite_mates right pair permutation inv active noncrossing avoid)

/-- An unlocked actual exchange mate gives a finishing switch at one of
the six ordered ports. -/
theorem exchange_mate_mismatch_ready
    (cubic : IsCubic E) (c : Coloring E) (proper : IsProper c)
    (right : Bool) (shape : word c = exchangeWord right) (pair : TaitColorPair)
    (noncrossing : IsNoncrossingMatching (physicalMate E cubic c proper pair))
    (mismatch : physicalMate E cubic c proper pair ≠ exchangeMate right pair) :
    ∃ p, Ready (word (boundarySwitch E c pair
      {p,physicalMate E cubic c proper pair p})) := by
  by_contra none
  push Not at none
  exact mismatch (exchange_mate_forced_of_no_single_switch E cubic c proper
    right shape pair noncrossing none)

/-- No matching is selected favourably: avoiding every legal continuation
forces the actual matching of each colour pair in this complete field. -/
theorem exchange_mate_forced (cubic : IsCubic E) (c : Coloring E) (proper : IsProper c)
    (right : Bool) (shape : word c = exchangeWord right) (pair : TaitColorPair)
    (noncrossing : IsNoncrossingMatching (physicalMate E cubic c proper pair))
    (trapped : ∀ last, History E c last → ¬ Ready (word last)) :
    physicalMate E cubic c proper pair = exchangeMate right pair :=
  exchange_mate_forced_of_no_single_switch E cubic c proper right shape pair noncrossing
    (fun p => trapped _ (boundarySwitch_history E c pair _))

noncomputable def sourceSwitch (cubic : IsCubic E) (c : Coloring E) (proper : IsProper c)
    (right : Bool) : Coloring E :=
  let pair := markedPair right
  let p := markedPort right
  boundarySwitch E c pair {p,physicalMate E cubic c proper pair p}

theorem source_switch_history (cubic : IsCubic E) (c : Coloring E) (proper : IsProper c)
    (right : Bool) : History E c (sourceSwitch E cubic c proper right) :=
  boundarySwitch_history E c (markedPair right) _

/-- The two branches retain their complete intermediate fields. All
three mates are forced after each branch, including red/purple. -/
theorem source_exchange_locks (cubic : IsCubic E) (c : Coloring E) (proper : IsProper c)
    (shape : word c = exteriorWord false)
    (noncrossing : ∀ (d : Coloring E) (hd : IsProper d) pair,
      IsNoncrossingMatching (orderedPhysicalMate (Equiv.refl _) E cubic d hd pair))
    (trapped : ∀ last, History E c last → ¬ Ready (word last)) (right : Bool) :
    ∃ dp : IsProper (sourceSwitch E cubic c proper right),
      History E c (sourceSwitch E cubic c proper right) ∧
      word (sourceSwitch E cubic c proper right) = exchangeWord right ∧
      ∀ pair, physicalMate E cubic (sourceSwitch E cubic c proper right) dp pair =
        exchangeMate right pair := by
  let pair := markedPair right
  let p := markedPort right
  let m := physicalMate E cubic c proper pair
  have inv : Function.Involutive m := physicalMate_involutive E cubic c proper pair
  have mates := physical_mate_forced E cubic c proper false shape pair
    (noncrossing c proper pair) trapped
  change m = boundaryMate false pair at mates
  have history := source_switch_history E cubic c proper right
  have dp := History.isProper E history proper
  have observed : word (sourceSwitch E cubic c proper right) = exchangeWord right := by
    change word (boundarySwitch E c pair {p,m p}) = _
    rw [boundarySwitch_word E cubic c proper pair {p,m p} (paired_closed m inv p),
      shape,mates]
    cases right <;> decide +kernel
  refine ⟨dp,history,observed,?_⟩
  intro colours
  exact exchange_mate_forced E cubic _ dp right observed colours
    (noncrossing _ dp colours) (fun last tail => trapped last (History.trans E history tail))

/-- A hypothetically avoiding class independently supplies the common
source and both legal branches with all three current mates. No source
pattern, junction or successful switch is assumed on the initial input. -/
theorem trapped_class_supplies_exchange_locks (cubic : IsCubic E)
    (initial : Coloring E) (proper : IsProper initial)
    (noncrossing : ∀ (c : Coloring E) (hc : IsProper c) pair,
      IsNoncrossingMatching (orderedPhysicalMate (Equiv.refl _) E cubic c hc pair))
    (trapped : ∀ last, History E initial last → ¬ Ready (word last)) :
    ∃ c : Coloring E, ∃ cp : IsProper c,
      History E initial c ∧ word c = exteriorWord false ∧
      OldExtension (word c) ![purple,blue,red] ∧
      (∀ pair, physicalMate E cubic c cp pair = boundaryMate false pair) ∧
      ∀ right, ∃ dp : IsProper (sourceSwitch E cubic c cp right),
        History E c (sourceSwitch E cubic c cp right) ∧
        word (sourceSwitch E cubic c cp right) = exchangeWord right ∧
        ∀ pair, physicalMate E cubic (sourceSwitch E cubic c cp right) dp pair =
          exchangeMate right pair := by
  obtain ⟨c,cp,history,shape,extension,mates⟩ :=
    trapped_class_supplies_source_field E cubic initial proper noncrossing trapped
  refine ⟨c,cp,history,shape,extension,mates,?_⟩
  intro right
  exact source_exchange_locks E cubic c cp shape noncrossing
    (fun last tail => trapped last (History.trans E history tail)) right

end Physical

end Mettapedia.GraphTheory.FourColor.L0CanonicalExchangeLocks
