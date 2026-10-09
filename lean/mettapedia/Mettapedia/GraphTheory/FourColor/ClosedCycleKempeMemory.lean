import Mettapedia.GraphTheory.FourColor.GoertzelV24PortTangleCommonKempeWeb
import Mettapedia.GraphTheory.FourColor.PrismRungCoordinates
import Mathlib.Data.Fin.VecNotation

/-! # Closed component switches can change subsequent seam connectivity

The literal cube has two alternating red/blue rim cycles and four purple
rungs. Switching the top rim is one closed component switch. All four rung
colours remain unchanged, but two rungs which were in different blue/purple
components become connected. Thus even the complete joint rung word does
not determine the next component observation. Repair histories must retain
the actual exterior colouring or equivalent information about its evolution.

This is an obstruction to discarding closed switches or using only current
boundary letters as a dynamic state. It is not an obstruction to compatible
recolouring or to compositional colouring proofs.
-/

namespace Mettapedia.GraphTheory.FourColor.ClosedCycleKempeMemory

open scoped Matrix
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb
open GoertzelV24HexagonPairingTargetAwareBoundary

abbrev Vertex := Fin 8
abbrev Edge := Fin 12
abbrev Interior := Edge × Bool
abbrev Dart := Interior ⊕ Empty

def start : Edge → Vertex := ![0,1,2,3,4,5,6,7,0,1,2,3]
def finish : Edge → Vertex := ![1,2,3,0,5,6,7,4,7,6,5,4]

def vertex : Dart → Vertex
  | .inl (e,b) => if b then finish e else start e
  | .inr p => nomatch p

def flip (d : Interior) : Interior := (d.1,!d.2)

def cube : PortTangle Vertex Interior Empty where
  vert := vertex
  alpha := flip
  alpha_involutive := by rintro ⟨e,b⟩; cases b <;> rfl
  alpha_fixfree := by rintro ⟨e,b⟩; cases b <;> simp [flip]
  no_self_loops := by decide +kernel

/-- The same directed incidences as the existing four-sided prism source. -/
def reading (d : Interior) : PrismRungCoordinates.Dart 3 :=
  (vertex (.inl d), if d.1.val < 8 then (if d.2 then 0 else 1) else 2)

theorem reading_bijective : Function.Bijective reading := by decide +kernel

theorem reading_vertex (d : Interior) :
    (PrismRungCoordinates.source 3).vertOf (reading d) = cube.vert (.inl d) := rfl

theorem reading_alpha : ∀ d,
    (PrismRungCoordinates.source 3).alpha (reading d) = reading (cube.alpha d) := by
  decide +kernel

def beforeEdges : Edge → Color :=
  ![red,blue,red,blue,red,blue,red,blue,purple,purple,purple,purple]

def afterEdges : Edge → Color :=
  ![blue,red,blue,red,red,blue,red,blue,purple,purple,purple,purple]

def field (f : Edge → Color) : Coloring cube where
  color := Sum.elim (fun d => f d.1) Empty.elim
  invariant := fun _ => rfl

abbrev before := field beforeEdges
abbrev after := field afterEdges

theorem before_proper : IsProper before := by
  unfold IsProper
  decide +kernel

theorem after_proper : IsProper after := by
  unfold IsProper
  decide +kernel

def selected : Dart → Prop
  | .inl (e,_) => e.val < 4
  | .inr p => nomatch p

instance selectedDecidable : DecidablePred selected
  | .inl (e,_) => inferInstanceAs (Decidable (e.val < 4))
  | .inr p => nomatch p

theorem selected_region : KempeRegion cube before .redBlue selected := by
  constructor
  · unfold pairActiveDart pairActiveColor Color.twoColor
    decide +kernel
  · decide +kernel
  · unfold pairActiveDart pairActiveColor Color.twoColor
    decide +kernel

private theorem chain_connected (c : Coloring cube) (pair : TaitColorPair)
    {n : Nat} (walk : Fin (n+1) → Dart)
    (steps : ∀ i : Fin n, KempeStep cube c pair (walk i.castSucc) (walk i.succ))
    (i : Fin (n+1)) : KempeConnected cube c pair (walk 0) (walk i) := by
  induction i using Fin.induction with
  | zero => exact Relation.EqvGen.refl _
  | succ i ih => exact Relation.EqvGen.trans _ _ _ ih (.rel _ _ (steps i))

def topWalk : Fin 8 → Dart :=
  ![.inl (0,false),.inl (0,true),.inl (1,false),.inl (1,true),
    .inl (2,false),.inl (2,true),.inl (3,false),.inl (3,true)]

theorem top_steps : ∀ i : Fin 7,
    KempeStep cube before .redBlue (topWalk i.castSucc) (topWalk i.succ) := by
  unfold KempeStep pairActiveDart pairActiveColor Color.twoColor
  decide +kernel

private theorem selected_step : ∀ d e,
    KempeStep cube before .redBlue d e → (selected d ↔ selected e) := by
  unfold KempeStep pairActiveDart pairActiveColor Color.twoColor
  decide +kernel

private theorem selected_connected {d e : Dart}
    (h : KempeConnected cube before .redBlue d e) : selected d ↔ selected e := by
  induction h with
  | rel d e hs => exact selected_step d e hs
  | refl => exact Iff.rfl
  | symm d e _ ih => exact ih.symm
  | trans d e f _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The selected rim is exactly one actual component, not an arbitrary mask. -/
theorem top_component (d : Dart) :
    selected d ↔ KempeConnected cube before .redBlue (topWalk 0) d := by
  constructor
  · intro h
    have cover : ∀ d, selected d → ∃ i : Fin 8, topWalk i = d := by
      decide +kernel
    obtain ⟨i,rfl⟩ := cover d h
    exact chain_connected before .redBlue topWalk top_steps i
  · intro h
    exact (selected_connected h).mp (by decide)

noncomputable section

theorem physical_switch :
    after = switchRegion cube before .redBlue selected selected_region := by
  apply Coloring.ext'
  funext d
  change after.color d =
    if selected d then Color.swap red blue (before.color d) else before.color d
  revert d
  decide +kernel

end

/-- Four cut-edge observations, each retaining its original rung identity. -/
def rung (i : Fin 4) : Dart := .inl (⟨8+i.val,by omega⟩,false)

def jointWord (c : Coloring cube) : Fin 4 → Color := fun i => c.color (rung i)

theorem rungs_not_selected : ∀ i : Fin 4, ¬ selected (rung i) := by decide +kernel

theorem same_joint_word : jointWord before = jointWord after := by
  funext i
  revert i
  decide +kernel

def beforeComponentKey : Dart → Bool
  | .inl (e,_) => [1,5,9,10].contains e.val
  | .inr p => nomatch p

private theorem key_step : ∀ d e,
    KempeStep cube before .bluePurple d e → beforeComponentKey d = beforeComponentKey e := by
  unfold KempeStep pairActiveDart pairActiveColor Color.twoColor
  decide +kernel

theorem key_of_connected {d e : Dart}
    (h : KempeConnected cube before .bluePurple d e) :
    beforeComponentKey d = beforeComponentKey e := by
  induction h with
  | rel d e hs => exact key_step d e hs
  | refl => rfl
  | symm d e _ ih => exact ih.symm
  | trans d e f _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem before_disconnected :
    ¬ KempeConnected cube before .bluePurple (rung 0) (rung 1) := by
  intro h
  have bad := key_of_connected h
  change false = true at bad
  cases bad

def newWalk : Fin 4 → Dart :=
  ![rung 0,.inl (0,false),.inl (0,true),rung 1]

theorem new_steps : ∀ i : Fin 3,
    KempeStep cube after .bluePurple (newWalk i.castSucc) (newWalk i.succ) := by
  unfold KempeStep pairActiveDart pairActiveColor Color.twoColor
  decide +kernel

theorem after_connected :
    KempeConnected cube after .bluePurple (rung 0) (rung 1) :=
  chain_connected after .bluePurple newWalk new_steps 3

/-- Even the joint word cannot determine this subsequent component query. -/
theorem no_joint_word_component_observer :
    ¬ ∃ observe : (Fin 4 → Color) → Prop, ∀ c : Coloring cube,
      IsProper c → (observe (jointWord c) ↔
        KempeConnected cube c .bluePurple (rung 0) (rung 1)) := by
  rintro ⟨observe,sound⟩
  have old := sound before before_proper
  have new := sound after after_proper
  apply before_disconnected
  apply old.mp
  rw [same_joint_word]
  exact new.mpr after_connected

end Mettapedia.GraphTheory.FourColor.ClosedCycleKempeMemory
