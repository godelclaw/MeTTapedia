import MettapediaFourColor.LocalPortWidenSplit
import MettapediaFourColor.LocalPortWidenFreedom

/-!
# A hidden exchange can release two old vertices in the next round
-/
namespace FourColor.Augment.Local.Port.Vertex.Widen
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
open Wheel.Parallel.Ternary.ThreeFives.Diameter
open Chamber.Layer Cube Binary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {r : W → Ink}
  {V U : Type} {K : SimpleGraph V} {J : SimpleGraph U}
  {X Y Z : W → F2} {a b c : Ink} {n : ℕ}

namespace Panel

abbrev base : SimpleGraph (Fin 3) := ⊤
def wall (v : Fin 3) : Bool := decide (v = 2)
def face (_ : Unit) : Face base wall :=
  ⟨0,1,2,by decide,by decide,by decide,by decide,by decide⟩
abbrev Piece := Site base wall Unit
abbrev mesh := widened face

def initial (i : Fin 3) := ink i.val
def start := (cut face).paint initial

/-- Only the two near-centre stubs and ring sites 3,4 move. -/
def hidden : Piece → Ink
  | .inl x => initial x
  | .inr (.inl e) => if e.1.1 = 2 then initial e.1.2 + ink 1 else initial e.1.2
  | .inr (.inr (_,some i)) => ink (![3,0,3,1,0,3,1] i)
  | .inr (.inr (_,none)) => ink 2

/-- Move corner 0 and its new neighbour on the stretched spoke. -/
def exit (x : Piece) : Ink :=
  match x with
  | .inl i => if i = 0 then ink 2 else initial i
  | .inr (.inl e) => if e.1.1 = 0 then ink 0 else hidden x
  | _ => hidden x

private theorem tested (p : Piece → Ink)
    (same : ∀ i j, i ≠ j → wall i = wall j → p (.inl i) ≠ p (.inl j))
    (cross : ∀ (i j) (e : base.Adj i j) (d : wall i ≠ wall j),
      p (.inl i) ≠ p (tip e d) ∧ p (tip e d) ≠ p (tip e.symm d.symm))
    (row : ∀ i, p (ring () i) ≠ p (rim (face ()) i) ∧
      p (ring () i) ≠ p (rim (face ()) (i + 1)) ∧ p (ring () i) ≠ p (ring () (i + 1)) ∧
      p (ring () i) ≠ p (hub ())) : Vertex.Proper mesh p := by
  have one {i j} (s : Side face i j) : p i ≠ p j := by
    cases s with
    | old e d => exact same _ _ e.ne d
    | start e d => exact (cross _ _ e d).1
    | centre_edge e d => exact (cross _ _ e d).2
    | left _ i => exact (row i).1
    | right _ i => exact (row i).2.1
    | across _ i => exact (row i).2.2.1
    | radial _ i => exact (row i).2.2.2
  exact fun _ _ e => e.elim one fun f => (one f).symm

theorem initial_ok : Vertex.Proper base initial := by
  unfold Vertex.Proper
  decide +kernel

private theorem sites (P : Piece → Prop)
    (old : ∀ i, P (.inl i))
    (mid : ∀ i j (e : base.Adj i j) (d : wall i ≠ wall j), P (tip e d))
    (fresh : ∀ i, P (.inr (.inr ((), i)))) : ∀ i, P i := by
  rintro (i | ⟨⟨i,j⟩,e,d⟩ | ⟨⟨⟩,i⟩)
  · exact old i
  · exact mid i j e d
  · exact fresh i

theorem change : Phase mesh start hidden (ink 1) ∧ Phase mesh hidden exit (ink 2) := by
  constructor
  · refine ⟨by decide, tested hidden ?_ ?_ ?_, sites _ ?_ ?_ ?_⟩ <;> decide +kernel
  · refine ⟨by decide, tested exit ?_ ?_ ?_, sites _ ?_ ?_ ?_⟩ <;> decide +kernel

theorem collision :
    Vertex.Proper mesh start ∧ hidden ∘ Sum.inl = initial ∧
    Rounds mesh 2 start exit ∧ Vertex.Route mesh start exit ∧
    exit (.inl 0) = exit (.inl 2) ∧ ¬Vertex.Proper base (exit ∘ Sum.inl) := by
  have ok := (cut face).proper.mpr initial_ok
  have e : Rounds mesh 2 start exit :=
    ⟨_,_,change.1,_,_,change.2,rfl⟩
  exact ⟨ok,rfl,e,e.route ok,rfl,fun c => c (i := (0 : Fin 3)) (j := 2) (by decide) rfl⟩

end Panel

end
end FourColor.Augment.Local.Port.Vertex.Widen
