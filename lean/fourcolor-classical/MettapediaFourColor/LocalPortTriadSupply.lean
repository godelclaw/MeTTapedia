import MettapediaFourColor.LocalPortTriadFlow
import MettapediaFourColor.LocalPortBlinkLap

/-!
# The three openings exist in the same class whenever it cannot finish
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Triad
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore
variable {W : Type} {G : SimpleGraph W} {x u v w : W} {p q r : W → Ink} {z : Fin 5 → W}

variable {i : Fin 5} {a b c d : Ink} {o : W → Ink}

def Choice (G : SimpleGraph W) (x : W) (z : Fin 5 → W) (o : W → Ink) (i : Fin 5) (p : W → Ink) :=
  Vertex.Route (holeAt G x) o p ∧ Fits z p i

def Start (G : SimpleGraph W) (x : W) (z : Fin 5 → W) (o : W → Ink) (i : Fin 5) :=
  ∃ p a b c d, Vertex.Route (holeAt G x) o p ∧ Readout p (start z i) a b c d

theorem prepare [Finite W] (ok : Vertex.Proper (holeAt G x) o)
    (s : Start G x z o i) : ∃ p, Choice G x z o i p := by
  obtain ⟨p,a,b,c,d,u,h⟩ := s
  have v : Names (0 : Ink) (1,0) (0,1) (1,1) := by
    constructor <;> decide +kernel
  obtain ⟨r,ha,hb,hc,hd⟩ := permute h.toNames v
  have reach : Vertex.Route (holeAt G x) o (r ∘ p) := by
    clear ha hb hc hd
    induction r using Equiv.Perm.swap_induction_on with
    | one => exact u
    | swap_mul o i j _ ih =>
      exact ih.trans (Port.Dual.swap_route (Vertex.route_proper ok ih) i j)
  have f : Readout (r ∘ p) (start z i) 0 (1,0) (0,1) (1,1) := by
    refine ⟨v,?_,?_,?_,?_,?_⟩
    · exact (congrArg r h.first).trans ha
    · exact (congrArg r h.gap).trans hb
    · exact (congrArg r h.second).trans ha
    · exact (congrArg r h.left).trans hc
    · exact (congrArg r h.right).trans hd
  refine ⟨_,reach,fun j => ?_⟩
  have a0 := congrFun (readout.mp f).2 (j-i)
  simp only [Function.comp_apply,start,show i + (j-i) = j by abel] at a0
  exact a0

def Cannot (G : SimpleGraph W) (x : W) (o : W → Ink) :=
  ¬ ∃ p, Vertex.Route (holeAt G x) o p ∧ Vertex.Proper G p

theorem move [Finite W] (k : Blink.Disk G x z) (ok : Vertex.Proper (holeAt G x) o)
    (no : Cannot G x o) (s : Start G x z o i) : Start G x z o (i+3) := by
  obtain ⟨p,a,b,c,d,t,m⟩ := s
  rcases Blink.forward (k.toRing.start i) (k.cuts i) (Vertex.route_proper ok t) m with
    ⟨q,f,j,y⟩|⟨f,y⟩
  · have now : Blink.Finish G x 1 p := .more f (.ready y)
    obtain ⟨u,v,w⟩ := now.place (Vertex.route_proper ok t)
    exact (no ⟨_,t.trans v,w⟩).elim
  have e : turn (start z i) = start z (i+3) := by
    funext j
    unfold turn start
    rw [add_assoc,add_comm 3 j]
  rw [e] at y
  exact ⟨_,_,_,_,_,t.tail f,y⟩

theorem cover [Finite W] (k : Blink.Disk G x z) (ok : Vertex.Proper (holeAt G x) o)
    (no : Cannot G x o) (i : Fin 5) : ∃ p, Choice G x z o i p := by
  have cannot : ¬ Blink.Finish G x 0 o := fun a => no (a.place ok)
  obtain ⟨j,a,b,c,d,t⟩ := Blink.entry k ok cannot
  have a₀ : Start G x z o j := ⟨_,_,_,_,_,.refl,t.read⟩
  have a₁ := move k ok no a₀
  have a₂ := move k ok no a₁
  have a₃ := move k ok no a₂
  have a₄ := move k ok no a₃
  have e : ∀ i j : Fin 5, i = j ∨ i = j+3 ∨ i = j+3+3 ∨ i = j+3+3+3 ∨
      i = j+3+3+3+3 := by decide +kernel
  apply prepare ok
  rcases e i j with rfl|rfl|rfl|rfl|rfl
  exacts [a₀,a₁,a₂,a₃,a₄]

theorem choices (ok : Vertex.Proper (holeAt G x) o)
    (a : Choice G x z o 0 p) (b : Choice G x z o 2 q) (c : Choice G x z o 3 r) :
    Triple G x z p q r :=
  ⟨Vertex.route_proper ok a.1,Vertex.route_proper ok b.1,Vertex.route_proper ok c.1,
    a.2,b.2,c.2⟩


end
end FourColor.Augment.Local.Port.Vertex.Tally.Triad
