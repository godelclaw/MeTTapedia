import MettapediaFourColor.LocalPortDuplexOccupied

/-!
# Moving a pair of odd fields together
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Duplex
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore RimWord
variable {W : Type} {G H : SimpleGraph W} {x y i j : W} {p q r : W → Ink}
  {a b c d e f t : Ink} {z : Fin 6 → W} {S : Finset (W → Ink)}
  {w : Word 6}

def CompleteRow (G : SimpleGraph W) (S : Finset (W → Ink)) (x y : W) (z : Fin 6 → W)
    (w : Word 6) (t e : Ink) :=
  ∃ p ∈ fibre S x y z w t t, ∃ q ∈ fibre S x y z w t t, p ≠ q ∧ Line p q e ∧
    ∀ r ∈ keep (holeAt G x) S, r x = p x → r ∘ cap z y = p ∘ cap z y →
      Line p r e → r ∘ z = p ∘ z

theorem aligned {u : Fin 5 → W} {p q : W → Ink} (h : p ∘ u = q ∘ u) :
    p ∘ turn u = q ∘ turn u := funext fun _ => congrFun h _

theorem backward {u : Fin 5 → W} {p q : W → Ink} (h : p ∘ u = q ∘ u) :
    p ∘ (fun i => u (2-i)) = q ∘ (fun i => u (2-i)) := funext fun _ => congrFun h _

variable [Fintype W] [G.LocallyFinite] {R : Data G}

theorem finish_row {u : Fin 5 → W} (s : Small G R x u (keep (holeAt G x) S))
    (cover : ∀ p q : W → Ink, p ∘ cap z y = q ∘ cap z y → p ∘ u = q ∘ u)
    (hp : p ∈ slice G x (keep (holeAt G x) S) u a b c d t 1)
    (hq : q ∈ slice G x (keep (holeAt G x) S) u a b c d t 1)
    (f : p ∈ fibre S x y z w t t) (h : q ∈ fibre S x y z w t t) (ne : p ≠ q) :
    CompleteRow G S x y z w t (a + b) := by
  obtain ⟨k,v⟩ := occupy s hp hq ne
  refine ⟨p,f,q,h,ne,k,?_⟩
  intro r hr eq rim l
  rcases v r hr eq (cover _ _ rim) l with rfl|rfl
  · rfl
  exact (at_fibre.mp h).2.2.2.trans (at_fibre.mp f).2.2.2.symm

def bendRight (G : SimpleGraph W) (x y : W) (z : Fin 6 → W) (a d : Ink) :=
  rotor G x (fun i => cap z y (2-i)) a d
def bendLeft (G : SimpleGraph W) (x y : W) (z : Fin 6 → W) (a c : Ink) :=
  rotor G x (cap z y) a c

def sideWord (a b c d : Ink) : Word 6 := ![a,b,d,c,b,c]
def cycleWord (a b c : Ink) : Word 6 := ![a,b,c,a,b,c]

variable (l : Block G R x y z S)
include l

theorem right_step (m : Names a b c d) (hp : p ∈ fibre S x y z (seed a b c) d d) :
    let q := bendRight G x y z a d p
    q ∈ slice G x (keep (holeAt G x) S) (turn (fun i => cap z y (2-i))) d c b a d 1 ∧
      q ∈ fibre S x y z (sideWord a b c d) d d := by
  obtain ⟨u,n⟩ := first_row l m hp
  obtain ⟨e,j,v,g⟩ := step (reverse l.small) u (back n)
  rw [even l m hp,zero_add] at g
  obtain ⟨_,i,_,h⟩ := at_fibre.mp hp
  have t := j.trans i
  refine ⟨mem_slice.mpr ⟨e,t,v,g⟩,at_fibre.mpr ⟨(Binary.Restore.mem.mp e).1,t,v.first,?_⟩⟩
  funext k
  fin_cases k
  exacts [v.right,v.left,v.second,v.gap,
    (holds m.ab.symm m.bd).mpr (congrFun h 4),
    (holds m.ac.symm m.cd).mpr (congrFun h 5)]

end
end FourColor.Augment.Local.Port.Vertex.Tally.Duplex
