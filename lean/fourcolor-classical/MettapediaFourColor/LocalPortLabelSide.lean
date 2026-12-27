import MettapediaFourColor.LocalPortIslandGain
import MettapediaFourColor.LocalPortRegionFamily

/-!
# Reading a pin as an unoriented side

A pin uses the nonzero difference on one edge of a common smaller
graph. Two such readings are distinct when the sides share an end
and a third edge separates their other ends. This third edge can
occur far from the two pins in the original graph.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Islands.Sides
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Ring
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open LowFaces EndPiece
variable {V U : Type} {G : SimpleGraph V} {H A : V → Prop}
  {l r : V → U} {p : U → Ink} {i j k : V} {a b c : U}

def Side (l r : V → U) (i : V) (a b : U) : Prop :=
  (l i = a ∧ r i = b) ∨ (l i = b ∧ r i = a)

def Touch (H : V → Prop) (l r : V → U) (i j : V) : Prop :=
  ∃ a b c k, Side l r i a b ∧ Side l r j a c ∧ H k ∧ Side l r k b c

def Reads (H : V → Prop) (l r : V → U) (p : U → Ink) :=
  ∀ i, H i → p (l i) ≠ p (r i)

def reading (l r : V → U) (p : U → Ink) (i : V) : Ink := p (l i) + p (r i)

theorem Side.value (s : Side l r i a b) (p : U → Ink) : reading l r p i = p a + p b := by
  unfold reading
  rcases s with ⟨e,f⟩ | ⟨e,f⟩
  · rw [e,f]
  rw [e,f,add_comm]

theorem nonzero (ok : Reads H l r p) (m : H i) : reading l r p i ≠ 0 :=
  fun e => ok i m ((ink_zero _ _).mp e)

theorem Touch.separate (t : Touch H l r i j) (ok : Reads H l r p) :
    reading l r p i ≠ reading l r p j := by
  obtain ⟨a,b,c,k,u,v,m,w⟩ := t
  rw [u.value,v.value]
  intro eq
  apply nonzero ok m
  rw [w.value,ink_zero]
  exact add_left_cancel eq

def name (x : Ink) : Fin 3 :=
  if x = (0,1) then 0 else if x = (1,0) then 1 else 2

theorem decoded : ∀ x : Ink, x ≠ 0 → LowFaces.palette (name x) = x := by decide +kernel

theorem Touch.different (t : Touch H l r i j) (ok : Reads H l r p) (u : H i) (v : H j) :
    name (reading l r p i) ≠ name (reading l r p j) := by
  intro eq
  apply t.separate ok
  rw [← decoded _ (nonzero ok u),← decoded _ (nonzero ok v),eq]

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Islands.Sides
