import MettapediaFourColor.LocalPortDiameterLength

/-!
# Crossing in the fourth colour, for every choice of the paths
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Ternary
namespace ThreeFives
open EvenWheelBoundaryReading

namespace Diameter
open Vertex
attribute [local instance] Classical.propDecidable

variable {W : Type} {H : SimpleGraph W} {z : Fin 6 → W} {p q : W → Ink}
  {a b : Ink} {i j k l : Fin 6}

def delta (i : Fin 6) := w0 i + ink 3

def Strand (H : SimpleGraph W) (z : Fin 6 → W) (q : W → Ink) (i : Fin 6)
    (K : SimpleGraph W) :=
  K ≤ chains H q (delta i) ∧ K.Reachable (z i) (z (i+3))

/-- The subgraphs can be just the edges of two chosen paths. -/
def Junction (H : SimpleGraph W) (z : Fin 6 → W) (q : W → Ink) :=
  ∃ i : Fin 6, Through H q z (delta i) i (i+3) ∧
    Through H q z (delta (i+1)) (i+1) (i+1+3) ∧
    ∀ K L, Strand H z q i K → Strand H z q (i+1) L →
      ∃ v, K.Reachable (z i) v ∧ L.Reachable (z (i+1)) v ∧
        q v = ink 3 ∧ ∀ t, z t ≠ v

theorem selected (h : Growth.Double (tests H z) q) :
    ∃ i, Through H q z (delta i) i (i+3) ∧
      Through H q z (delta (i+1)) (i+1) (i+1+3) := by
  obtain ⟨x,y,n,u,v⟩ := h
  have a : Axis H z q ∧ Middle H z q ∨ Middle H z q ∧ Last H z q ∨
      Last H z q ∧ Axis H z q := by
    fin_cases x <;> fin_cases y
    · exact (n rfl).elim
    · exact .inl ⟨u,v⟩
    · exact .inr (.inr ⟨v,u⟩)
    · exact .inl ⟨v,u⟩
    · exact (n rfl).elim
    · exact .inr (.inl ⟨u,v⟩)
    · exact .inr (.inr ⟨u,v⟩)
    · exact .inr (.inl ⟨v,u⟩)
    exact (n rfl).elim
  rcases a with r|r|r
  · exact ⟨0,r⟩
  · exact ⟨1,r⟩
  exact ⟨2,r.1,r.2.symm⟩

theorem junction (disk : Divides H z) (read : q ∘ z = w0)
    (h : Growth.Double (tests H z) q) : Junction H z q := by
  obtain ⟨i,u,v⟩ := selected h
  refine ⟨i,u,v,?_⟩
  intro K L a b
  have ac : Across i (i+1) (i+3) (i+1+3) i :=
    (show ∀ i, Across i (i+1) (i+3) (i+1+3) i by decide +kernel) i
  obtain ⟨x,r,t⟩ := intersect disk ac (K := K) (L := L)
    (fun _ _ h => (a.1 h).1) (fun _ _ h => (b.1 h).1) a.2 b.2
  have one := two_colours (r.mono a.1)
  have two := two_colours (t.mono b.1)
  have w (j) : q (z j) = w0 j := congrFun read j
  rw [w] at one two
  have col := (show ∀ (i : Fin 6) (c : Ink), c = w0 i ∨ c = w0 i + delta i →
    c = w0 (i+1) ∨ c = w0 (i+1) + delta (i+1) → c = ink 3 by decide +kernel) i _ one two
  refine ⟨x,r,t,col,?_⟩
  rintro m rfl
  rw [w] at col
  exact (show ∀ i, w0 i ≠ ink 3 by decide +kernel) m col

end Diameter
end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
