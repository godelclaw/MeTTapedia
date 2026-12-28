import MettapediaFourColor.LocalPortDiameterPassage

/-!
# Two rounds exactly when some separating bond passes the parity test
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

namespace Barrier
open Moment.Chamber.Layer Moment.Chamber.Layer.Batch

variable (ring : ∀ i, H.Adj (z i) (z (i + 1))) (start : p ∘ z = w0)

include ring in
theorem connected_rim (i j : Fin 6) : H.Reachable (z i) (z j) := by
  have one (k : Fin 6) : H.Reachable (z 0) (z k) := by
    have a := (ring 0).reachable
    have b := a.trans (ring 1).reachable
    have c := b.trans (ring 2).reachable
    have d := c.trans (ring 3).reachable
    have e := d.trans (ring 4).reachable
    fin_cases k
    · exact Reachable.rfl
    · exact a
    · exact b
    · exact c
    · exact d
    exact e
  exact (one i).symm.trans (one j)

include ring start in
theorem extract (s : Round H p q (ink 3)) (test : triggers H z q) : Passage H p z := by
  obtain ⟨i,j,row,no⟩ := test
  let c := cut (ink 1) q
  have sep : Moment.Chamber.Layer.Batch.Separates H p (ink 3) c :=
    s.separates (by decide +kernel) (by decide +kernel)
  have miss : ¬ (graph H c).Reachable (z i) (z j) := by
    apply mt _ no
    intro path
    refine path.mono ?_
    intro x y g
    exact ⟨g.1,(show ∀ x y : Ink, x ≠ y → bit (ink 1) x = bit (ink 1) y →
      x + y = ink 1 by decide +kernel) _ _ (s.last g.1) g.2⟩
  obtain ⟨u,h,r⟩ := separate miss (connected_rim ring i j)
  have read (k) : p (z k) = w0 k := congrFun start k
  refine ⟨c ∘ z,i,j,u,⟨?_,?_,row⟩,h,pinned sep r⟩
  · exact sep ⟨ring 1,by rw [read,read]; decide +kernel⟩
  exact sep ⟨ring 4,by rw [read,read]; decide +kernel⟩

def Twice (H : SimpleGraph W) (p : W → Ink) (z : Fin 6 → W) :=
  ∃ q r, Round H p q (ink 3) ∧ Round H q r (ink 1) ∧ Direct (r ∘ z)

def OneLast (H : SimpleGraph W) (p : W → Ink) (z : Fin 6 → W) :=
  ∃ q i, Round H p q (ink 3) ∧ Direct (Vertex.flip H q (ink 1) (z i) ∘ z)

theorem one_twice (h : OneLast H p z) : Twice H p z := by
  obtain ⟨q,i,s,win⟩ := h
  exact ⟨q,_,s,Round.single s.last (by decide +kernel),win⟩

include ring start

theorem single_finish (hp : Vertex.Proper H p) (inj : Function.Injective z)
    (test : Passage H p z) : OneLast H p z := by
  obtain ⟨q,m,t⟩ := read_passage inj hp test
  obtain ⟨i,win⟩ := enough ring start m t
  exact ⟨q,i,m,win⟩

theorem bond_iff (hp : Vertex.Proper H p) (inj : Function.Injective z) :
    Twice H p z ↔ Passage H p z := by
  constructor
  · rintro ⟨q,r,s,t,h⟩
    exact extract ring start s (need ring start s t h)
  exact fun h => one_twice (single_finish ring start hp inj h)

end Barrier

end Diameter
end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
