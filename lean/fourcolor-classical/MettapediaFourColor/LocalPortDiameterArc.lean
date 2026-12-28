import MettapediaFourColor.LocalPortDiameterCriterion

/-!
# The two boundary arcs of a bond in a disk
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

variable {u : W → F2}

def Arc (z : Fin 6 → W) (u : W → F2) :=
  ∃ l r, l ≠ r ∧ ∀ k, u (z k) ≠ u (z 0) ↔ between l r k

theorem rim_change (h : u (z i) ≠ u (z j)) : ∃ t, u (z t) ≠ u (z (t+1)) := by
  by_contra! same
  have one (k : Fin 6) : u (z 0) = u (z k) := by
    have a := same 0
    have b := a.trans (same 1)
    have c := b.trans (same 2)
    have d := c.trans (same 3)
    have e := d.trans (same 4)
    fin_cases k
    · rfl
    · exact a
    · exact b
    · exact c
    · exact d
    exact e
  exact h ((one i).symm.trans (one j))

theorem Bond.arc (bond : Bond H (z i) (z j) u) (disk : Divides H z)
    (ring : ∀ i, H.Adj (z i) (z (i + 1))) : Arc z u := by
  obtain ⟨l,cross⟩ := rim_change bond.split
  let f (v : W) : Ink := (u v,0)
  have read (k) : bit (ink 1) (f (z k)) = u (z k) :=
    (show ∀ x : F2, bit (ink 1) (x,0) = x by decide +kernel) _
  have jump : Turn (f ∘ z) (ink 1) l := by
    simp only [Turn,Function.comp_apply,read]
    exact cross
  obtain ⟨r,ne,_,m,flat,key⟩ := disk f (ink 1) l jump
  have reach (x y) (e : (graph H u).Reachable x y) : m x = m y :=
    along (K := graph H u) (fun _ _ g => g.1) e flat fun v g =>
      congrArg (fun t => (t,(0 : F2))) (Moment.Chamber.Layer.mono g).symm
  have cases' (k) :
      u (z k) = u (z i) ∧ m (z k) = m (z i) ∨ u (z k) = u (z j) ∧ m (z k) = m (z j) :=
    (bond.sides _ (connected_rim ring i k)).imp
      (fun e => ⟨(Moment.Chamber.Layer.mono e).symm,(reach _ _ e).symm⟩)
      (fun e => ⟨(Moment.Chamber.Layer.mono e).symm,(reach _ _ e).symm⟩)
  have here : m (z 0) = 0 := by
    by_contra bad
    exact (show ∀ l r : Fin 6, ¬ between l r 0 by decide +kernel) l r ((key 0).mp bad)
  have there : m (z (max l r)) ≠ 0 :=
    (key _).mpr ((show ∀ l r : Fin 6, r ≠ l → between l r (max l r)
      by decide +kernel) _ _ ne)
  refine ⟨l,r,ne.symm,fun k => ?_⟩
  rw [← key]
  have different := bond.split
  have a := cases' k
  have b := cases' 0
  have c := cases' (max l r)
  grind

end Barrier

end Diameter
end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
