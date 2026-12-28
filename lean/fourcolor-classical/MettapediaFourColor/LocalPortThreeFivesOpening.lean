import MettapediaFourColor.LocalPortThreeFivesWalls

/-!
# An exact path criterion for removing a directed contact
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

variable {W : Type} {H : SimpleGraph W} {z : Fin 6 → W} {p q : W → Ink}
  {a b : Ink} {i j k : Fin 6}

open Vertex


variable {U V : W → Prop} {d : Ink} {r t : W}

/-- Closure under a difference propagates along the whole component. -/
theorem follow (h : ∀ ⦃x y⦄, (chains H q a).Adj x y → U x → U y)
    (start : U r) (walk : (chains H q a).Reachable r t) : U t := by
  rw [reachable_iff_reflTransGen] at walk
  induction walk with
  | refl => exact start
  | tail _ e ih => exact h e ih

theorem Walls.missing (h : Walls H q a b U V) (x : U r) (y : V t) :
    ¬ Contact H q a b r t := by
  rintro ⟨_,_,u,v,l,m,e⟩
  exact h.2.2 e (follow h.1 x u) (follow h.2.1 y v) l m

theorem exact_walls (miss : ¬ Contact H q a b r t) :
    Walls H q a b ((chains H q a).Reachable r) ((chains H q b).Reachable t) := by
  refine ⟨fun _ _ e g => g.trans e.reachable,fun _ _ e g => g.trans e.reachable,?_⟩
  exact fun _ _ e u v l m => miss ⟨_,_,u,v,l,m,e⟩

def Opening (H : SimpleGraph W) (p : W → Ink) (z : Fin 6 → W) (d a b : Ink)
    (r t : W) :=
  ∃ U V, U r ∧ V t ∧ ¬ Binary.Clash (ban H p z d a b U V)

theorem opening_iff [Finite W] : Opening H p z d a b r t ↔
    ∃ c, Phase H p z d c ∧ ¬ Contact H (field p d c) a b r t := by
  constructor
  · rintro ⟨U,V,x,y,no⟩
    obtain ⟨c,h⟩ := Binary.solve no
    obtain ⟨ready,walls⟩ := reads_iff.mp h
    exact ⟨c,ready,walls.missing x y⟩
  rintro ⟨c,ready,miss⟩
  exact ⟨_,_,Reachable.rfl,Reachable.rfl,
    Binary.satisfiable.mp ⟨c,reads_iff.mpr ⟨ready,exact_walls miss⟩⟩⟩

def Breach (H : SimpleGraph W) (p : W → Ink) (z : Fin 6 → W) :=
  ∃ d a b i j, d ≠ 0 ∧ Free a ∧ Free b ∧ a ≠ b ∧ Tip i ∧ Tip j ∧ i ≠ j ∧
    Opening H p z d a b (z i) (z j)

/-- Start from a striped field. Use just one difference on components
off the rim, then at most three individual switches. -/
theorem breach_fill [Finite W] (disk : Divides H z) (ok : Vertex.Proper H p)
    (base : p ∘ z = stripe) (hit : Breach H p z) :
    ∃ c d q, d ≠ 0 ∧ Phase H p z d c ∧ Vertex.Route H p (field p d c) ∧
      Few H (field p d c) q ∧ Vertex.Proper H q ∧ Direct (q ∘ z) := by
  obtain ⟨d,a,b,i,j,nz,f,g,ab,u,v,ne,start⟩ := hit
  obtain ⟨c,ready,miss⟩ := opening_iff.mp start
  have move := ready.route ok nz
  by_contra fail
  apply miss
  refine cross_contact ⟨disk,ready.rim.trans base,?_⟩ f g ab u v ne
  exact fun q path => .inr fun win => fail
    ⟨c,d,q,nz,ready,move,path,Vertex.route_proper ok (move.trans path.route),win⟩

end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
