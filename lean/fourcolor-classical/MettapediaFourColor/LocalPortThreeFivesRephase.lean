import MettapediaFourColor.LocalPortThreeFivesCorridor

/-!
# From paths or barriers to a single exterior colouring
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


def RephaseTest (H : SimpleGraph W) (p : W → Ink) (z : Fin 6 → W) :=
  Breach H p z ∨ LinkUp H p z

theorem rephase_fill [Finite W] (disk : Divides H z) (ok : Vertex.Proper H p)
    (base : p ∘ z = stripe) (hit : RephaseTest H p z) :
    ∃ c d q, d ≠ 0 ∧ Phase H p z d c ∧ Vertex.Route H p (field p d c) ∧
      Few H (field p d c) q ∧ Vertex.Proper H q ∧ Direct (q ∘ z) := by
  rcases hit with h|⟨d,a,i,j,n,f,u,v,ne,corr⟩
  · exact breach_fill disk ok base h
  obtain ⟨c,ready,link⟩ := corridor_iff.mp corr
  have move := ready.route ok n
  by_contra fail
  refine tips_apart ⟨disk,ready.rim.trans base,?_⟩ f u v ne link
  exact fun q path => .inr fun win => fail
    ⟨c,d,q,n,ready,move,path,Vertex.route_proper ok (move.trans path.route),win⟩

/-- For every simultaneous setting, retain all six directed contacts
and separate all tips, exactly when both kinds of conflicting paths exist. -/
theorem obstruction_iff [Finite W] : Opposed H p z ∧ CutOff H p z ↔
    ∀ d c, d ≠ 0 → Phase H p z d c →
      ∀ a b i j, Free a → Free b → a ≠ b → Tip i → Tip j → i ≠ j →
        Contact H (field p d c) a b (z i) (z j) ∧ ¬ Linked H (field p d c) z a i j := by
  rw [opposed_iff,cutOff_iff]
  constructor
  · rintro ⟨opp,cut⟩ d c n r a b i j f g ne u v diff
    refine ⟨?_,fun h => cut ⟨d,a,i,j,n,f,u,v,diff,corridor_iff.mpr ⟨c,r,h⟩⟩⟩
    exact Classical.byContradiction fun h =>
      opp ⟨d,a,b,i,j,n,f,g,ne,u,v,diff,opening_iff.mpr ⟨c,r,h⟩⟩
  intro all
  constructor
  · rintro ⟨d,a,b,i,j,n,f,g,ne,u,v,diff,w⟩
    obtain ⟨c,r,h⟩ := opening_iff.mp w
    exact h (all d c n r a b i j f g ne u v diff).1
  rintro ⟨d,a,i,j,n,f,u,v,diff,w⟩
  obtain ⟨c,r,h⟩ := corridor_iff.mp w
  obtain ⟨b,g,ne⟩ := (show ∀ a, Free a → ∃ b, Free b ∧ a ≠ b by decide +kernel) a f
  exact (all d c n r a b i j f g ne u v diff).2 h

end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
