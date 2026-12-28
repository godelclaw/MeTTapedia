import MettapediaFourColor.LocalPortThreeFivesOpening

/-!
# Paired implication paths forced by failure at every stripe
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


/-- For every pair of proposed sides a single site is forced both ways.
The paths need not use the same edges, sites or clauses. -/
def Opposed (H : SimpleGraph W) (p : W → Ink) (z : Fin 6 → W) :=
  ∀ d a b i j, d ≠ 0 → Free a → Free b → a ≠ b → Tip i → Tip j → i ≠ j →
    ∀ U V : W → Prop, U (z i) → V (z j) →
      ∃ x, Binary.Way (ban H p z d a b U V) x (Binary.rev x) ∧
        Binary.Way (ban H p z d a b U V) (Binary.rev x) x

theorem opposed_iff : Opposed H p z ↔ ¬Breach H p z := by
  constructor
  · intro shut
    rintro ⟨d,a,b,i,j,n,f,g,ab,u,v,diff,U,V,x,y,no⟩
    exact no (shut d a b i j n f g ab u v diff U V x y)
  intro no d a b i j n f g ab u v diff U V x y
  exact Classical.byContradiction fun miss =>
    no ⟨d,a,b,i,j,n,f,g,ab,u,v,diff,U,V,x,y,miss⟩

/-- This conclusion uses the entire class, including every compatible
rephasing away from the terminals. -/
theorem FullClass.opposed [Finite W] (full : FullClass H z p) (ok : Vertex.Proper H q)
    (r : Vertex.Route H p q) (e : q ∘ z = stripe) : Opposed H q z := by
  intro d a b i j n f g ab u v diff U V x y
  apply Classical.byContradiction
  intro miss
  obtain ⟨c,h⟩ := Binary.solve (B := ban H q z d a b U V) miss
  obtain ⟨phase,walls⟩ := reads_iff.mp h
  have net := full.at_stripe _ (r.trans (phase.route ok n)) (phase.rim.trans e)
  exact walls.missing x y (net.touch _ _ f g ab _ _ u v diff)

end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
