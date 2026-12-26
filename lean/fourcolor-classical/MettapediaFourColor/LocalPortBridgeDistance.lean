import MettapediaFourColor.LocalPortBridgeRoute
import MettapediaFourColor.LocalPortBridgeObstruction

/-!
# Exact exchange distance from the prescribed exterior

A candidate may choose any full matching extending the final
exterior and any disjoint witness. One connected change per block
suffices, even if both alternating fillings are required to work.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Bridge
open SimpleGraph Barrier
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [Finite V] {K A B C : SimpleGraph V} {W : Finset V}
  {S T : V → Prop} {x y i j k b q : V}

namespace Track
variable {n : ℕ} {u v : Fin n} {a d : Fin 36}

open Mettapedia.GraphTheory.FourColor
variable {m : ℕ} [DecidableEq V] {w : Fin m ↪ V} {s t : Fin m → Fin m}

def attainable (K : SimpleGraph V) (W : Finset V) (A : SimpleGraph V) : Set ℕ :=
  {k | ∃ B C, Walk K W A B k ∧ B ≤ C ∧ Ready K C}

theorem distance (q : Layout K (rimSet w) n) (p : BoundaryPair K w s t)
    (h : Interior q) : IsLeast (attainable K (rimSet w) (first q)) n := by
  constructor
  · exact ⟨last q,_,route q,le_sup_left,(finishes q p).1⟩
  rintro k ⟨B,C,path,sub,win⟩
  exact lower q h path sub win

omit [Finite V] in
theorem colour [Fintype V] [DecidableRel K.Adj] (g : Geometry K)
    (q : Layout K (rimSet w) n) (p : BoundaryPair K w s t) : TaitColorable K := by
  obtain ⟨a,_,b,h⟩ := (finishes q p).1
  exact duet_finish g a b h

omit [Finite V] in
theorem improve [Fintype V] [DecidableRel K.Adj] (g : Geometry K)
    (q : Layout K (rimSet w) n) (p : BoundaryPair K w s t)
    {z : V → F2} {U : Finset V} (state : Narrow K z U) :
    ∃ f, Better K z f := gain_of_tait g state (colour g q p)

end Track

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Bridge
