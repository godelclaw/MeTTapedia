import MettapediaFourColor.LocalPortFloodPassageExit

/-!
# A lone adjacent contact cannot stop propagation
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

variable {S : Set W} {U Y X : Finset W} {a b d v i j w : W}

theorem adjacent_escape (row : Around H) (side : Sides H) (broad : Broad H U)
    (t : Block H S U a) (many : Many H U a) (live : b ∈ U)
    (only : Alone H (watch H S U) U a b) : ¬ H.Adj a b := by
  intro adj
  obtain ⟨i,j,c,_,off⟩ := t.change row many b
  have path := (row.first i a).add side c.1.symm adj (Set.mem_singleton _)
  have last : j ∉ insert b ({a} : Set W) := fun h => h.elim off c.2.1.ne.symm
  have guard (v) (e : H.Adj i v) (o : AtRisk H (watch H S U) U v) :
      v ∈ insert b ({a} : Set W) :=
    (only.2 _ c.1 c.2.2.2.1 _ e o).symm
  obtain ⟨x,w,y,edge⟩ := broad.next c.2.2.2.1
  have h := path.cross watch_loss x c.2.2.1 c.2.2.2.2 (c.free only off)
    last guard edge y
  exact y (h.elim (fun f => f.symm ▸ live) (fun f => (Set.mem_singleton_iff.mp f).symm ▸ t.1))

end Flood

end
end FourColor.Augment.Local.Port.Height
