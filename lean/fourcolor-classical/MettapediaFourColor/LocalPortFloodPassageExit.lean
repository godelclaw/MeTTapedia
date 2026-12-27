import MettapediaFourColor.LocalPortFloodChange

/-!
# Tracing an exit past several reserved positions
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

/-- The possible watched contacts seen from a are restricted to b.
The second line only tests exposed contacts, across a deletion. -/
def Alone (H : SimpleGraph W) (S : Set W) (U : Finset W) (a b : W) :=
  (∀ j, H.Adj a j → Pin S U j → j = b) ∧
  ∀ i, H.Adj a i → i ∉ U → ∀ v, H.Adj i v → AtRisk H S U v → v = a ∨ v = b

theorem Passage.cross {T : Set W} (path : Passage H i T) (single : Single H S U)
    (erased : i ∉ U) (t : H.Adj i j) (active : j ∈ U) (free : j ∉ S) (leave : j ∉ T)
    (guard : ∀ v, H.Adj i v → AtRisk H S U v → v ∈ T)
    (e : H.Adj i w) (gone : w ∉ U) : w ∈ T := by
  by_contra outside
  let P := fun u => u ∈ U → u ∈ S
  suffices P j from free (this active)
  refine path P ?_ w j e t outside leave (fun m => (gone m).elim)
  intro x y ix iy n _ xy p m
  by_contra off
  by_cases live : x ∈ U
  · exact n (guard _ ix ⟨⟨live,p live⟩,y,xy,m,off⟩)
  exact ix.ne (single _ m off _ _ iy.symm xy.symm erased live)

theorem Change.free (c : Change H U a i j) (only : Alone H S U a b)
    (outside : j ≠ b) : j ∉ S :=
  fun seen => outside (only.1 j c.2.1 ⟨c.2.2.2.2,seen⟩)

theorem Change.across (c : Change H U a i j) (only : Alone H S U a b)
    (outside : j ≠ b) (row : Around H) (single : Single H S U)
    (broad : Broad H U) (pin : Pin S U a) : b ≠ a ∧ H.Adj i b := by
  obtain ⟨ai,aj,ij,x,m⟩ := c
  obtain ⟨v,e,d,o⟩ := (broad.next x).forward (a := a) row single
    ⟨j,ij,m,fun l => outside (only.1 j aj ⟨m,l⟩)⟩
    (fun _ => pin.2) (fun u y _ eq => y (eq.symm ▸ pin.1))
  have eq := (only.2 i ai x v e o).resolve_left d
  exact eq ▸ And.intro d e

end Flood

end
end FourColor.Augment.Local.Port.Height
