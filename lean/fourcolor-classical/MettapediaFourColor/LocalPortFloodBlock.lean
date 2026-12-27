import MettapediaFourColor.LocalPortFloodShore

/-!
# Follow two losses to the next obstruction in either direction
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

variable {S : Set W} {U Y : Finset W} {a b d v : W}

/-- Only neighbours with two losses can interrupt the propagation rule. -/
def Block (H : SimpleGraph W) (S : Set W) (U : Finset W) (a : W) :=
  a ∈ U ∧ a ∉ S ∧ ∃ i j, i ≠ j ∧ H.Adj a i ∧ H.Adj a j ∧ i ∉ U ∧ j ∉ U

def watch (H : SimpleGraph W) (S : Set W) (U : Finset W) : Set W :=
  S ∪ {i | Block H S U i}

theorem watch_loss : Single H (watch H S U) U := by
  intro i m free u v f g x y
  by_contra n
  exact free (.inr ⟨m,fun t => free (.inl t),u,v,n,f,g,x,y⟩)

theorem Block.leads (t : Block H S U a) (row : Around H)
    (boundary : ∀ i, i ∉ U → Reach H U i)
    (survivor : ∃ v, H.Adj a v ∧ v ∈ U) (avoid : d = a ∨ d ∉ U) :
    ∃ i, i ≠ d ∧ H.Adj a i ∧ i ∉ U ∧ ∃ b, H.Adj i b ∧ b ≠ a ∧
      Pin (watch H S U) U b ∧ (H.Adj a b ∨ OpenAt H (watch H S U) U b) := by
  classical
  obtain ⟨v,av,live⟩ := survivor
  obtain ⟨u,w,n,au,aw,x,y⟩ := t.2.2
  obtain ⟨z,az,dead,diff⟩ : ∃ z, H.Adj a z ∧ z ∉ U ∧ z ≠ d := by
    by_cases h : u = d
    · exact ⟨w,aw,y,h ▸ n.symm⟩
    exact ⟨u,au,x,h⟩
  have vd : v ≠ d := avoid.elim (fun h => h.symm ▸ av.ne.symm) (fun f e => f (e ▸ live))
  by_contra fail
  suffices v ∉ U from this live
  refine row a d (fun i => i ∉ U) ?_ z v az av diff vd dead
  intro i j ai aj off _ ij erased kept
  apply fail
  refine ⟨i,off,ai,erased,?_⟩
  by_cases seen : j ∈ watch H S U
  · exact ⟨j,ij,aj.ne.symm,⟨kept,seen⟩,.inl aj⟩
  obtain ⟨b,e,k,r⟩ := (boundary i erased).forward (a := a) row
    (watch_loss (S := S)) ⟨j,ij,kept,seen⟩ (fun _ => .inr t)
    (fun _ l _ p => l (p.symm ▸ t.1))
  exact ⟨b,e,k,r.1,.inr r.2⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
