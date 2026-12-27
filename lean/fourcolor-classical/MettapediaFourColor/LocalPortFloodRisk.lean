import MettapediaFourColor.LocalPortFloodSpread

/-!
# The edge of a stalled deletion process
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

/-- The live part of the support consists of the protected vertices. -/
def Pin (S : Set W) (U : Finset W) (i : W) := i ∈ U ∧ i ∈ S

def OpenAt (H : SimpleGraph W) (S : Set W) (U : Finset W) (i : W) :=
  ∃ j, H.Adj i j ∧ j ∈ U ∧ j ∉ S

def AtRisk (H : SimpleGraph W) (S : Set W) (U : Finset W) (i : W) :=
  Pin S U i ∧ OpenAt H S U i

def Single (H : SimpleGraph W) (S : Set W) (U : Finset W) :=
  ∀ i ∈ U, i ∉ S → ∀ u v, H.Adj i u → H.Adj i v → u ∉ U → v ∉ U → u = v

variable {S : Set W} {U : Finset W} {a z : W}

/-- Around a deleted vertex incident to another deletion the first
ordinary survivor must be preceded by an exposed pin, even after
skipping any one pin. -/
theorem Reach.forward (row : Around H) (single : Single H S U)
    (r : Reach H U z) (e : OpenAt H S U z)
    (skip : a ∈ U → a ∈ S) (avoid : ∀ i, i ∉ U → H.Adj z i → i ≠ a) :
    ∃ b, H.Adj z b ∧ b ≠ a ∧ AtRisk H S U b := by
  obtain ⟨dead,w,m,f⟩ := r
  obtain ⟨v,g,n,d⟩ := e
  by_contra! h
  let P := fun i => i ∈ U → i ∈ S
  suffices P v from d (this n)
  refine row z a P ?_ w v f g (avoid _ m f) (fun u => d (u.symm ▸ skip (u ▸ n)))
    (fun p => (m p).elim)
  intro i j zi zj off _ ij p l
  by_contra no
  by_cases live : i ∈ U
  · exact h i zi off ⟨⟨live,p live⟩,j,ij,l,no⟩
  exact zi.ne (single _ l no _ _ zj.symm ij.symm dead live)

theorem Reach.risk (row : Around H) (single : Single H S U)
    (r : Reach H U z) (e : OpenAt H S U z) : ∃ b, AtRisk H S U b := by
  obtain ⟨b,_,_,p⟩ := r.forward (a := z) row single e
    (fun m => (r.1 m).elim) (fun _ _ h => h.ne.symm)
  exact ⟨b,p⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
