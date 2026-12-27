import MettapediaFourColor.LocalPortFloodFirst

/-!
# Expose a second protected vertex without using a specified crossing
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

variable {S : Set W} {U : Finset W} {a z : W}

def Entry (H : SimpleGraph W) (S : Set W) (U : Finset W) :=
  ∀ i, Pin S U i → ∃ w, H.Adj i w ∧ Reach H U w ∧ ¬OpenAt H S U w

theorem AtRisk.crossing (row : Around H) (apart : Apart H S U)
    (entry : Entry H S U) (t : AtRisk H S U a)
    (avoid : z = a ∨ z ∉ U ∧ OpenAt H S U z) :
    ∃ i, H.Adj a i ∧ i ≠ z ∧ Reach H U i ∧ OpenAt H S U i := by
  obtain ⟨w,aw,r,f⟩ := entry a t.1
  obtain ⟨v,av,n,d⟩ := t.2
  have wz : w ≠ z := by
    rintro rfl
    exact avoid.elim aw.ne.symm (fun b => f b.2)
  have vz : v ≠ z := by
    rintro rfl
    exact avoid.elim av.ne.symm (fun b => b.1 n)
  by_contra! h
  suffices Reach H U v from this.1 n
  refine row a z (Reach H U) ?_ w v aw av wz vz r
  intro i j ai aj off _ ij p
  refine ⟨?_,i,p.1,ij.symm⟩
  intro m
  exact h i ai off p ⟨j,ij,m,fun s => apart t.1 ⟨m,s⟩ aj⟩

theorem AtRisk.onward (row : Around H) (apart : Apart H S U)
    (entry : Entry H S U) (single : Single H S U) (t : AtRisk H S U a)
    (avoid : z = a ∨ z ∉ U ∧ OpenAt H S U z) :
    ∃ i b, H.Adj a i ∧ i ≠ z ∧ i ∉ U ∧ OpenAt H S U i ∧
      H.Adj i b ∧ b ≠ a ∧ AtRisk H S U b := by
  obtain ⟨i,p,q,r,e⟩ := t.crossing row apart entry avoid
  obtain ⟨b,u,v,j⟩ := r.forward (a := a) row single e (fun _ => t.1.2)
    (fun _ n _ f => n (f.symm ▸ t.1.1))
  exact ⟨i,b,p,q,r.1,e,u,v,j⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
