import MettapediaFourColor.LocalPortJunctionPrune

/-!
# Reserves for simultaneous pentagon choices

Reserve a first part that already covers triangles containing
a large face. Its junction test can be made before selecting
corners in the other triangles. Adding corners can cut a chain,
but never joins two chains.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {U : Type} {H : SimpleGraph U} {S : U → Prop} {x y z w : U}
  {a c : U → F2} {t : U → U → F2}

variable {K : SimpleGraph U}

theorem restrict_stops (sub : K ≤ H) (h : Stops H S x y) : Stops K S x y := by
  obtain ⟨P,p,c,u⟩ := h
  exact ⟨P,p,fun _ _ i e => c i ⟨sub e.1,e.2⟩,fun _ _ i e =>
    u i ⟨e.1,e.2.1,sub e.2.2⟩⟩

theorem restrict_pruned (sub : K ≤ H) (h : Pruned H S) : Pruned K S := by
  refine ⟨fun _ _ e => h.1 (sub e),?_⟩
  intro i j k e f a b
  exact h.2 ⟨e.1,e.2.1,sub e.2.2⟩ ⟨f.1,f.2.1,sub f.2.2⟩
    (fun s => a (restrict_stops sub s)) (fun s => b (restrict_stops sub s))

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
