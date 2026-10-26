import MettapediaFourColor.OctahedralLoopComponents

/-!
# The two actual loop switches form a complete proper history

The first switch preserves the active vertex set of the colour pair.
The second component is therefore still the same actual component in
the current field. Both intermediate and final fields are proper, and
the final field is exactly the one consumed by cap reconstruction.
-/

namespace FourColor.OctahedralLoopHistory

open SimpleGraph Color OctahedralLoopPhases OctahedralLoopComponents
set_option backward.isDefEq.respectTransparency false

theorem active_switched : ∀ p : Bool, ∀ x : Color,
    JointVertexPhase.active c1 c2 (JointVertexPhase.switched c1 c2 p x) ↔
      JointVertexPhase.active c1 c2 x := by decide +kernel

theorem disjoint_switches : ∀ p q : Bool, ∀ x : Color, (p=true → q=false) →
    JointVertexPhase.switched c1 c2 q (JointVertexPhase.switched c1 c2 p x) =
      JointVertexPhase.switched c1 c2 (p || q) x := by decide +kernel

theorem component_vertices : ∀ upper : Bool,
    (Finset.univ.filter (fun v : V => phase upper v = true)).card = 24 := by decide +kernel

noncomputable section

def lowerField : G.Coloring Color :=
  .mk (fun v => JointVertexPhase.switched c1 c2 (phase false v) (baseField v))
    (fun {u v} edge =>
      (JointVertexPhase.proper_iff G baseField c1 c2 (phase false)).mpr
        (coherent false) u v edge)

abbrev CurrentActive := {v : V // JointVertexPhase.active c1 c2 (lowerField v)}
abbrev Current := JointVertexPhase.activeGraph G lowerField c1 c2

def toCurrent : H →g Current where
  toFun := fun v => ⟨v.val,(active_switched (phase false v.val) (baseField v.val)).mpr v.property⟩
  map_rel' := fun edge => edge
def fromCurrent : Current →g H where
  toFun := fun v => ⟨v.val,(active_switched (phase false v.val) (baseField v.val)).mp v.property⟩
  map_rel' := fun edge => edge

theorem second_component_current (v : CurrentActive) :
    Current.Reachable (toCurrent (root true)) v ↔ phase true v.val = true := by
  constructor
  · intro joined
    exact (component_exact true (fromCurrent v)).mp (joined.map fromCurrent)
  · intro selected
    exact ((component_exact true (fromCurrent v)).mpr selected).map toCurrent

def finalField : G.Coloring Color :=
  .mk (fun v => JointVertexPhase.switched c1 c2 (phase true v) (lowerField v)) (by
    intro u v edge
    apply (JointVertexPhase.proper_iff G lowerField c1 c2 (phase true)).mpr ?_ u v edge
    intro x y adjacent hx hy
    exact coherent true x y adjacent
      ((active_switched (phase false x) (baseField x)).mp hx)
      ((active_switched (phase false y) (baseField y)).mp hy))

theorem final_is_selected : finalField = selected := by
  apply DFunLike.ext
  intro v
  exact disjoint_switches (phase false v) (phase true v) (baseField v) (components_disjoint v)

theorem final_is_reconstruction_field : finalField = OctahedralJunctionQuotient.smallerField :=
  final_is_selected.trans selected_is_reconstruction_field

end
end FourColor.OctahedralLoopHistory
