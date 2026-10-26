import MettapediaFourColor.OctahedralLoopPhases
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Actual maximal bichromatic components containing the junction loops

Each layer contains a geometric twenty-cycle and four free cap vertices.
Its supplied incidence is a single actual bichromatic component. Thus the
phase constraint applies around a real loop, including all attachments,
rather than only to an abstract compatibility graph.
-/

namespace FourColor.OctahedralLoopComponents

open SimpleGraph Color PortedSphereData PortedSphereAssembly
open OctahedralJunctionSelection OctahedralJunctionQuotient OctahedralLoopPhases
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536

def lowerIndex : Fin 20 → ℕ :=
  ![167,151,132,114,100,90,80,66,48,27,7,23,42,60,74,84,94,108,126,147]
def loopVertex (upper : Bool) (i : Fin 20) : OctahedralJunctionMesh.V :=
  OctahedralJunctionMesh.vertex (lowerIndex i+if upper then 1 else 0)
def diamondCoordinate (upper : Bool) (i : Fin 20) : Fin 3 → ℤ :=
  let j : ℤ := i.val
  if i.val<5 then ![5-j,j,height upper]
  else if i.val<10 then ![5-j,10-j,height upper]
  else if i.val<15 then ![j-15,10-j,height upper]
  else ![j-15,j-20,height upper]

theorem loop_coordinates : ∀ upper : Bool, ∀ i : Fin 20,
    OctahedralJunctionMesh.coordinate (loopVertex upper i) = diamondCoordinate upper i := by
  decide +kernel
theorem loop_injective : ∀ upper : Bool, Function.Injective (loopVertex upper) := by
  decide +kernel
theorem loop_edges : ∀ upper : Bool, ∀ i j : Fin 20,
    (cycleGraph 20).Adj i j → G.Adj (.inl (loopVertex upper i)) (.inl (loopVertex upper j)) := by
  decide +kernel
theorem loop_active : ∀ upper : Bool, ∀ i : Fin 20,
    JointVertexPhase.active c1 c2 (parity (loopVertex upper i)) := by decide +kernel
theorem loop_selected : ∀ upper : Bool, ∀ i : Fin 20,
    corePhase upper (loopVertex upper i) = true := by decide +kernel
theorem core_exact : ∀ upper : Bool, ∀ u : OctahedralJunctionMesh.V,
    corePhase upper u = true ↔ ∃ i : Fin 20, loopVertex upper i = u := by decide +kernel
theorem core_active : ∀ upper : Bool, ∀ u : OctahedralJunctionMesh.V,
    corePhase upper u = true → JointVertexPhase.active c1 c2 (parity u) := by decide +kernel
theorem child_active : ∀ upper : Bool, ∀ p : Port, ∀ v : Fin 9,
    capPhase upper p v = true → JointVertexPhase.active c1 c2 (capValue p v) := by decide +kernel
theorem child_link : ∀ upper : Bool, ∀ p : Port, ∀ v : Fin 9,
    capPhase upper p v = true →
      ∃ i : Fin 20, G.Adj (.inr ⟨p,v⟩) (.inl (loopVertex upper i)) := by decide +kernel
theorem separate_core : ∀ u : OctahedralJunctionMesh.V,
    corePhase false u = true → corePhase true u = false := by decide +kernel
theorem separate_child : ∀ p : Port, ∀ v : Fin 9,
    capPhase false p v = true → capPhase true p v = false := by decide +kernel

noncomputable section

abbrev Active := {v : V // JointVertexPhase.active c1 c2 (baseField v)}
abbrev H := JointVertexPhase.activeGraph G baseField c1 c2

def cycleHom (upper : Bool) : cycleGraph 20 →g H where
  toFun := fun i => ⟨.inl (loopVertex upper i),loop_active upper i⟩
  map_rel' := fun edge => loop_edges upper _ _ edge
def root (upper : Bool) : Active := cycleHom upper 0

theorem selected_active (upper : Bool) (v : V) (selected : phase upper v = true) :
    JointVertexPhase.active c1 c2 (baseField v) := by
  rcases v with u | ⟨p,v⟩
  · exact core_active upper u selected
  · exact child_active upper p v selected

theorem from_root (upper : Bool) (v : Active) (selected : phase upper v.val = true) :
    H.Reachable (root upper) v := by
  rcases v with ⟨u | ⟨p,v⟩,active⟩
  · obtain ⟨i,rfl⟩ := (core_exact upper u).mp selected
    exact (cycleGraph_preconnected 0 i).map (cycleHom upper)
  · obtain ⟨i,edge⟩ := child_link upper p v selected
    have step : H.Adj (cycleHom upper i) ⟨.inr ⟨p,v⟩,active⟩ := edge.symm
    exact ((cycleGraph_preconnected 0 i).map (cycleHom upper)).trans step.reachable

theorem component_exact (upper : Bool) (v : Active) :
    H.Reachable (root upper) v ↔ phase upper v.val = true := by
  constructor
  · intro joined
    have proper := (JointVertexPhase.proper_iff G baseField c1 c2 (phase upper)).mpr
      (coherent upper)
    have same := JointVertexPhase.phase_on_component G baseField c1 c2 (phase upper) proper joined
    exact same.symm.trans (loop_selected upper 0)
  · exact from_root upper v

theorem components_disjoint (v : V) (lower : phase false v = true) : phase true v = false := by
  rcases v with u | ⟨p,v⟩
  · exact separate_core u lower
  · exact separate_child p v lower

/-- Any proper switch history must use one shared phase on the whole actual loop component. -/
theorem shared_loop_phase (q : V → Bool)
    (proper : ∀ u v, G.Adj u v →
      JointVertexPhase.switched c1 c2 (q u) (baseField u) ≠
        JointVertexPhase.switched c1 c2 (q v) (baseField v))
    (upper : Bool) (u v : V) (hu : phase upper u = true) (hv : phase upper v = true) :
    q u = q v :=
  JointVertexPhase.phase_on_component G baseField c1 c2 q proper
    ((from_root upper ⟨u,selected_active upper u hu⟩ hu).symm.trans
      (from_root upper ⟨v,selected_active upper v hv⟩ hv))

end
end FourColor.OctahedralLoopComponents
