import MettapediaFourColor.OctahedralJunctionQuotient
import MettapediaFourColor.JointVertexPhase

/-!
# Shared switch phases on the actual junction loops

The original parity field is proper on the complete smaller map. Each
horizontal layer includes its incident free cap vertices. The same phase
must be used on their common bichromatic edges. Switching both complete
layers yields exactly the selected smaller field used by reconstruction.
-/

namespace FourColor.OctahedralLoopPhases

open SimpleGraph Color PortedSphereData PortedSphereAssembly
open OctahedralJunctionSelection OctahedralJunctionQuotient
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536

abbrev V := Vertex M smallCaps
abbrev G := graph M smallCaps
def capValue (p : Port) (v : Fin 9) : Color :=
  if v=0 then (if p.val<4 then c0 else c1) else (if p.val<2 then c1 else c2)
theorem cap_proper : ∀ p : Port, ∀ u v : Fin 9,
    CoupledCapTemplates.collapsed.graph.Adj u v → capValue p u ≠ capValue p v := by
  decide +kernel
theorem parity_proper (u v : OctahedralJunctionMesh.V)
    (edge : v ∈ OctahedralJunctionMesh.inner u) : parity u ≠ parity v := by
  have checked : ∀ u : OctahedralJunctionMesh.V, (OctahedralJunctionMesh.inner u).all
      (fun v => decide (parity u ≠ parity v)) = true := by decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp (checked u)) v edge)
theorem cap_compatible : ∀ p : Port, ∀ v : Fin 9, ∀ c : AnnularCapData.Column,
    CoupledCapTemplates.collapsed.attach false v c →
      capValue p v ≠ parity (OctahedralJunctionMesh.ring p c) := by decide +kernel

def height (upper : Bool) : ℤ := if upper then 4 else -4
def corePhase (upper : Bool) (u : OctahedralJunctionMesh.V) : Bool :=
  decide (OctahedralJunctionMesh.coordinate u 2 = height upper)
def capPhase (upper : Bool) (p : Port) (v : Fin 9) : Bool :=
  decide (v ≠ 0 ∧ p.val<4 ∧ ∃ c : AnnularCapData.Column,
    CoupledCapTemplates.collapsed.attach false v c ∧
      OctahedralJunctionMesh.coordinate (OctahedralJunctionMesh.ring p c) 2 = height upper)
def phase (upper : Bool) : V → Bool
  | .inl u => corePhase upper u
  | .inr ⟨p,v⟩ => capPhase upper p v

theorem core_coherent (upper : Bool) (u v : OctahedralJunctionMesh.V)
    (edge : v ∈ OctahedralJunctionMesh.inner u)
    (hu : JointVertexPhase.active c1 c2 (parity u))
    (hv : JointVertexPhase.active c1 c2 (parity v)) :
    corePhase upper u = corePhase upper v := by
  have checked : ∀ upper : Bool, ∀ u : OctahedralJunctionMesh.V,
      (OctahedralJunctionMesh.inner u).all (fun v => decide
        (JointVertexPhase.active c1 c2 (parity u) →
         JointVertexPhase.active c1 c2 (parity v) →
         corePhase upper u = corePhase upper v)) = true := by decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp (checked upper u)) v edge) hu hv
theorem cap_coherent : ∀ upper : Bool, ∀ p : Port, ∀ u v : Fin 9,
    CoupledCapTemplates.collapsed.graph.Adj u v →
    JointVertexPhase.active c1 c2 (capValue p u) →
    JointVertexPhase.active c1 c2 (capValue p v) →
      capPhase upper p u = capPhase upper p v := by decide +kernel
theorem cross_coherent : ∀ upper : Bool, ∀ p : Port, ∀ v : Fin 9,
    ∀ c : AnnularCapData.Column, CoupledCapTemplates.collapsed.attach false v c →
    JointVertexPhase.active c1 c2 (capValue p v) →
    JointVertexPhase.active c1 c2 (parity (OctahedralJunctionMesh.ring p c)) →
      capPhase upper p v = corePhase upper (OctahedralJunctionMesh.ring p c) := by decide +kernel

noncomputable section

def capField (p : Port) : (smallCaps p).graph.Coloring Color :=
  .mk (capValue p) (fun edge => cap_proper p _ _ edge)
def baseField : G.Coloring Color :=
  colouring M smallCaps parity parity_proper capField cap_compatible

theorem coherent (upper : Bool) (u v : V) (edge : G.Adj u v)
    (hu : JointVertexPhase.active c1 c2 (baseField u))
    (hv : JointVertexPhase.active c1 c2 (baseField v)) : phase upper u = phase upper v := by
  rcases u with u | ⟨p,u⟩
  all_goals rcases v with v | ⟨q,v⟩
  · exact core_coherent upper u v edge hu hv
  · obtain ⟨c,rfl,attached⟩ := edge
    exact (cross_coherent upper q v c attached hv hu).symm
  · obtain ⟨c,rfl,attached⟩ := edge
    exact cross_coherent upper p u c attached hu hv
  · by_cases same : p=q
    · subst q
      exact cap_coherent upper p u v ((child_adj M smallCaps p u v).mp edge) hu hv
    · simp only [graph,adjacent,dite_eq_right same] at edge

def bothPhase (v : V) : Bool := phase false v || phase true v
def selected : G.Coloring Color :=
  .mk (fun v => JointVertexPhase.switched c1 c2 (bothPhase v) (baseField v)) (by
    intro u v edge
    apply (JointVertexPhase.proper_iff G baseField c1 c2 bothPhase).mpr ?_ u v edge
    intro u v edge hu hv
    exact congrArg₂ (· || ·) (coherent false u v edge hu hv) (coherent true u v edge hu hv))

theorem selected_core : ∀ u : OctahedralJunctionMesh.V,
    JointVertexPhase.switched c1 c2 (corePhase false u || corePhase true u) (parity u) =
      coreValue u := by decide +kernel
theorem selected_cap : ∀ p : Port, ∀ v : Fin 9,
    JointVertexPhase.switched c1 c2 (capPhase false p v || capPhase true p v) (capValue p v) =
      targetValue p v := by decide +kernel

theorem selected_is_reconstruction_field : selected = smallerField := by
  apply DFunLike.ext
  rintro (u | ⟨p,v⟩)
  · exact selected_core u
  · exact selected_cap p v

def singleVertexPhase (v : V) : Bool := decide (v = .inl (167 : OctahedralJunctionMesh.V))

/-- A physical shared edge refutes independently switching one loop endpoint. -/
theorem independent_endpoint_fails :
    JointVertexPhase.switched c1 c2 (singleVertexPhase (.inl 167)) (baseField (.inl 167)) =
      JointVertexPhase.switched c1 c2 (singleVertexPhase (.inl 151)) (baseField (.inl 151)) :=
  JointVertexPhase.incompatible_edge G baseField c1 c2 singleVertexPhase (.inl 167) (.inl 151)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end
end FourColor.OctahedralLoopPhases
