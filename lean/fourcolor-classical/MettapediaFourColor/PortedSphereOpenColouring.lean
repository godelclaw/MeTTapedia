import MettapediaFourColor.PortedSphereOpen

/-! # Joint whole fields on the mesh with its root hole exposed -/

namespace FourColor.PortedSphereOpen

open SimpleGraph AnnularCapData PortedSphereData
set_option backward.isDefEq.respectTransparency false

variable (M : PortedSphereData.Certified) (T : Fin 5 → CapData)

def fieldValue (core : Core M.toRaw → Color)
    (caps : (p : Fin 5) → (T p).graph.Coloring Color) : Vertex M T → Color
  | .inl u => core u
  | .inr ⟨p,v⟩ => caps p v

def colouring (core : Core M.toRaw → Color)
    (proper : ∀ u v, v ∈ M.inner u → core u ≠ core v)
    (caps : (p : Fin 5) → (T p).graph.Coloring Color)
    (ports : ∀ p v c, (T p).attach false v c → caps p v ≠ core (M.ring p.succ c)) :
    (graph M T).Coloring Color := .mk (fieldValue M T core caps) (by
  rintro (u | ⟨p,u⟩) (v | ⟨q,v⟩) edge
  · exact proper u v edge
  · obtain ⟨c,rfl,attached⟩ := edge
    exact (ports q v c attached).symm
  · obtain ⟨c,rfl,attached⟩ := edge
    exact ports p u c attached
  · by_cases same : p = q
    · subst q
      have kept : (T p).graph.Adj u v := by
        simpa [graph,embed,PortedSphereAssembly.graph,PortedSphereAssembly.adjacent,
          PortedSphereAssembly.child] using edge
      exact (caps p).valid kept
    · have different : p.succ ≠ q.succ := fun h => same (Fin.succ_injective _ h)
      simp only [graph,SimpleGraph.comap_adj,embed,PortedSphereAssembly.graph,
        PortedSphereAssembly.adjacent,PortedSphereAssembly.child,dite_eq_right different] at edge)

end FourColor.PortedSphereOpen
