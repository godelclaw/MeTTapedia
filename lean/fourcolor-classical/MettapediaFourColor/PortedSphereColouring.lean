import MettapediaFourColor.PortedSphereAssembly

/-!
# Whole fields on a mesh and its inserted disks

The same core colouring is observed at all six holes. Each inserted disk
supplies a complete field agreeing with these actual incidences. The
assembly keeps those witnesses, rather than multiplying marginal supports.
-/

namespace FourColor.PortedSphereAssembly

open SimpleGraph AnnularCapData PortedSphereData
set_option backward.isDefEq.respectTransparency false

variable (M : PortedSphereData.Certified) (T : Port → CapData)

def fieldValue (core : Core M.toRaw → Color)
    (caps : (p : Port) → (T p).graph.Coloring Color) : Vertex M T → Color
  | .inl u => core u
  | .inr ⟨p,v⟩ => caps p v

def colouring (core : Core M.toRaw → Color)
    (proper : ∀ u v, v ∈ M.inner u → core u ≠ core v)
    (caps : (p : Port) → (T p).graph.Coloring Color)
    (ports : ∀ p v c, (T p).attach false v c → caps p v ≠ core (M.ring p c)) :
    (graph M T).Coloring Color := .mk (fieldValue M T core caps) (by
  rintro (u | ⟨p,u⟩) (v | ⟨q,v⟩) edge
  · exact proper u v edge
  · obtain ⟨c,rfl,attached⟩ := edge
    exact (ports q v c attached).symm
  · obtain ⟨c,rfl,attached⟩ := edge
    exact ports p u c attached
  · by_cases same : p = q
    · subst q
      exact (caps p).valid ((child_adj M T p u v).mp edge)
    · simp only [graph,adjacent,dite_eq_right same] at edge)

theorem core_observation (core : Core M.toRaw → Color)
    (proper : ∀ u v, v ∈ M.inner u → core u ≠ core v)
    (caps : (p : Port) → (T p).graph.Coloring Color)
    (ports : ∀ p v c, (T p).attach false v c → caps p v ≠ core (M.ring p c))
    (u : Core M.toRaw) : colouring M T core proper caps ports (.inl u) = core u := rfl

theorem cap_observation (core : Core M.toRaw → Color)
    (proper : ∀ u v, v ∈ M.inner u → core u ≠ core v)
    (caps : (p : Port) → (T p).graph.Coloring Color)
    (ports : ∀ p v c, (T p).attach false v c → caps p v ≠ core (M.ring p c))
    (p : Port) (v : Fin (T p).size) :
    colouring M T core proper caps ports (child M T p v) = caps p v := rfl

end FourColor.PortedSphereAssembly
