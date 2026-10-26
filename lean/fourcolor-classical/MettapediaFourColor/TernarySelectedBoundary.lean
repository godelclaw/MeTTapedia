import MettapediaFourColor.TernaryCapContraction

/-!
# The selected branching field retains the actual root observations

Every root boundary value agrees with the same complete nine-vertex
quotient field. The active set is geometric. Child fields stay joint;
no independent marginal boundary choices are introduced.
-/

namespace FourColor.TernarySelectedBoundary

open SimpleGraph Color AnnularCapData PortedSphereData
open OctahedralJunctionSelection TernaryCapGeometry TernaryCapContraction
set_option backward.isDefEq.respectTransparency false

theorem free_value : ∀ mode : Bool, ∀ i : Free,
    TernaryJunctionBoundary.normalValue
      (coreValue (OctahedralJunctionMesh.ring 0
        (JunctionBoundaryConnectivity.oddColumn (rootIndex mode i)))) =
          CapModeWitness.signal mode i := by decide +kernel
theorem rigid_value : ∀ c : Column,
    OctahedralJunctionMesh.ring 0 c ∈ JunctionBoundaryConnectivity.inside →
      TernaryJunctionBoundary.normalValue (coreValue (OctahedralJunctionMesh.ring 0 c)) = c0 := by
  decide +kernel

noncomputable section

variable (A B C : AnnularCapData.Certified) (mode : Bool)
abbrev T := TernaryJunctionBoundary.disks A B C

def active : Set (Fin (Source (T A B C) mode).size) :=
  {v | ¬∃ c : Column, v = core (T A B C) mode (OctahedralJunctionMesh.ring 0 c)}

theorem unattached (v : Fin (Source (T A B C) mode).size) (c : Column)
    (attached : (Source (T A B C) mode).attach false v c) : v ∉ active A B C mode := by
  intro missing
  have root := (PortedSphereOpen.boundary_adjacent M (T A B C)
    (TernaryJunctionBoundary.turn mode) false ((E (T A B C)).symm v) c).mpr attached
  rcases root with first | second
  · exact missing ⟨_,((E (T A B C)).apply_symm_apply v).symm.trans (congrArg (E _) first)⟩
  · exact missing ⟨_,((E (T A B C)).apply_symm_apply v).symm.trans (congrArg (E _) second)⟩

variable (a : CapModeWitness.Witness A true) (b : CapModeWitness.Witness B true)
  (c : CapModeWitness.Witness C false)

theorem field_core (u : OctahedralJunctionMesh.V) :
    TernaryJunctionBoundary.field mode a b c (core (T A B C) mode u) =
      TernaryJunctionBoundary.normalValue (coreValue u) := by
  change TernaryJunctionBoundary.openField a b c
    ((E (T A B C)).symm (E (T A B C) (.inl u))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem field_free (i : Free) :
    TernaryJunctionBoundary.field mode a b c (free (T A B C) mode i) =
      CapModeWitness.signal mode i :=
  (field_core A B C mode a b c _).trans (free_value mode i)

theorem fixed (v : Fin (Source (T A B C) mode).size) (outside : v ∉ active A B C mode) :
    TernaryJunctionBoundary.field mode a b c v =
      BinaryBoundaryAnnulus.leftValue (CapModeWitness.signal mode)
        ((projection (T A B C) mode).value false v) := by
  classical
  have boundary : ∃ d : Column, v = core (T A B C) mode (OctahedralJunctionMesh.ring 0 d) := by
    by_contra missing
    exact outside missing
  rcases (data (T A B C) mode).cases_vertex v with inside | ⟨i,rfl⟩
  · change _ = BinaryBoundaryAnnulus.leftValue _
      ((data (T A B C) mode).collapse false v)
    rw [(data (T A B C) mode).collapse_inside false v inside]
    obtain ⟨d,rfl⟩ := boundary
    rw [field_core]
    exact rigid_value d ((core_inside (T A B C) mode _).mp inside)
  · change _ = BinaryBoundaryAnnulus.leftValue _
      ((data (T A B C) mode).collapse false ((data (T A B C) mode).free i))
    rw [(data (T A B C) mode).collapse_free]
    change _ = BinaryBoundaryAnnulus.leftValue _ (AlternatingCapCollapse.port i)
    rw [AlternatingCapCollapse.left_port]
    exact field_free A B C mode a b c i

end
end FourColor.TernarySelectedBoundary
