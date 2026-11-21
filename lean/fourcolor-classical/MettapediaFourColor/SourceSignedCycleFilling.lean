import MettapediaFourColor.SourceCycleFaceFilling
import MettapediaFourColor.SignedCycleOrientation

/-!
# Source cycles have consistently oriented internal facial fillings

The supplied binary filling has one fixed face label on the forward side
of the entire simple cycle and the other label on its reverse side.
Signed divergence proves this at arbitrary vertex degree.
-/
namespace FourColor.SourceSignedCycleFilling

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence
open GoertzelV24PlanarBondBoundaryOrder

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

def lift (a : F2) : ℤ := if a = 0 then 0 else 1

private theorem differences {a b c d : F2} (different : a ≠ b)
    (same : lift a - lift b = lift c - lift d) : a = c ∧ b = d := by
  revert a b c d
  decide

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (inside : V → Prop) (outside : (G.induce {v | ¬ inside v}).Connected)

local notation "R" => rotation.toRotationSystem

include sphere outside in
theorem exists_filling {v : V} (p : G.Walk v v) (cycle : p.IsCycle)
    (supported : ∀ u, u ∈ p.support → inside u) :
    ∃ labels : OrbitFace R → F2,
      (∀ f, f ∉ orbitFacesAllOnSide R inside → labels f = 0) ∧
      (∀ d : G.Dart, labels (dartOrbitFace R d) ≠ labels (dartOrbitFace R d.symm) ↔
        ((R).edgeOf d).val ∈ p.edges) ∧
      ∃ a b : F2, a ≠ b ∧ ∀ d ∈ p.darts,
        labels (dartOrbitFace R d) = a ∧ labels (dartOrbitFace R d.symm) = b := by
  obtain ⟨labels,pure,boundary⟩ := SourceCycleFaceFilling.exists_filling
    rotation sphere inside outside p cycle.isTrail supported
  let values (f : OrbitFace R) : ℤ := lift (labels f)
  have off_cycle (d : G.Dart) (absent : d.edge ∉ p.edges) :
      SignedFaceBoundary.coefficient R values d = 0 := by
    have same : labels (dartOrbitFace R d) = labels (dartOrbitFace R d.symm) := by
      apply not_ne_iff.mp
      intro different
      exact absent ((boundary d).mp different)
    change lift (labels (dartOrbitFace R d)) - lift (labels (dartOrbitFace R d.symm)) = 0
    rw [same,sub_self]
  obtain ⟨c,constant⟩ := SignedCycleOrientation.constant rotation p cycle values off_cycle
  have nonempty : p.darts ≠ [] := p.darts_eq_nil.not.mpr cycle.not_nil
  let first := p.darts.head nonempty
  have first_mem : first ∈ p.darts := List.head_mem nonempty
  have first_edge : first.edge ∈ p.edges := List.mem_map_of_mem first_mem
  have different := (boundary first).mpr first_edge
  refine ⟨labels,pure,boundary,labels (dartOrbitFace R first),
    labels (dartOrbitFace R first.symm),different,?_⟩
  intro d member
  have same := (constant first first_mem).trans (constant d member).symm
  change lift (labels (dartOrbitFace R first)) - lift (labels (dartOrbitFace R first.symm)) =
    lift (labels (dartOrbitFace R d)) - lift (labels (dartOrbitFace R d.symm)) at same
  have pair := differences different same
  exact ⟨pair.1.symm,pair.2.symm⟩

end
end FourColor.SourceSignedCycleFilling
