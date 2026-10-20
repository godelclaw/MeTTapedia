import MettapediaFourColor.JointWheelQuotient
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Exterior paths for separated simultaneous wheel contractions

Each wheel has an actual connected open boundary. Distinct contracted
clusters are neither incident nor adjacent. A boundary path of any one
wheel therefore avoids every contracted cluster. Projecting ambient paths
onto these boundaries proves connectedness of the entire common exterior.
The statement concerns geometric paths and uses no colouring or minimality.
-/

namespace FourColor.JointWheelExterior

open SimpleGraph MatchedWheelOccurrence JointWheelQuotient

universe u v

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type u} {I : Type v} {G : SimpleGraph V}
  (P : I → Data G) (separated : Separated P)

def outside : Set V := {x | ∀ i, x ∉ (P i).cluster}

def boundary (i : I) : Set V :=
  {x | x ∉ (P i).cluster ∧ ∃ y ∈ (P i).cluster, G.Adj y x}

def NoCross : Prop := ∀ i j, i ≠ j →
  ∀ x ∈ (P i).cluster, ∀ y ∈ (P j).cluster, ¬ G.Adj x y

variable (apart : NoCross P)

include apart in
theorem boundary_outside (i : I) : boundary P i ⊆ outside P := by
  rintro x ⟨own, y, hy, edge⟩ j other
  by_cases equal : i = j
  · subst j; exact own other
  · exact apart i j equal y hy x other edge

include separated in
theorem free_outside (i : I) (j : Fin ((P i).n + 2)) :
    (P i).free j ∈ outside P := by
  intro k other
  have equal := index_eq_of_support P separated ((P i).free_mem_support j)
    ((P k).cluster_subset_support other)
  subst k
  exact (P i).free_not_cluster j other

def root (i : I) : outside P := ⟨(P i).free 0, free_outside P separated i 0⟩

def boundaryRoot (i : I) : boundary P i :=
  ⟨(P i).free 0, (P i).free_not_cluster 0,
    (P i).petal 0, (P i).petal_mem_cluster 0, (P i).free_adj 0⟩

def boundaryInclusion (i : I) : G.induce (boundary P i) →g G.induce (outside P) where
  toFun x := ⟨x.val, boundary_outside P apart i x.property⟩
  map_rel' edge := edge

include apart in
theorem boundary_reaches (connected : ∀ i, (G.induce (boundary P i)).Connected)
    (i : I) (x : boundary P i) :
    (G.induce (outside P)).Reachable
      ⟨x.val, boundary_outside P apart i x.property⟩ (root P separated i) :=
  (connected i).preconnected x (boundaryRoot P i) |>.map (boundaryInclusion P apart i)

def project (x : V) : outside P :=
  if member : ∃ i, x ∈ (P i).cluster then root P separated member.choose
  else ⟨x, by simpa only [outside, Set.mem_ofPred_eq, not_exists] using member⟩

theorem project_inside (i : I) {x : V} (member : x ∈ (P i).cluster) :
    project P separated x = root P separated i := by
  classical
  have found : ∃ j, x ∈ (P j).cluster := ⟨i, member⟩
  have chosen : found.choose = i := index_eq_of_cluster P separated found.choose_spec member
  simp only [project, dite_eq_left found]
  exact congrArg (root P separated) chosen

theorem project_outside (x : outside P) : project P separated x.val = x := by
  classical
  have missing : ¬ ∃ i, x.val ∈ (P i).cluster := by
    rintro ⟨i, hi⟩; exact x.property i hi
  simp only [project, dite_eq_right missing]

include apart in
theorem project_adjacent (connected : ∀ i, (G.induce (boundary P i)).Connected)
    {x y : V} (edge : G.Adj x y) :
    (G.induce (outside P)).Reachable (project P separated x) (project P separated y) := by
  classical
  by_cases first : ∃ i, x ∈ (P i).cluster
  · obtain ⟨i, hi⟩ := first
    rw [project_inside P separated i hi]
    by_cases second : ∃ j, y ∈ (P j).cluster
    · obtain ⟨j, hj⟩ := second
      have equal : i = j := by
        by_contra different
        exact apart i j different x hi y hj edge
      subst j
      rw [project_inside P separated i hj]
    · have hy : y ∈ outside P := by simpa only [outside, Set.mem_ofPred_eq, not_exists] using second
      rw [show project P separated y = ⟨y, hy⟩ from project_outside P separated ⟨y, hy⟩]
      exact (boundary_reaches P separated apart connected i
        ⟨y, hy i, x, hi, edge⟩).symm
  · have hx : x ∈ outside P := by simpa only [outside, Set.mem_ofPred_eq, not_exists] using first
    rw [show project P separated x = ⟨x, hx⟩ from project_outside P separated ⟨x, hx⟩]
    by_cases second : ∃ j, y ∈ (P j).cluster
    · obtain ⟨j, hj⟩ := second
      rw [project_inside P separated j hj]
      exact boundary_reaches P separated apart connected j ⟨x, hx j, y, hj, edge.symm⟩
    · have hy : y ∈ outside P := by simpa only [outside, Set.mem_ofPred_eq, not_exists] using second
      rw [show project P separated y = ⟨y, hy⟩ from project_outside P separated ⟨y, hy⟩]
      exact (show (G.induce (outside P)).Adj ⟨x, hx⟩ ⟨y, hy⟩ from edge).reachable

include separated apart in
/-- A connected open boundary for each separated piece supplies the
connected exterior needed by the one simultaneous map operation. -/
theorem connected (ambient : G.Connected)
    (boundaries : ∀ i, (G.induce (boundary P i)).Connected)
    (inhabited : Nonempty (outside P)) : (G.induce (outside P)).Connected := by
  have follow {x y : V} (walk : G.Walk x y) :
      (G.induce (outside P)).Reachable (project P separated x) (project P separated y) := by
    induction walk with
    | nil => exact .refl _
    | cons edge tail ih => exact (project_adjacent P separated apart boundaries edge).trans ih
  let := inhabited
  refine ⟨fun x y => ?_⟩
  obtain ⟨walk⟩ := ambient.preconnected x.val y.val
  simpa only [project_outside] using follow walk

end
end FourColor.JointWheelExterior
