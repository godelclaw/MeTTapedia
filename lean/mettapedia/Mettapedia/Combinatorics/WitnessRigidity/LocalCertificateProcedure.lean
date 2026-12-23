import Mettapedia.Combinatorics.WitnessRigidity.LocalCertificateStages

/-!
# A decision tree with the claimed reads on every input
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.LocalCertificate
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical

namespace Majority
variable {J : Type*} [Fintype J]
variable [DecidableEq J]

def finish (x : Data J) : QueryTree (Index J) Bool Bool 0 :=
  .done (decide (passes J x))

def second (x : Data J) : QueryTree (Index J) Bool Bool (0 + (last J).toList.length) :=
  if tie (Blocks.decode x) then batch x finish (last J).toList
  else .done (decide (passes J x))

def procedure (J : Type*) [Fintype J] [DecidableEq J] :
    QueryTree (Index J) Bool Bool (0 + (last J).toList.length + (first J).toList.length) :=
  batch (fun _ => false) second (first J).toList

theorem proc_spec (z : Data J) :
    ((procedure J).run z = true ↔ passes J z) ∧
    (procedure J).trace z = if tie (Blocks.decode z) then univ else first J := by
  obtain ⟨x,hx,_,hr,ht⟩ :=
    batch_set (fun _ => false) second (first J) z
  have he := stage_one hx
  unfold procedure
  rw [hr,ht]
  by_cases hh : tie (Blocks.decode z)
  · have hh' := he.1.mpr hh
    obtain ⟨y,hy,hy',hr',ht'⟩ := batch_set x finish (last J) z
    have ey : y = z := by
      funext i
      by_cases hi : i ∈ last J
      · exact hy i hi
      have hv : i ∈ first J ∪ last J := by rw [cover]; exact mem_univ _
      exact (hy' i hi).trans (hx _ ((mem_union.mp hv).resolve_right hi))
    simp only [second,hh',hh,ite_true,hr',ht',ey,finish,QueryTree.run,
      QueryTree.trace,union_empty,cover,decide_eq_true_eq,and_self]
  have hn := mt he.1.mp hh
  simp [second,hh,hn,QueryTree.run,QueryTree.trace,he.2 hn]

omit [DecidableEq J] in
theorem depth_exact :
    0 + (last J).toList.length + (first J).toList.length = 3 * (Fintype.card J + 1) := by
  simp only [length_toList,stages.1,stages.2]
  omega

end Majority

end Mettapedia.Combinatorics.WitnessRigidity.LocalCertificate
