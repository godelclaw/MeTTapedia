import Mettapedia.Combinatorics.WitnessRigidity.LocalCertificateRelabel

/-!
# A single cylinder tests the converse

Ask its defining coordinates first. Fall back to an arbitrary correct
tree on a mismatch. Only solvability of the source task is needed.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.LocalCertificate
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical
namespace Cylinder
variable {I V O B : Type*} {k : ℕ}
variable {R : (I → V) → O → Prop} {S : (I → V) → B → Prop}
variable [DecidableEq I]

theorem realize {t : QueryTree I V O k} (ht : Solves R t)
    {x : I → V} {s : Finset I} (h : Ready R x s) :
    ∃ u : QueryTree I V O (k + s.toList.length), Solves R u ∧ u.trace x = s := by
  obtain ⟨a,ha⟩ := h
  let next := fun z : I → V => if z = x then QueryTree.done a else t
  refine ⟨batch x next s.toList,?_,?_⟩
  · intro y
    obtain ⟨z,hz,_,he,_⟩ := batch_set x next s y
    rw [he]
    by_cases h : z = x
    · subst z
      simpa [next,QueryTree.run] using ha y hz
    simpa [next,h] using ht y
  obtain ⟨z,hz,hz',_,he⟩ := batch_set x next s x
  have hh : z = x := funext fun i => if hi : i ∈ s then hz _ hi else hz' _ hi
  simp [he,hh,next,QueryTree.trace]

theorem all_trees [Nonempty B] {t : QueryTree I V O k} (ht : Solves R t) :
    Transfers R S ↔ ∀ {n : ℕ} (u : QueryTree I V O n), Solves R u →
      ∃ v : QueryTree I V B n, Relabels u v ∧ Solves S v := by
  refine ⟨fun ha {_} _ hu => transfer ha hu,?_⟩
  intro h x s hx
  obtain ⟨u,hu,he⟩ := realize ht hx
  obtain ⟨v,hv,hs⟩ := h u hu
  rw [← he,hv.trace x]
  refine ⟨v.run x,fun y hy => ?_⟩
  rw [v.indistinguishable hy]
  exact hs y

end Cylinder

end Mettapedia.Combinatorics.WitnessRigidity.LocalCertificate
