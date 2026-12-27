import Mettapedia.Combinatorics.WitnessRigidity.MaskUniqueTour

/-!
# Each family has a permutation whose cycles are exactly its blocks
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MaskUnique
open Finset OrderedBlocks BlockMobius Equiv CycleMask
open scoped Classical

variable {I : Type*} [DecidableEq I] [Fintype I]

noncomputable section

variable {p q : Parts I} {σ : Perm I}

theorem sample (h : p ∈ families I) : ∃ σ : Perm I, tours p σ := by
  induction p using Finset.induction_on with
  | empty => exact ⟨1,by simp [tours,cover]⟩
  | @insert b p a ih =>
    obtain ⟨v,d⟩ := member.mp h
    obtain ⟨σ,e,t⟩ := single (b := b) (block.mp (v (mem_insert_self _ _))).2.2
    have in_p : p ∈ families I :=
      member.mpr ⟨(subset_insert _ _).trans v,fun i hi j hj =>
        d _ (mem_insert_of_mem hi) _ (mem_insert_of_mem hj)⟩
    obtain ⟨τ,r,g⟩ := ih in_p
    have z : Disjoint b (cover p) := by
      apply disjoint_left.mpr
      intro i hi u
      obtain ⟨c,k,y⟩ := covered.mp u
      have ne : b ≠ c := fun x => a (x ▸ k)
      exact disjoint_left.mp (d b (mem_insert_self _ _) c (mem_insert_of_mem k) ne) hi y
    have o : σ.Disjoint τ := Perm.disjoint_iff_disjoint_support.mpr (by rw [e,r]; exact z)
    refine ⟨σ * τ,?_,?_⟩
    · rw [o.support_mul,e,r,cover,cover,biUnion_insert]
      rfl
    intro c k
    rcases mem_insert.mp k with rfl|u
    · exact agree t (fun i hi => by rw [Perm.mul_apply,pointwise r (disjoint_left.mp z hi)])
    apply agree (g _ u)
    intro i hi
    rw [Perm.mul_apply]
    exact pointwise e (disjoint_left.mp z.symm (covered.mpr ⟨c,u,(g c u).1 i hi⟩))

omit [Fintype I] [DecidableEq I] in
theorem inside {b c : Finset I} (a : orbit b σ) (v : stable σ c) {i : I} (hb : i ∈ b)
    (hc : i ∈ c) : b ⊆ c := by
  intro j hj
  obtain ⟨k,e⟩ := a.2 i hb j hj
  rw [← e]
  clear e
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [pow_succ',Perm.mul_apply]
    exact v _ ih

end

end Mettapedia.Combinatorics.WitnessRigidity.MaskUnique
