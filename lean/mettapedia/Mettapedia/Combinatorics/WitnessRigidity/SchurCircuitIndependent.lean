import Mettapedia.Combinatorics.WitnessRigidity.SchurCircuitRigidity

/-!
# Every proper subset of the circuit is independent
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C D E H S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

theorem Circuit.rank (p : Circuit o w A) : Fintype.card I ≤ Rank A + 1 := by
  have sub : perp (1 : I → ℚ) A ≤ span ℚ {w} := by
    intro x hx
    apply mem_span_singleton.mpr
    have r : Relation x A := by
      intro y hy
      have z := mem_perp.mp hx y hy
      rwa [tally_mul,one_mul] at z
    exact ⟨_,(p.unique r).symm⟩
  have ne : w ≠ 0 := fun eq => p.nz o (congrFun eq o)
  have le := mono sub
  rw [Rank,Rank,finrank_span_singleton ne] at le
  rw [← perp_rank (w := (1 : I → ℚ)) (fun _ => one_ne_zero) A]
  exact Nat.add_le_add_left le _

theorem Circuit.free (p : Circuit o w A) (outside : i ∉ s) : Free A s := by
  have full : Free A (Ordinary i) := by
    have low : ¬Detect A (Ordinary i) i := by
      rintro ⟨x,hx,n⟩
      obtain ⟨m,z⟩ := mem_cut.mp hx
      have k := p.rel x m
      rw [tally_sum,sum_eq_single_of_mem i (mem_univ _) (fun j _ h =>
        by rw [z j (ordinary_iff.mpr h),mul_zero])] at k
      exact mul_ne_zero (p.nz i) n k
    have q := dim_eq_of_depend low
    rw [ordinary_all,dim_univ] at q
    apply le_antisymm (dim_card _ _)
    have r := p.rank
    have n := ordinary_size i
    omega
  exact full.sub (fun j m => ordinary_iff.mpr (fun e => outside (e ▸ m)))

theorem Shortest.pair_connected (p : Shortest o w A B C D E) : Connected (A*B) := by
  have h := p.circuit.connected
  rw [← mul_assoc] at h
  exact h.left

theorem Shortest.triple_connected (p : Shortest o w A B C D E) : Connected (A*(B*C)) := by
  have h := p.circuit.connected
  rw [← mul_assoc B C,← mul_assoc] at h
  exact h.left

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
