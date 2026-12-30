import Mettapedia.Combinatorics.WitnessRigidity.FiberCornerSelected

/-!
# Giving the single-history check its boundary condition
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberCorner
open Finset CrossRead SkipLaw SkipTrace PercentRead FiberMonitor FiberReserve
open scoped Classical

noncomputable section


variable {I B V : Type} [Fintype I] [AddCancelCommMonoid V]
variable {v : I → V} {s : V} {x y z p q : Bits I} {S T U : Finset I} {i j : I}
variable {d : B → Block I} {a c : B} {G : I → I → Prop}

def boundary (G : I → I → Prop) (S : Finset I) := S ∪ S.biUnion (nb G)

theorem inside (G : I → I → Prop) (S : Finset I) : S ⊆ boundary G S :=
  subset_union_left

theorem adjacent (hi : i ∈ S) (hg : G i j) : j ∈ boundary G S :=
  mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_nb.mpr hg⟩)

theorem boundary_size {b : ℕ} (hg : ∀ i, (nb G i).card ≤ b) (S : Finset I) :
    (boundary G S).card ≤ S.card * (b+1) := by
  refine (card_union_le _ _).trans ?_
  have h := (card_biUnion_le (s := S) (t := nb G)).trans
    (sum_le_sum (fun i _ => hg i))
  rw [sum_const,smul_eq_mul] at h
  rw [mul_add,mul_one,add_comm]
  exact Nat.add_le_add_right h _

theorem boundary_legal (hg : ∀ i j, G i j → G j i)
    (hx : Legal G x) (hz : Legal G z)
    (hy : Agrees x y (boundary G S)) (he : ∀ i ∉ S, z i = y i) : Legal G y := by
  intro i j hij hi hj
  by_cases hu : i ∈ S
  · exact hx hij ((hy i (inside G S hu)).symm.trans hi) ((hy j (adjacent hu hij)).symm.trans hj)
  by_cases hv : j ∈ S
  · exact hx hij ((hy i (adjacent hv (hg i j hij))).symm.trans hi)
      ((hy j (inside G S hv)).symm.trans hj)
  exact hz hij ((he i hu).trans hi) ((he j hv).trans hj)

variable [Nonempty B]

theorem one (hg : ∀ i j, G i j → G j i) (h : ∀ z, cell v s z → Pass d z → Legal G z)
    (hx : Selected d v s S x) (hp : Pass d x)
    (hy : ∀ k, Agrees x y ((pad d (boundary G S) k).reads x)) : Legal G y := by
  obtain ⟨z,hz,he⟩ := unchanged (y := y) hx.valid (S := S) (by
    intro i hi hu
    obtain ⟨k,hk⟩ := hx.covered i hi hu
    exact (hy k i (mem_union_left _ hk)).symm)
  have hl := h z hz fun k => (d k).pass x z (by
    intro i hi
    exact (he i (hx.out hi)).trans (hy k i (mem_union_left _ hi))) (hp k)
  obtain ⟨k⟩ := ‹Nonempty B›
  exact boundary_legal hg (h x hx.valid hp) hl (fun _ hi => hy k _ (mem_union_right _ hi)) he

end

end Mettapedia.Combinatorics.WitnessRigidity.FiberCorner
