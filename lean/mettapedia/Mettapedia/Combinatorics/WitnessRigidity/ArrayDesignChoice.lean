import Mettapedia.Combinatorics.WitnessRigidity.ArrayDesignTail

/-!
# Greedy embedding in a complete graph with prescribed difference classes
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayDesign
open Finset
open scoped Classical

noncomputable section

variable {F I J : Type} [Field F] [Fintype F]
variable {A C T U : Finset F} {x y a b u t : F}
variable {p q r n m d e k l v : ℕ} {S : Finset I}


structure Template (d : ℕ) (R : I → I → Finset F) : Prop where
  regular : ∀ i j, Regular d (R i j)
  reverse : ∀ i j z, z ∈ R i j → -z ∈ R j i

variable {R : I → I → Finset F}

theorem Template.step (h : Template d R) (hd : 0 < d) (i : I)
    (hs : S.card ≤ v) (hk : k ≤ v)
    (hp : v*d^(2*v+2) < Fintype.card F)
    (Y : I → Finset F) (hy : ∀ j ∈ insert i S, Fintype.card F ≤ d^k * (Y j).card) :
    ∃ x ∈ Y i, ∀ j ∈ S, Fintype.card F ≤
      d^(k+1) * (neighbors (R i j) (Y j) x).card := by
  let B := S.biUnion fun j => bad d (R i j) (Y j)
  have hc : B.card ≤ S.card*d^(k+2) := calc
    _ ≤ ∑ j ∈ S, (bad d (R i j) (Y j)).card := card_biUnion_le
    _ ≤ ∑ _j ∈ S, d^(k+2) := sum_le_sum fun j hj =>
      (h.regular i j).small (hy j (mem_insert_of_mem hj))
    _ = _ := by simp
  have hh : d^k * B.card < d^k * (Y i).card := calc
    _ ≤ d^k * (S.card*d^(k+2)) := Nat.mul_le_mul_left _ hc
    _ = S.card*d^(k+(k+2)) := by rw [pow_add d k (k+2)]; ring
    _ ≤ v*d^(2*v+2) := Nat.mul_le_mul hs (Nat.pow_le_pow_right hd (by omega))
    _ < _ := hp.trans_le (hy i (mem_insert_self ..))
  obtain ⟨x,hx,hb⟩ := exists_mem_notMem_of_card_lt_card (lt_of_mul_lt_mul_left' hh)
  refine ⟨x,hx,fun j hj => (hy j (mem_insert_of_mem hj)).trans ?_⟩
  rw [pow_succ, mul_assoc]
  refine Nat.mul_le_mul_left _ (le_of_not_gt fun hh' => hb ?_)
  exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_univ _,hh'⟩⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayDesign
