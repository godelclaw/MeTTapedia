import Mettapedia.Combinatorics.WitnessRigidity.CircuitDirect

/-!
# Maximizing excess over simultaneous tests
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Circuit

open Observation

open Access
variable {B L : Type*} [Fintype L] [DecidableEq L] [DecidableEq B]
  {c : ℕ} {w : B → ℕ} {S : Finset (B × L)}

def charge (w : B → ℕ) (S : Finset (B × L)) (b : B) :=
  2 * #(traceRow S b) - (Fintype.card L + w b)

theorem deficit {B : Type*} [Fintype B] (u v : B → ℕ) :
    (∀ T : Finset B, ∑ b ∈ T, u b ≤ (∑ b ∈ T, v b)+c) ↔
      ∑ b, (u b - v b) ≤ c := by
  classical
  constructor
  · intro h
    let T := univ.filter (fun b => v b < u b)
    have t : ∑ b ∈ T, (u b-v b) = ∑ b, (u b-v b) :=
      sum_subset (subset_univ T) (by
        intro b _ m
        simp [T] at m
        omega)
    rw [← t]
    have eq : ∑ b ∈ T, u b = (∑ b ∈ T, (u b-v b)) + ∑ b ∈ T, v b := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun b hb => (Nat.sub_add_cancel (mem_filter.mp hb).2.le).symm
    have := h T
    omega
  intro h T
  have sm : ∑ b ∈ T, (u b-v b) ≤ c :=
    (sum_le_sum_of_subset (subset_univ T)).trans h
  calc
    _ ≤ ∑ b ∈ T, (v b + (u b-v b)) := sum_le_sum fun b _ => by omega
    _ ≤ _ := by rw [sum_add_distrib]; omega

theorem rows_sum (T : Finset B) (S : Finset (B × L)) :
    #(S ∩ T ×ˢ univ) = ∑ b ∈ T, #(traceRow S b) := by
  let R (b : B) := S ∩ row L b
  have mem (a b : B) (i : L) : (b,i) ∈ R a ↔ (b,i) ∈ S ∧ a=b := by
    simp only [R,row,mem_inter,mem_map,mem_univ,true_and]
    exact and_congr_right fun _ => ⟨by rintro ⟨_,h⟩; exact (Prod.mk.inj h).1,
      by rintro rfl; exact ⟨i,rfl⟩⟩
  have eq : S ∩ T ×ˢ univ = T.biUnion R := by
    ext ⟨b,i⟩
    simp only [mem_biUnion,mem,mem_inter,mem_product,mem_univ,and_true]
    exact ⟨fun h => ⟨_,h.2,h.1,rfl⟩,by rintro ⟨_,h,t,rfl⟩; exact ⟨t,h⟩⟩
  have dis : (T : Set B).PairwiseDisjoint R := by
    intro b _ a _ ne
    rw [Function.onFun,Finset.disjoint_left]
    rintro ⟨j,i⟩ t u
    exact ne (((mem _ _ _).mp t).2.trans ((mem _ _ _).mp u).2.symm)
  simp_rw [eq,card_biUnion dis,trace_size,R]

end Circuit
end Mettapedia.Combinatorics.WitnessRigidity
