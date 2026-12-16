import Mettapedia.Combinatorics.WitnessRigidity.MinimumReadings
import Mettapedia.Combinatorics.WitnessRigidity.Pools

/-!
# Exact query cost with one nonuniform bit

Give bit j odds two to one and all remaining bits fair odds. The
unnormalized weight is the known support size plus the marginal count.
The two tasks have the same query complexity.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Y B C S x y : Finset ι}
  {a i j : ι} {k : ℕ}
variable {u : ι} {U T : Finset ι}
variable {f : Finset ι → F} {z : Finset ι}

namespace Hidden

def tilt (j i : ι) (b : F) : ℕ := if i = j ∧ b = 1 then 2 else 1

theorem mass_tilt (x : Finset ι) (j : ι) :
    mass (tilt j) x = 1 + if j ∈ x then 1 else 0 := by
  rw [mass,prod_eq_single_of_mem j (mem_univ _) (fun i _ h => by simp [tilt,h])]
  by_cases hj : j ∈ x <;> simp [tilt,hj,bit]

theorem Minimum.tilted (h : Minimum Y f) (j : ι) :
    partition (models f) (tilt j) = 2^Y.card + onCount f j := by
  have he : (models f).card = 2^Y.card := h.weight_eq
  unfold partition onCount
  simp_rw [mass_tilt]
  rw [sum_add_distrib,card_filter,sum_const,nsmul_eq_mul,he,mul_one,Nat.cast_id]

theorem tilted_queries_iff (ha : a ∈ Y) (hu : u ∉ Y) (hj : j ∈ Yᶜ.erase u) :
    (∃ t : QueryTree (Finset ι) F ℕ k,
      ∀ f, Minimum Y f → t.run f = partition (models f) (tilt j)) ↔
      2^(Yᶜ.card - 2) ≤ k := by
  rw [← exact_queries_iff ha hu hj]
  constructor
  · rintro ⟨t,ht⟩
    refine ⟨t.map (· - 2^Y.card),fun f hf => ?_⟩
    rw [QueryTree.run_map,ht _ hf,hf.tilted,Nat.add_sub_cancel_left]
  · rintro ⟨t,ht⟩
    refine ⟨t.map (2^Y.card + ·),fun f hf => ?_⟩
    rw [QueryTree.run_map,ht _ hf,hf.tilted]

theorem randomized_tilted_queries {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (ha : a ∈ Y) (hu : u ∉ Y) (hj : j ∈ Yᶜ.erase u)
    (t : Ω → QueryTree (Finset ι) F ℕ k)
    (correct : ∀ f, Minimum Y f → 2 * Fintype.card Ω ≤
      3 * (univ.filter fun s => (t s).run f = partition (models f) (tilt j)).card) :
    2^(Yᶜ.card - 2) ≤ 3 * k := by
  apply randomized_marginal_queries ha hu hj (fun s => (t s).map (· - 2^Y.card))
  intro f hf
  apply le_trans (correct _ hf)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro s hs
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [QueryTree.run_map,(mem_filter.mp hs).2,hf.tilted,Nat.add_sub_cancel_left]

end Hidden

end Mettapedia.Combinatorics.WitnessRigidity
