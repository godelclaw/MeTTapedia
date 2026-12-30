import Mettapedia.Combinatorics.WitnessRigidity.ArraySpreadReady

/-!
# Pair coverage including the diagonal as a baseline
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
open Finset Module
open scoped Classical

noncomputable section

variable {I J K : Type} {S T U V W X Y : Finset J} {i j : I} {x y : J}
variable {d n m t k r a b h l q p u v s : ℕ} {G H A B : Finset I} {Z F : I → Finset J}


open Real Filter Topology
variable {x y a c α β D C : ℝ} {M N W : ℕ → ℕ} {X Y : ℕ → ℝ}


structure Demand (n m u : ℕ) : Prop where
  paid : Necessary n m u
  pair : n^2 ≤ m*u^2

theorem demand [Fintype J] (hi : Set.InjOn Z G) (hz : Meeting G Z)
    (hw : ∀ x, degree G Z x ≤ u) : Demand G.card (Fintype.card J) u := by
  refine ⟨fun _ _ _ l ht hp hd => joint hi hz hw ht hp hd l,?_⟩
  have hh : G.card^2 ≤ overlap G G Z Z := by
    have hc (i) (hi : i ∈ G) (j) (hj : j ∈ G) : 1 ≤ (Z i ∩ Z j).card := by
      obtain ⟨x,hx,hy⟩ := hz i hi j hj
      exact card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩
    simpa [sq,overlap] using sum_le_sum fun i hi => sum_le_sum (hc i hi)
  apply hh.trans
  rw [overlap_eq]
  simpa only [sq,sum_const,card_univ,smul_eq_mul] using
    sum_le_sum (s := univ) fun x _ => Nat.mul_le_mul (hw x) (hw x)

theorem Demand.mono (h : Demand n m u) (hn : 0 < n) (hm : m ≤ k) : Demand n k u := by
  have hp : 0 < m := Nat.pos_of_ne_zero fun he => by
    have := h.pair
    simp [he,hn.ne'] at this
  exact ⟨fun _ _ _ l ht hp' hd => (h.paid _ _ _ l (hm.trans_lt ht) hp' hd).mono hp hm,
    h.pair.trans (Nat.mul_le_mul_right _ hm)⟩

theorem Demand.baseline (h : Demand n m u) (hw : 0 < u) (hx : 0 < x)
    (he : x*u = n) : 1 ≤ (m:ℝ)/x^2 := by
  have hh : (n:ℝ)^2 ≤ (m:ℝ)*u^2 := by exact_mod_cast h.pair
  rw [← he,mul_pow] at hh
  rw [le_div_iff₀ (by positivity : 0 < x^2),one_mul]
  exact le_of_mul_le_mul_right hh (by positivity)

end

end Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
