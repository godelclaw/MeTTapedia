import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderTuple

/-!
# From local cliques to a packing bound for large penalties
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

open Filter Topology SpokeFit PatternRate

variable {X Y K : Type*} {R : X → X → Prop} {c : X → X → ℝ} {a b n m : ℕ}


variable {G : X → X → Prop} {t : ℕ}

variable [Fintype X] [Nonempty X] {k : ℕ}

theorem Penalty.cover (h : Penalty c G t) (ht : 0 < t) (hc : Normal c)
    {F : Finset (Finset X)} (hF : F.card ≤ a) (ha : 0 < a) (hk : 0 < k)
    (hu : ∀ S ∈ F, S.card ≤ k)
    (hh : ∀ S : Finset X, Clique G S → ∃ U ∈ F, S ⊆ U)
    {s : ℝ} (hs : Envelope (alpha (full X) c) s) :
    s^t ≤ 2 * Fintype.card X * ((a*k^t : ℕ) : ℝ) := by
  let L (S : Finset X) := Fintype.piFinset (fun _ : Fin t => S)
  have he (S) (hS : S ∈ F) : (L S).card ≤ k^t := by
    simpa [L,Fintype.card_piFinset] using Nat.pow_le_pow_left (hu S hS) t
  have hd : (F.biUnion L).card ≤ a*k^t := by
    apply (card_biUnion_le.trans (sum_le_sum he)).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hF
  apply h.capacity ht hc hd (by positivity) _ hs
  intro v hv
  have hg : Clique G (univ.image v) := by
    intro x hx y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact hv _ _
  obtain ⟨S,hS,he⟩ := hh _ hg
  exact mem_biUnion.mpr ⟨S,hS,Fintype.mem_piFinset.mpr fun i => he (mem_image_of_mem _ (mem_univ i))⟩

theorem Penalty.cliques (h : Penalty c G t) (ht : 0 < t) (hc : Normal c) (hk : 0 < k)
    (hh : ∀ S : Finset X, Clique G S → S.card ≤ k)
    {s : ℝ} (hs : Envelope (alpha (full X) c) s) :
    s^t ≤ 2 * Fintype.card X * ((2^Fintype.card X * k^t : ℕ) : ℝ) := by
  let F := (univ : Finset X).powerset.filter (Clique G)
  have hF : F.card ≤ 2^Fintype.card X :=
    (card_le_card (filter_subset _ _)).trans_eq (by simp)
  apply h.cover ht hc hF (by positivity) hk _ _ hs
  · exact fun S hu => hh S (mem_filter.mp hu).2
  exact fun S hu => ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hu⟩,Subset.refl _⟩

theorem Penalty.twice (h : Penalty c G t) (ht : 2*Fintype.card X+1 ≤ t)
    (hc : Normal c) (hk : 0 < k) (hh : ∀ S : Finset X, Clique G S → S.card ≤ k)
    {s : ℝ} (hs : Envelope (alpha (full X) c) s) : s ≤ 2*(k : ℝ) := by
  have hp : 0 < t := by omega
  apply le_of_pow_le_pow_left₀ hp.ne' (by positivity)
  apply (h.cliques hp hc hk hh hs).trans
  have he : 2 * Fintype.card X * (2^Fintype.card X * k^t) ≤ (2*k)^t := by
    rw [mul_pow,← mul_assoc]
    apply Nat.mul_le_mul_right
    have hu := Nat.mul_le_mul_right (2^Fintype.card X)
      (Nat.mul_le_mul_left 2 (Nat.lt_two_pow_self (n := Fintype.card X)).le)
    apply hu.trans
    rw [mul_assoc,← pow_add,← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast he
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
