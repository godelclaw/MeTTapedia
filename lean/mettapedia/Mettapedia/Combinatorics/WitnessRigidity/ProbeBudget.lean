import Mettapedia.Combinatorics.WitnessRigidity.LeastAffine

/-!
# Exchange volumes and coefficient budgets

The affine costs and the counting lower bounds are expressed by
the volumes of balls and shells in the Johnson graph.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LocalMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x z S T : Finset ι} {i : ι} {k m n : ℕ}
variable {D : Finset ι} {a b : ℕ}
variable {r : ℕ}

def shell (D : Finset ι) (a r : ℕ) :=
  (Icc a r).biUnion fun i => grid D i i

def volume_between (d m a r : ℕ) := ∑ i ∈ Icc a r, d.choose i * m.choose i

theorem shell_mem : T ∈ shell D a r ↔ ∃ k, a ≤ k ∧ k ≤ r ∧ T ∈ grid D k k := by
  simp only [shell,mem_biUnion,mem_Icc,and_assoc]

theorem shell_card (D : Finset ι) (a r : ℕ) :
    (shell D a r).card = volume_between D.card Dᶜ.card a r := by
  have dis : (↑(Icc a r : Finset ℕ) : Set ℕ).PairwiseDisjoint (fun i => grid D i i) := by
    apply Finset.pairwiseDisjoint_iff.mpr
    rintro i _ j _ ⟨x,hx⟩
    obtain ⟨p,q⟩ := mem_inter.mp hx
    exact (grid_mem.mp p).1.symm.trans (grid_mem.mp q).1
  simp only [shell,card_biUnion dis,grid_card,volume_between]

theorem affine_card (D : Finset ι) (pos : 2 ≤ r) :
    (affine_probes D r).card =
      volume_between D.card Dᶜ.card 1 r + (D.card + D.card.choose 2 * Dᶜ.card) := by
  have eq : affine_probes D r = shell D 1 r ∪ (grid D 1 0 ∪ grid D 2 1) := by
    ext T
    rw [affine_iff pos,top_iff,mem_union,mem_union,shell_mem]
  have no : Disjoint (shell D 1 r) (grid D 1 0 ∪ grid D 2 1) := by
    apply disjoint_left.mpr
    intro x h g
    obtain ⟨k,_,_,v⟩ := shell_mem.mp h
    simp only [mem_union,grid_mem] at g v
    omega
  have diff : Disjoint (grid D 1 0) (grid D 2 1) := by
    simp only [disjoint_left,grid_mem]
    intros
    omega
  rw [eq,card_union_of_disjoint no,card_union_of_disjoint diff,shell_card,grid_card,grid_card]
  simp

theorem exchange_miss (h : T ∈ shell D 2 r) :
    Sparse D r (swapped D T) ∧ coefficient (swapped D T) D = 1 ∧
      swapped D T D = 1 ∧ weight (monomial F D) ≠ weight (swapped D T) := by
  obtain ⟨k,p,b,m⟩ := shell_mem.mp h
  have n := missing (grid_mem.mp m).2 (by omega)
  refine ⟨swap_sparse m (by omega) b,(exchange_lead m (by omega)).2.1,
    by simp [swapped,monomial,n],?_⟩
  have w := exchange_weight m
  rw [monomial_weight]
  intro eq
  rw [← eq] at w
  have x := Nat.mul_le_mul_right (2^Dᶜ.card)
    (Nat.pow_le_pow_right (by decide : 0 < 2) p)
  have := base_weight D
  linarith

theorem count_budget (pos : 2 ≤ r) (t : QueryTree (Finset ι) F ℕ k)
    (correct : ∀ f, Sparse D r f → coefficient f D = 1 → f D = 1 →
      t.run (coefficient f) = weight f) :
    volume_between D.card Dᶜ.card 2 r ≤ k := by
  rw [← shell_card]
  refine le_trans (card_le_card ?_) (t.trace_bound (coefficient (monomial F D)))
  intro T ht
  obtain ⟨s,c,v,ne⟩ := exchange_miss ht
  by_contra n
  apply ne
  rw [← correct _ s c v,← correct _ (instance_sparse (minimum_instance D) pos)
    (minimum_restricted D).2.1 (by simp [monomial])]
  exact t.indistinguishable fun S hs =>
    (invisible D (show T ≠ S from fun e => n (e.symm ▸ hs))).symm

theorem random_budget {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (pos : 2 ≤ r) (t : Ω → QueryTree (Finset ι) F ℕ k)
    (correct : ∀ f, Sparse D r f → coefficient f D = 1 → f D = 1 →
      2 * Fintype.card Ω ≤ 3 * (univ.filter fun s => (t s).run (coefficient f) = weight f).card) :
    volume_between D.card Dᶜ.card 2 r ≤ 2*k := by
  rw [← shell_card]
  refine QueryTree.star_two_thirds t _ (coefficient (monomial F D))
    (fun T => coefficient (swapped D T)) ?_ _ (fun T => weight (swapped D T))
    (fun _ h => (exchange_miss h).2.2.2)
    (correct _ (instance_sparse (minimum_instance D) pos) (minimum_restricted D).2.1
      (by simp [monomial])) ?_
  · intro S T U _ _ ht hu
    have a : T = S := Classical.byContradiction fun n => ht (invisible D n).symm
    have b : U = S := Classical.byContradiction fun n => hu (invisible D n).symm
    exact a.trans b.symm
  intro T h
  obtain ⟨s,c,v,_⟩ := exchange_miss h
  exact correct _ s c v

theorem layers_card (D : Finset ι) (r : ℕ) :
    (layers D r 1).card = volume_between D.card (Dᶜ.card+1) 1 r := by
  let row (k : ℕ) := grid D k k ∪ grid D k (k-1)
  have size (k : ℕ) (hk : k ∈ Icc 1 r) :
      (row k).card = D.card.choose k * (Dᶜ.card+1).choose k := by
    obtain ⟨p,_⟩ := mem_Icc.mp hk
    have d : Disjoint (grid D k k) (grid D k (k-1)) := by
      simp only [disjoint_left,grid_mem]
      intros
      omega
    unfold row
    rw [card_union_of_disjoint d,grid_card,grid_card,← Nat.mul_add]
    cases k with
    | zero => omega
    | succ k =>
      rw [Nat.choose_succ_succ,Nat.succ_sub_one]
      exact congrArg (D.card.choose (k+1) * ·) (add_comm _ _)
  have first {T : Finset ι} {k : ℕ} (u : T ∈ row k) : (D \ T).card = k := by
    simp only [row,mem_union,grid_mem] at u
    tauto
  have dis : (↑(Icc 1 r : Finset ℕ) : Set ℕ).PairwiseDisjoint row := by
    apply Finset.pairwiseDisjoint_iff.mpr
    rintro i _ j _ ⟨x,hx⟩
    exact (first (T := x) (mem_inter.mp hx).1).symm.trans (first (T := x) (mem_inter.mp hx).2)
  have eq : layers D r 1 = (Icc 1 r).biUnion row := by
    ext x
    rw [layers_mem,mem_biUnion]
    have := sizes D x
    constructor
    · rintro ⟨n,l,u,v⟩
      have z := card_pos.mpr (sdiff_nonempty.mpr
        (show ¬D ⊆ x from fun s => n (eq_of_subset_of_card_le s u).symm))
      refine ⟨(D \ x).card,mem_Icc.mpr ⟨z,l⟩,?_⟩
      by_cases good : x.card = D.card
      · exact mem_union_left _ (grid_mem.mpr ⟨rfl,card_sdiff_comm good⟩)
      exact mem_union_right _ (grid_mem.mpr ⟨rfl,by omega⟩)
    rintro ⟨k,hk,h⟩
    have := mem_Icc.mp hk
    have p := first (T := x) h
    have n : x ≠ D := fun e => missing p (by omega) e.symm.subset
    simp only [row,mem_union,grid_mem] at h
    exact ⟨n,by omega,by omega,by omega⟩
  rw [eq,card_biUnion dis,volume_between]
  exact sum_congr rfl size

theorem signed_budget (D : Finset ι) (c : F) (pos : 2 ≤ r)
    (bound : volume_between D.card (Dᶜ.card+1) 1 r ≤ k) :
    ∃ t : QueryTree (Finset ι) F (Finset ι → F) k,
      ∀ f, Sparse D r f ∧ coefficient f D = c → t.run (coefficient f) = f := by
  rw [← layers_card] at bound
  exact QueryTree.determine _ coefficient (layers D r 1) bound
    (fun _ _ p q => signed_recovery p.1 q.1 pos (p.2.trans q.2.symm))

end LocalMoments

end Mettapedia.Combinatorics.WitnessRigidity
