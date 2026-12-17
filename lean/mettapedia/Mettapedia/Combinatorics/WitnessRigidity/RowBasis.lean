import Mettapedia.Combinatorics.WitnessRigidity.IndependentRows

/-!
# A maximal independent set determines all Boolean readings

If two inputs agree on the chosen readings but differ at a new row,
their normalized difference supplies that target while preserving all
earlier targets.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace QuadraticCut

variable {ι : Type*} [DecidableEq ι] {X Y S T x y : Finset ι}
    {a : ι → ι → F} {i j : ι} {d : ι → F}

def read (a : ι → ι → F) (x : Finset ι) (j : ι) : F := ∑ i ∈ x, a j i

theorem dot (a : ι → ι → F) (j : ι) (hx : x ⊆ X) :
    ∑ i ∈ X, a j i * bit F i x = read a x j := by
  simp [bit,mul_ite,sum_ite_mem,inter_eq_right.mpr hx,read]

theorem Free.extend (h : Free a X T) (hx : x ⊆ X) (hy : y ⊆ X)
    (e : ∀ k ∈ T, read a x k = read a y k) (nz : read a x j ≠ read a y j) :
    Free a X (insert j T) := by
  intro d
  obtain ⟨z,t⟩ := h d
  let c := (d j - ∑ i ∈ X, a j i * z i) / (read a x j - read a y j)
  refine ⟨fun i => z i + (bit F i x - bit F i y)*c,?_⟩
  intro k hk
  simp_rw [mul_add,← mul_assoc,mul_sub,sum_add_distrib,← sum_mul,sum_sub_distrib,
    dot a _ hx,dot a _ hy]
  rcases mem_insert.mp hk with rfl|hk
  · unfold c
    rw [mul_div_cancel₀ _ (sub_ne_zero.mpr nz)]
    ring
  rw [e k hk,sub_self,zero_mul,add_zero,t k hk]

theorem maximal (a : ι → ι → F) (X Y : Finset ι) :
    ∃ T ⊆ Y, Free a X T ∧ ∀ x ⊆ X, ∀ y ⊆ X,
      (∀ k ∈ T, read a x k = read a y k) → ∀ j ∈ Y, read a x j = read a y j := by
  classical
  let W := Y.powerset.filter (Free a X)
  have ne : W.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),fun _ => ⟨0,by simp⟩⟩⟩
  obtain ⟨T,ht,big⟩ := exists_max_image W Finset.card ne
  obtain ⟨sub,free⟩ := mem_filter.mp ht
  have t := mem_powerset.mp sub
  refine ⟨T,t,free,?_⟩
  intro x hx y hy e j hj
  by_contra nz
  have u := big (insert j T) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hj t),
    free.extend hx hy e nz⟩)
  rw [card_insert_of_notMem (fun hj => nz (e _ hj))] at u
  omega

/-- Average agreement on arbitrary subsets of the selected rows. -/
theorem Free.agreement (h : Free a X T) (d : ι → F) :
    (∑ x ∈ X.powerset, (2:ℕ)^(T.filter fun j => read a x j = d j).card) *
      2^T.card ≤ 2^X.card * 3^T.card := by
  have mask (x) : (2:ℕ)^(T.filter fun j => read a x j = d j).card =
      ∑ S ∈ T.powerset, if ∀ j ∈ S, read a x j = d j then 1 else 0 := by
    rw [← card_powerset,← card_filter]
    congr 1
    ext S
    simp [subset_iff]
    grind
  have flip (S : Finset ι) : (∑ x ∈ X.powerset, if ∀ j ∈ S, read a x j = d j then 1 else 0 : ℕ) =
      (fiber a X S d).card := by rw [← card_filter]; rfl
  simp_rw [mask]
  rw [sum_comm]
  simp_rw [flip]
  rw [sum_mul]
  have estimate (S) (hs : S ∈ T.powerset) :
      (fiber a X S d).card * 2^T.card ≤ 2^X.card * 2^(T.card-S.card) := by
    have le := mem_powerset.mp hs
    have u := Nat.mul_le_mul_right (2^(T.card-S.card)) ((h.sub le).solutions d)
    rwa [mul_assoc,← pow_add,Nat.add_sub_of_le (card_le_card le)] at u
  apply (sum_le_sum estimate).trans
  rw [← mul_sum]
  have eq : ∑ S ∈ T.powerset, (2:ℕ)^(T.card-S.card) = 3^T.card := by
    rw [sum_powerset_apply_card (fun r => (2:ℕ)^(T.card-r))]
    simpa [smul_eq_mul,mul_comm] using (add_pow (1:ℕ) 2 T.card).symm
  rw [eq]

end QuadraticCut

end Mettapedia.Combinatorics.WitnessRigidity
