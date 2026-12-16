import Mettapedia.Combinatorics.WitnessRigidity.Spin

/-!
# Contracting a pair of signs

A symmetric matrix with zero diagonal records the effect of every
single sign reversal. The chosen normalization is the negative of
the ordinary off-diagonal coefficient. A contraction sets sᵢ = e·sⱼ
while keeping all variables in the ambient cube. In this way all
support fractions have the same denominator.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Spin
open scoped symmDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {i j k : ι} {x : Finset ι}
variable {f g : Finset ι → F} {A B : ι → ι → F} {e : F} {S T : Finset ι}

structure Quadratic (f : Finset ι → F) (A : ι → ι → F) : Prop where
  symm : ∀ i j, A i j = A j i
  diag : ∀ i, A i i = 0
  diff : ∀ i x, f x - f (turn i x) = spin i x * linear (A i) x

def vertices (A : ι → ι → F) := univ.filter (fun i => (active (A i)).Nonempty)

omit [DecidableEq ι] in
theorem mem_vertices : i ∈ vertices A ↔ ∃ j, A i j ≠ 0 := by
  simp [vertices,active,Finset.Nonempty]

def contract (f : Finset ι → F) (A : ι → ι → F) (i j : ι) (e : F) (x : Finset ι) :=
  f x + (spin i x - e * spin j x) * linear (A i) x

def merge (A : ι → ι → F) (i j : ι) (e : F) (k l : ι) :=
  if k = i ∨ l = i ∨ k = l then 0
  else if k = j then A j l + e * A i l
  else if l = j then A k j + e * A k i
  else A k l

omit [Fintype ι] in
theorem merge_rest (ki : k ≠ i) (kj : k ≠ j) {l : ι} (li : l ≠ i) (lj : l ≠ j)
    (diag : ∀ a, A a a = 0) : merge A i j e k l = A k l := by
  by_cases h : k = l <;> simp [merge,h,ki,kj,li,lj,diag]

omit [Fintype ι] in
theorem merge_kept (ne : i ≠ j) (ki : k ≠ i) (kj : k ≠ j) :
    merge A i j e j k = A j k + e * A i k := by
  simp [merge,ne.symm,ki,kj.symm]

theorem Quadratic.merge_symm (q : Quadratic f A) (i j : ι) (e : F) (k l : ι) :
    merge A i j e k l = merge A i j e l k := by
  unfold merge
  split_ifs with h h' <;> first | rfl | solve | simp_all only [q.symm] | tauto

theorem Quadratic.row_rest (q : Quadratic f A) (ne : i ≠ j)
    (ki : k ≠ i) (kj : k ≠ j) (e : F) (x : Finset ι) :
    linear (merge A i j e k) x = linear (A k) x -
      spin i x * A k i + e * spin j x * A k i := by
  have he (l) : merge A i j e k l = A k l -
      (if l = i then A k i else 0) + (if l = j then e * A k i else 0) := by
    by_cases h : l = i
    · simp [h,merge,ne]
    by_cases u : l = j
    · simp [u,merge,ne.symm,ki,kj]
    rw [merge_rest ki kj h u q.diag,ite_eq_right h,ite_eq_right u,sub_zero,add_zero]
  simp only [linear,he,mul_add,mul_sub,mul_ite,mul_zero,sum_add_distrib,sum_sub_distrib,
    sum_ite_eq',mem_univ,ite_true]
  ring

theorem Quadratic.row_kept (q : Quadratic f A) (ne : i ≠ j) (e : F) (x : Finset ι) :
    linear (merge A i j e j) x = linear (A j) x + e * linear (A i) x -
      spin i x * A j i - e * spin j x * A i j := by
  have he (l) : merge A i j e j l = A j l + e * A i l -
      (if l = i then A j i else 0) - (if l = j then e * A i j else 0) := by
    by_cases h : l = i
    · simp [h,merge,ne,q.diag]
    by_cases u : l = j
    · simp [u,merge,ne.symm,q.diag]
    rw [merge_kept ne h u,ite_eq_right h,ite_eq_right u,sub_zero,sub_zero]
  simp only [linear,he,mul_add,mul_sub,mul_ite,mul_zero,sum_add_distrib,sum_sub_distrib,
    sum_ite_eq',mem_univ,ite_true]
  simp_rw [mul_left_comm (spin _ x) e,← mul_sum]
  rw [mul_assoc e (spin j x)]

theorem Quadratic.contracted (q : Quadratic f A) (ne : i ≠ j) (e : F) :
    Quadratic (Spin.contract f A i j e) (merge A i j e) := by
  refine ⟨q.merge_symm i j e,fun k => by simp [merge],?_⟩
  intro k x
  have hf := q.diff k x
  rw [Spin.contract,Spin.contract,linear_turn,add_sub_add_comm,hf]
  by_cases ki : k = i
  · subst k
    rw [spin_turn,spin_other ne.symm,q.diag]
    have hz : linear (merge A i j e i) x = 0 := by simp [linear,merge]
    rw [hz,mul_zero]
    linear_combination congrArg (fun u => u * linear (A i) x) (twice (spin i x))
  by_cases kj : k = j
  · subst k
    rw [spin_turn,spin_other ne,q.row_kept ne,q.symm j i]
    linear_combination -e * congrArg (fun u => u * linear (A i) x) (twice (spin j x))
  rw [spin_other (Ne.symm ki),spin_other (Ne.symm kj),q.row_rest ne ki kj,q.symm i k]
  ring

def present (a : F) : ℕ := if a ≠ 0 then 1 else 0

@[simp] theorem present_zero : present 0 = 0 := by simp [present]

theorem present_ne {a : F} (h : a ≠ 0) : present a = 1 := ite_eq_left h

omit [DecidableEq ι] in
theorem present_sum (f : Finset ι → F) : ∑ x, present (f x) = weight f :=
  (card_filter (fun x => f x ≠ 0) univ).symm

theorem contract_eq (q : Quadratic f A) (he : e ≠ 0) (i j : ι) (x : Finset ι) :
    contract f A i j e x = if spin i x = e * spin j x then f x else f (turn i x) := by
  unfold contract
  split
  · next h => rw [h,sub_self,zero_mul,add_zero]
  · next h =>
      have hl := (slope_sign _ _ (spin_ne i x) (mul_ne_zero he (spin_ne j x))).resolve_left h
      rw [show spin i x - e * spin j x = -spin i x by rw [sub_eq_add_neg,← hl,twice]]
      rw [neg_mul,← q.diff,← sub_eq_add_neg,sub_sub_cancel]

theorem Quadratic.split (q : Quadratic f A) (he : e ≠ 0) (i j : ι) :
    weight (contract f A i j e) + weight (contract f A i j (-e)) = 2 * weight f := by
  have eq (x) : present (contract f A i j e x) + present (contract f A i j (-e) x) =
      present (f x) + present (f (turn i x)) := by
    rw [contract_eq q he,contract_eq q (neg_ne_zero.mpr he),neg_mul]
    have hn : e * spin j x ≠ -(e * spin j x) :=
      (show ∀ z : F, z ≠ 0 → z ≠ -z by decide) _ (mul_ne_zero he (spin_ne j x))
    rcases slope_sign _ _ (spin_ne i x) (mul_ne_zero he (spin_ne j x)) with h|h
    · simp [h,hn]
    · simp [h,Ne.symm hn,add_comm]
  have sum := sum_congr (s₁ := univ) rfl (fun x _ => eq x)
  rw [sum_add_distrib,sum_add_distrib,sum_turn i (fun x => present (f x)),
    present_sum,present_sum,present_sum] at sum
  omega

theorem Quadratic.lighter (q : Quadratic f A) (i j : ι) :
    ∃ e : F, e ≠ 0 ∧ weight (contract f A i j e) ≤ weight f := by
  have := q.split one_ne_zero i j
  by_cases h : weight (contract f A i j 1) ≤ weight f
  · exact ⟨1,one_ne_zero,h⟩
  exact ⟨-1,neg_ne_zero.mpr one_ne_zero,by omega⟩

theorem Quadratic.inactive (q : Quadratic f A) (hi : i ∉ vertices A) (x : Finset ι) :
    f (turn i x) = f x := by
  have e : ∀ j, A i j = 0 := by simpa [mem_vertices] using hi
  have h := q.diff i x
  simp [linear,e] at h
  exact (sub_eq_zero.mp h).symm

theorem Quadratic.zero_matrix (q : Quadratic f A) (h : weight f = 0) (i j : ι) :
    A i j = 0 := by
  have hz (x) : f x = 0 := by
    by_contra hn
    have : 0 < weight f := weight_pos.mpr ⟨x,hn⟩
    omega
  apply (linear_zero_iff (A i)).mp _ j
  intro x
  have := q.diff i x
  simpa [hz,eq_comm (a := (0:F))] using this

theorem merge_smaller (hi : i ∈ vertices A)
    (hj : j ∈ vertices A) (e : F) : (vertices (merge A i j e)).card < (vertices A).card := by
  have hs : vertices (merge A i j e) ⊆ (vertices A).erase i := by
    intro k hk
    obtain ⟨l,hl⟩ := mem_vertices.mp hk
    have ki : k ≠ i := fun h => hl (by simp [merge,h])
    refine mem_erase.mpr ⟨ki,?_⟩
    by_cases kj : k = j
    · exact kj.symm ▸ hj
    by_contra hn
    have he : ∀ l, A k l = 0 := by simpa [mem_vertices] using hn
    exact hl (by simp [merge,he,kj])
  exact lt_of_le_of_lt (card_le_card hs) (card_erase_lt_of_mem hi)

end Spin
end Mettapedia.Combinatorics.WitnessRigidity
