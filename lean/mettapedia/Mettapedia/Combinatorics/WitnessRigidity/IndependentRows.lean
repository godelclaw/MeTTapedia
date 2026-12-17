import Mettapedia.Combinatorics.WitnessRigidity.Residues

/-!
# Independent ternary tests on a Boolean cube

Use surjectivity on arbitrary field inputs as the definition of
independence. A single Gaussian elimination step keeps this property
on the remaining variables. A solution on the reduced Boolean cube
has at most one extension.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace QuadraticCut

variable {ι : Type*} [DecidableEq ι] {X Y S T x y : Finset ι}
    {a : ι → ι → F} {i j : ι} {d : ι → F}

/-- The selected rows attain every target over the field. -/
def Free (a : ι → ι → F) (X T : Finset ι) :=
  ∀ d : ι → F, ∃ z : ι → F, ∀ j ∈ T, ∑ i ∈ X, a j i * z i = d j

/-- Solutions with each input restricted to zero or one. -/
def fiber (a : ι → ι → F) (X T : Finset ι) (d : ι → F) :=
  X.powerset.filter fun x => ∀ j ∈ T, ∑ i ∈ x, a j i = d j

omit [DecidableEq ι] in
theorem Free.sub (h : Free a X T) (sub : S ⊆ T) : Free a X S := by
  intro d
  obtain ⟨z,e⟩ := h d
  exact ⟨z,fun k hk => e k (sub hk)⟩

omit [DecidableEq ι] in
theorem Free.pivot (h : Free a X T) (hj : j ∈ T) : ∃ i ∈ X, a j i ≠ 0 := by
  obtain ⟨z,e⟩ := h (fun _ => 1)
  by_contra! hz
  have t := e j hj
  rw [sum_eq_zero (fun i hi => by rw [hz i hi,zero_mul])] at t
  exact zero_ne_one t

/-- Eliminate input i using row j. -/
def remove (a : ι → ι → F) (i j k v : ι) := a k v - a k i / a j i * a j v

omit [DecidableEq ι] in
theorem remove_self (nz : a j i ≠ 0) (k) : remove a i j k i = 0 := by
  rw [remove,div_mul_cancel₀ _ nz,sub_self]

theorem erase_zero (X : Finset ι) (f : ι → F) (z : f i = 0) :
    ∑ k ∈ X.erase i, f k = ∑ k ∈ X, f k := by
  by_cases e : i ∈ X
  · simpa only [z,add_zero] using sum_erase_add X f e
  rw [erase_eq_of_notMem e]

theorem Free.eliminate (h : Free a X T) (hj : j ∈ T) (nz : a j i ≠ 0) :
    Free (remove a i j) (X.erase i) (T.erase j) := by
  intro d
  obtain ⟨z,e⟩ := h (fun k => if k = j then 0 else d k)
  refine ⟨z,fun k hk => ?_⟩
  have s (v) : remove a i j k v * z v =
      a k v * z v - a k i / a j i * (a j v * z v) := by rw [remove,sub_mul,mul_assoc]
  have z0 : remove a i j k i * z i = 0 := by rw [remove_self nz,zero_mul]
  rw [erase_zero X (fun v => remove a i j k v * z v) z0]
  simp_rw [s,sum_sub_distrib,← mul_sum,e j hj,e k (mem_erase.mp hk).2,
    ite_eq_right (mem_erase.mp hk).1]
  simp

theorem only_one (eq : x.erase i = y.erase i)
    (nz : a j i ≠ 0) (val : ∑ k ∈ x, a j k = ∑ k ∈ y, a j k) : x = y := by
  by_cases l : i ∈ x <;> by_cases r : i ∈ y
  · rw [← insert_erase l,← insert_erase r,eq]
  · rw [← sum_erase_add _ _ l,eq,erase_eq_of_notMem r] at val
    exact (nz (add_left_cancel (val.trans (add_zero _).symm))).elim
  · rw [← sum_erase_add _ _ r,← eq,erase_eq_of_notMem l] at val
    exact (nz (add_left_cancel (val.symm.trans (add_zero _).symm))).elim
  simpa [erase_eq_of_notMem l,erase_eq_of_notMem r] using eq

theorem Free.solutions (h : Free a X T) (d : ι → F) :
    (fiber a X T d).card * 2^T.card ≤ 2^X.card := by
  induction T using Finset.induction_on generalizing X a d with
  | empty => simp [fiber]
  | @insert j T hj ih =>
    obtain ⟨i,hi,nz⟩ := h.pivot (mem_insert_self ..)
    let e := fun k => d k - a k i / a j i * d j
    have low := h.eliminate (mem_insert_self ..) nz
    rw [erase_insert hj] at low
    have sz : (fiber a X (insert j T) d).card ≤ (fiber (remove a i j) (X.erase i) T e).card := by
      apply card_le_card_of_injOn (fun x => x.erase i)
      · intro x hx
        obtain ⟨sub,eq⟩ := mem_filter.mp hx
        refine mem_filter.mpr ⟨mem_powerset.mpr (erase_subset_erase _ (mem_powerset.mp sub)),?_⟩
        intro k hk
        rw [erase_zero x (remove a i j k) (remove_self nz k)]
        unfold remove
        rw [sum_sub_distrib,← mul_sum,eq _ (mem_insert_of_mem hk),eq _ (mem_insert_self ..)]
      intro x hx y hy same
      obtain ⟨_,s⟩ := mem_filter.mp hx
      obtain ⟨_,s'⟩ := mem_filter.mp hy
      exact only_one same nz
        ((s _ (mem_insert_self ..)).trans (s' _ (mem_insert_self ..)).symm)
    have t := (Nat.mul_le_mul_right _ sz).trans (ih low e)
    rw [card_insert_of_notMem hj,pow_succ,← mul_assoc]
    simpa only [← pow_succ,card_erase_add_one hi] using Nat.mul_le_mul_right 2 t

end QuadraticCut

end Mettapedia.Combinatorics.WitnessRigidity
