import Mettapedia.Combinatorics.WitnessRigidity.RepeatChainMinimum

/-!
# The exact budget frontier for order and multiplicity costs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RepeatChain
open Finset
open scoped Classical

variable {A : Type*}

noncomputable section

variable [Fintype A]

def word (i a : A) := (side i).toList ++ i :: (both i a).toList

theorem word_core {i a : A} (h : i ≠ a) : core (word i a) := by
  refine ⟨a,i,_,_,rfl,h,Or.inl ⟨?_,?_⟩⟩ <;> exact ⟨nodup_toList _,fun _ => mem_toList⟩

theorem minimum (k : 4 ≤ Fintype.card A) :
    IsLeast {n | ∃ s : List A, universal s ∧ s.length = n} (2 * Fintype.card A - 2) := by
  have two : 1 < #(univ : Finset A) := by rw [card_univ]; omega
  obtain ⟨i,_,a,_,e⟩ := one_lt_card.mp two
  exact ⟨⟨word i a,(word_core e).valid,(word_core e).size⟩,fun _ ⟨_,w,_⟩ => by
    subst_vars; exact lower k w⟩

/-- Deletion may depend on the entire history. -/
theorem budget {P : Type*} [Preorder P] (k : 4 ≤ Fintype.card A)
    (C : List A → P) (mono : ∀ s t, List.Sublist s t → C s ≤ C t) (p : P) :
    (∃ s, universal s ∧ C s ≤ p) ↔ (∃ t, core t ∧ C t ≤ p) := by
  constructor
  · rintro ⟨s,w,e⟩
    obtain ⟨t,sub,c⟩ := (core_iff k).mp w
    exact ⟨t,c,(mono _ _ sub).trans e⟩
  exact fun ⟨t,c,e⟩ => ⟨t,c.valid,e⟩

variable [DecidableEq A]

def uses (s : List A) : A → ℕ := fun j => s.count j
def demand (i a : A) : A → ℕ := fun j => if j = i ∨ j = a then 1 else 2

omit [Fintype A] in
theorem lists.count {u : List A} {S : Finset A} (h : lists u S) (j : A) :
    u.count j = if j ∈ S then 1 else 0 := by
  split
  next e =>
    have m := List.count_pos_iff.mpr ((h.2 _).mpr e)
    have n := List.nodup_iff_count_le_one.mp h.1 j
    omega
  next e => exact List.count_eq_zero.mpr (mt (h.2 _).mp e)

theorem exact_vector {i a : A} {u v : List A} (n : i ≠ a)
    (parts : (lists u (side i) ∧ lists v (both i a)) ∨
     (lists u (both i a) ∧ lists v (side i))) :
    uses (u ++ i :: v) = demand i a := by
  funext j
  simp only [uses,demand,List.count_append,List.count_cons,beq_iff_eq]
  rcases parts with ⟨l,r⟩|⟨l,r⟩ <;>
    rw [l.count,r.count] <;> simp only [mem_both,mem_side] <;> split_ifs <;> grind

theorem vector_iff (d : A → ℕ) :
    (∃ s, core s ∧ uses s = d) ↔ ∃ i a, i ≠ a ∧ demand i a = d := by
  constructor
  · rintro ⟨s,⟨a,i,u,v,rfl,n,t⟩,rfl⟩
    exact ⟨i,a,n,(exact_vector n t).symm⟩
  rintro ⟨i,a,n,rfl⟩
  refine ⟨word i a,word_core n,exact_vector n (Or.inl ⟨?_,?_⟩)⟩ <;>
    exact ⟨nodup_toList _,fun _ => mem_toList⟩

theorem prices {P : Type*} [Preorder P] (k : 4 ≤ Fintype.card A)
    (C : (A → ℕ) → P) (mono : Monotone C) (p : P) :
    (∃ s, universal s ∧ C (uses s) ≤ p) ↔
      ∃ i a, i ≠ a ∧ C (demand i a) ≤ p := by
  rw [budget k (fun s => C (uses s)) (fun _ _ h => mono (fun j => h.count_le j))]
  constructor
  · rintro ⟨s,c,e⟩
    obtain ⟨i,a,n,d⟩ := (vector_iff _).mp ⟨s,c,rfl⟩
    exact ⟨i,a,n,d.symm ▸ e⟩
  rintro ⟨i,a,n,e⟩
  obtain ⟨s,c,d⟩ := (vector_iff _).mpr ⟨i,a,n,rfl⟩
  exact ⟨s,c,d.symm ▸ e⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.RepeatChain
