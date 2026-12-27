import Mettapedia.Combinatorics.WitnessRigidity.SignedSearchDual

/-!
# The cost of any deterministic communication tree with relation-valued outputs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SignedSearch
open Finset
open scoped Classical

variable {X Y L J : Type*}

noncomputable section

inductive Tree (X Y L : Type*) where
  | leaf (l : L)
  | left (p : X → Prop) (a b : Tree X Y L)
  | right (p : Y → Prop) (a b : Tree X Y L)

namespace Tree

def cost (k : L → ℤ) : Tree X Y L → ℤ
  | .leaf l => k l
  | .left _ a b | .right _ a b => cost k a + cost k b

def depth : Tree X Y L → ℕ
  | .leaf _ => 0
  | .left _ a b | .right _ a b => max a.depth b.depth + 1

def leaves : Tree X Y L → ℕ
  | .leaf _ => 1
  | .left _ a b | .right _ a b => a.leaves + b.leaves

def output : Tree X Y L → X → Y → L
  | .leaf l,_,_ => l
  | .left p a b,x,y => if p x then a.output x y else b.output x y
  | .right p a b,x,y => if p y then a.output x y else b.output x y

theorem uniform (t : Tree X Y L) (c : ℤ) : t.cost (fun _ => c) = t.leaves * c := by
  induction t <;> simp_all [cost,leaves,add_mul]

theorem size (t : Tree X Y L) : t.leaves ≤ 2^t.depth := by
  induction t with
  | leaf => simp [depth,leaves]
  | left _ a b ha hb | right _ a b ha hb =>
    have u := ha.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left a.depth b.depth))
    have v := hb.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right a.depth b.depth))
    rw [leaves,depth,pow_succ]
    omega

variable {S : L → X → Y → Prop} {w : X → Y → ℤ} {k : L → ℤ}

theorem lower (cert : Certificate S w k) (t : Tree X Y L) (A : Finset X) (B : Finset Y)
    (h : ∀ x ∈ A, ∀ y ∈ B, S (t.output x y) x y) : mass w A B ≤ t.cost k := by
  induction t generalizing A B with
  | leaf l => exact cert l A B h
  | left p a b ha hb =>
    have e : mass w (A.filter p) B + mass w (A.filter fun x => ¬p x) B = mass w A B := by
      unfold mass
      rw [← sum_add_distrib]
      exact sum_congr rfl fun y _ => sum_filter_add_sum_filter_not ..
    rw [← e,cost]
    refine add_le_add (ha _ _ ?_) (hb _ _ ?_)
    · intro x hx y hy
      obtain ⟨hx,hp⟩ := mem_filter.mp hx
      simpa only [output,ite_eq_left hp] using h x hx y hy
    · intro x hx y hy
      obtain ⟨hx,hp⟩ := mem_filter.mp hx
      simpa only [output,ite_eq_right hp] using h x hx y hy
  | right p a b ha hb =>
    have e : mass w A (B.filter p) + mass w A (B.filter fun y => ¬p y) = mass w A B :=
      sum_filter_add_sum_filter_not ..
    rw [← e,cost]
    refine add_le_add (ha _ _ ?_) (hb _ _ ?_)
    · intro x hx y hy
      obtain ⟨hy,hp⟩ := mem_filter.mp hy
      simpa only [output,ite_eq_left hp] using h x hx y hy
    · intro x hx y hy
      obtain ⟨hy,hp⟩ := mem_filter.mp hy
      simpa only [output,ite_eq_right hp] using h x hx y hy

end Tree

end

end Mettapedia.Combinatorics.WitnessRigidity.SignedSearch
