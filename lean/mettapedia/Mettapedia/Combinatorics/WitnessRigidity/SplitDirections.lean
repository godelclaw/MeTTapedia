import Mettapedia.Combinatorics.WitnessRigidity.DirectionCosts

/-!
# Affine directions that separate on a bit

Each of the two restrictions of a weighted affine reading may still
be a weighted affine reading on the whole support. Such a restriction
can have less cancellation than their sum. The two affine extensions
then give additional tests on each branch.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Filtration

open Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x : Finset ι} {i : ι} {b : Bool} {m r : ℕ}
  {U V : Submodule F (Finset ι → F)} {S : Finset (Finset ι)}

/-- Both pieces have affine representatives and lose the specified order. -/
structure Linked (f g : Finset ι → F) (i : ι) (m : ℕ) : Prop where
  lift : ∀ b, ∃ l, LinearForm l ∧ f*l = cut F i b (f*g)
  loss : ∀ b, ¬Vanishes (cut F i b (f*g)) m

omit [Fintype ι] in
theorem cut_mul (f g : Finset ι → F) (i : ι) (b : Bool) :
    cut F i b (f*g) = cut F i b f * g := by
  ext x
  simp [cut_apply,ite_mul]

theorem branch_centered (d : Centered f (insert i Y) g) (hi : i ∉ Y) (b : Bool) :
    Centered (cut F i b f) Y g := by
  refine ⟨d.linear,?_⟩
  intro y hy
  change face (cut F i b f * g) Y y = 0
  rw [← cut_mul,cut_face _ hi,ite_eq_right (fun k => hi (hy k))]
  exact d.zero _ (by cases b <;> simp [hy,hy.trans (subset_insert i Y)])

theorem Linked.branch (l : Linked f g i m) (a : Direction f (insert i Y) g (insert i Y).card)
    (hi : i ∉ Y) (b : Bool) : Direction (cut F i b f) Y g Y.card := by
  refine ⟨branch_centered a.toCentered hi b,live_iff.mpr ?_,?_⟩
  · rw [← cut_mul]
    intro e
    apply l.loss b
    rw [e]
    intro S _
    simp [face]
  rw [← cut_mul]
  simpa only [card_insert_of_notMem hi,Nat.add_sub_cancel] using order a.depth i b

theorem Linked.product (l : Linked f g i m) (d : Direction f (insert i Y) h r)
    (b : Bool) : Vanishes (cut F i b f * g * h) (r-1) := by
  obtain ⟨k,hk,e⟩ := l.lift b
  rw [← cut_mul,← e,mul_right_comm]
  exact d.depth.mul_linear hk

theorem Linked.test (l : Linked f g i m) (hi : i ∉ Y)
    (d : Direction f (insert i Y) h (insert i Y).card) (b : Bool) :
    Vanishes (cut F i b f * g * h) Y.card := by
  simpa only [card_insert_of_notMem hi,Nat.add_sub_cancel] using l.product d b

theorem branch_pair (hi : i ∉ Y) (b : Bool) (hy : y ⊆ Y) :
    pairing (cut F i b f) Y g h y =
      pairing f (insert i Y) g h (if b then insert i y else y) := by
  change face (cut F i b f * g * h) Y y = face (f*g*h) _ _
  rw [← cut_mul,← cut_mul,cut_face _ hi,ite_eq_right (fun k => hi (hy k))]

theorem Linked.zero (l : Linked f g i m) (hi : i ∉ Y)
    (d : Direction f (insert i Y) h ((insert i Y).card+1)) :
    pairing f (insert i Y) g h = 0 := by
  funext y
  by_cases hy : y ⊆ insert i Y
  · let b := decide (i ∈ y)
    have sub : y.erase i ⊆ Y := by
      intro j hj
      exact (mem_insert.mp (hy (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1
    have e : (if b then insert i (y.erase i) else y.erase i) = y := by
      by_cases v : i ∈ y
      · simp [b,v]
      simp [b,v,erase_eq_of_notMem]
    have t : Vanishes (cut F i b f * g * h) (Y.card+1) := by
      simpa only [Nat.add_sub_cancel,card_insert_of_notMem hi] using l.product d b
    have z := (t.constant (Nat.le_succ _) sub).trans (t Y (Nat.lt_succ_self _))
    have p : pairing (cut F i b f) Y g h (y.erase i) = 0 :=
      (mul_eq_zero.mp z).resolve_left (by simp)
    rw [branch_pair hi b sub,e] at p
    exact p
  exact face_zero_outside _ hy

theorem Linked.cost (l : Linked f g i m) (hi : i ∉ Y) (p : Pivot f (insert i Y))
    (d : Direction f (insert i Y) g (insert i Y).card) :
    2 * 2^(insert i Y).card ≤ weight f := by
  have cap (b) := Direction.constant (branch_pivot p hi b) (l.branch d hi b) (l.test hi d b)
  rw [← split i false f,card_insert_of_notMem hi,pow_succ]
  have := cap false
  have := cap (!false)
  omega

end Filtration

end Mettapedia.Combinatorics.WitnessRigidity
