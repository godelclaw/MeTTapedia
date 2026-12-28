import Mettapedia.Combinatorics.WitnessRigidity.PrefixTests

/-!
# Guard formulas with exactly one occurrence of each parameter
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrefixFormula
open Finset CrossRead ProbeProjection.Rows LabelCover
open scoped Classical

noncomputable section

open Form

variable {I Y : Type*}

def fixed (a : Form Y Bool) : Scheme Y I := a.map Sum.inl

@[simp] theorem fixed_uses (a : Form Y Bool) : (fixed (I := I) a).uses = [] := by
  unfold fixed
  induction a <;> simp [Form.map, *]

@[simp] theorem fixed_size (a : Form Y Bool) : (fixed (I := I) a).size = a.size := by
  unfold fixed
  induction a <;> simp [Form.map,size, *]

@[simp] theorem fixed_eval (a : Form Y Bool) (x : Bits I) (y : Bits Y) :
    (fixed a).eval (value x) y = a.eval id y := by
  rw [fixed,eval_map]
  rfl

def guards (T : I → Form Y Bool) : List I → Scheme Y I
  | [] => bit (.inl true)
  | i::l => meet (join (bit (.inr i)) (neg (fixed (T i)))) (guards T l)

@[simp] theorem guards_uses (T : I → Form Y Bool) (l : List I) :
    (guards T l).uses = l := by
  induction l <;> simp [guards, *]

theorem guards_size {n : ℕ} {T : I → Form Y Bool} (ht : ∀ i, (T i).size ≤ n)
    (l : List I) : (guards T l).size ≤ 1 + l.length * (n+4) := by
  induction l with
  | nil => simp [guards,size]
  | cons i l ih =>
    simp only [guards,size,fixed_size,List.length_cons,add_mul]
    have := ht i
    omega

theorem guards_eval (T : I → Form Y Bool) (l : List I) (x : Bits I) (y : Bits Y) :
    (guards T l).eval (value x) y = true ↔
      ∀ i ∈ l, (T i).eval id y = true → x i = true := by
  induction l with
  | nil => simp [guards,eval,value]
  | cons i l ih =>
    simp only [guards,eval,fixed_eval,Bool.and_eq_true,Bool.or_eq_true,ih]
    simp only [List.forall_mem_cons]
    change (x i = true ∨ (!(T i).eval id y) = true) ∧ _ ↔ _
    cases (T i).eval id y <;> simp

/-- Cost of the equality test, the nonempty column test, the guarded
conjunction and the two outer connectives. -/
def budget (v n r : ℕ) := (1+n*3) + ((1+v*(r+1)) + (1+v*(r+4)) + 1) + 1

theorem build [Fintype I] [Fintype Y] (d : Bits Y) (P : I → Bits Y → Prop)
    {r : ℕ} (ht : ∀ i, Test r (P i)) :
    ∃ a : Scheme Y I, a.size ≤ budget (Fintype.card I) (Fintype.card Y) r ∧
      a.uses = univ.toList ∧
      ∀ x y, a.eval (value x) y = true ↔
        y = d ∨ ((∃ i, P i y) ∧ ∀ i, P i y → x i = true) := by
  obtain ⟨eq,he,ee⟩ := equal_test d
  obtain ⟨any,ha,ea⟩ := any_test (P := P) univ (fun i _ => ht i)
  choose T hT eT using ht
  let a := (join (fixed eq) (meet (fixed any) (guards T univ.toList)))
  refine ⟨a,?_,?_,?_⟩
  · have hb := guards_size hT univ.toList
    rw [length_toList,card_univ] at hb
    rw [card_univ] at ha
    simp only [a,size,fixed_size,budget]
    omega
  · simp [a]
  · intro x y
    simp [a,eval,ee,ea,guards_eval,eT]

end

end Mettapedia.Combinatorics.WitnessRigidity.PrefixFormula
