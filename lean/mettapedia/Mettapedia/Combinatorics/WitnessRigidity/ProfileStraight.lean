import Mettapedia.Combinatorics.WitnessRigidity.ProfileCubic

/-!
# Removing immediate returns from implication paths

An implication followed by a step back to the same vertex must
restore the original literal. At a root of a subdivided cubic graph,
a walk without immediate returns reads a reduced word, possibly
stopping halfway along the last edge.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Profile
open Relation DynamicCover Sum

variable {V A : Type*}

def Straight : List V → Prop
  | a :: b :: c :: l => a ≠ c ∧ Straight (b :: c :: l)
  | _ => True

theorem straight_tail {a : V} {l : List V} (h : Straight (a :: l)) : Straight l := by
  match l with
  | [] | [_] => trivial
  | _ :: _ :: _ => exact h.2

theorem shortcut {r : A → A → Prop} (f : A → V)
    (turn : ∀ a b c, r a b → r b c → f a = f c → a = c)
    {a b : A} (h : ReflTransGen r a b) :
    ∃ l, (a :: l).IsChain r ∧ (a :: l).getLast (by simp) = b ∧
      Straight ((a :: l).map f) := by
  refine ReflTransGen.head_induction_on h ?_ ?_
  · exact ⟨[], .singleton _, rfl, trivial⟩
  intro u v e _ ih
  obtain ⟨l, hl, last, str⟩ := ih
  cases l with
  | nil => exact ⟨[v], .cons_cons e hl, last, trivial⟩
  | cons w t =>
    by_cases eq : f u = f w
    · have uw := turn u v w e (List.isChain_cons_cons.mp hl).1 eq
      subst w
      exact ⟨t, (List.isChain_cons_cons.mp hl).2, last, straight_tail str⟩
    · exact ⟨v :: w :: t, .cons_cons e hl, last, eq, str⟩

theorem force_turn {E : V → V → Prop} {x : V → Colour}
    (a b c : Literal V) (ab : Force E x a b) (bc : Force E x b c)
    (ac : a.1 = c.1) : a = c := by
  have ne : shade (x c.1) a.2 ≠ shade (x c.1) (!c.2) := by
    rw [← ac, ab.2]
    have eq := bc.2
    rw [← ac] at eq
    rw [← eq]
    exact (shade_inj _).ne (by cases b.2 <;> decide)
  have h' : a.2 ≠ !c.2 := fun e => ne (by rw [e])
  exact Prod.ext ac (by revert h'; cases a.2 <;> cases c.2 <;> decide)

namespace Tree
variable {R : Type*} {n : ℕ} (T : Tree R n)

theorem no_repeat {x : Root R} {b : Edge R} {l : List (Site R)} {w : List Colour}
    (str : Straight (inr b :: inl x :: l)) (pre : inl x :: l <+: T.walk x w)
    (short : 2*w.length ≤ (inl x :: l : List (Site R)).length)
    (inc : T.link x b.2 = b) : ¬Starts b.2 w := by
  cases w with
  | nil => exact id
  | cons i w =>
    intro h
    change b.2 = i at h
    subst i
    cases l with
    | nil => simp at short; omega
    | cons a l =>
      have e := (List.cons_prefix_cons.mp (List.cons_prefix_cons.mp pre).2).1
      exact str.1 (by rw [e, inc])

theorem read_path (x : Root R) (l : List (Site R))
    (ok : (inl x :: l).IsChain T.adj) (str : Straight (inl x :: l)) :
    ∃ w, Reduced w ∧ inl x :: l <+: T.walk x w ∧
      2*w.length ≤ (inl x :: l : List (Site R)).length := by
  match l with
  | [] => exact ⟨[], .nil, List.prefix_rfl, by simp⟩
  | inl _ :: _ => exact False.elim (List.isChain_cons_cons.mp ok).1
  | inr b :: t =>
    obtain ⟨h, r⟩ := List.isChain_cons_cons.mp ok
    change T.link x b.2 = b at h
    match t with
    | [] =>
      refine ⟨[b.2], .singleton _, ?_, by simp⟩
      rw [walk, h]
      exact ⟨[inl (T.hop b.2 x)], rfl⟩
    | inr _ :: _ => exact False.elim (List.isChain_cons_cons.mp r).1
    | inl y :: t =>
      obtain ⟨g, tail⟩ := List.isChain_cons_cons.mp r
      change T.link y b.2 = b at g
      obtain ⟨w, red, pre, short⟩ := read_path y t tail (straight_tail (straight_tail str))
      have ne : y ≠ x := fun e => str.1 (by rw [e])
      have eq := (T.link_eq (h.trans g.symm)).2.resolve_left ne
      refine ⟨b.2 :: w, reduced_cons.mpr ⟨T.no_repeat (straight_tail str) pre short g, red⟩, ?_, ?_⟩
      · rw [walk, h, ← eq]
        exact List.cons_prefix_cons.mpr ⟨rfl, List.cons_prefix_cons.mpr ⟨rfl, pre⟩⟩
      · simp only [List.length_cons] at short ⊢
        omega

end Tree
end Mettapedia.Combinatorics.WitnessRigidity.Profile
