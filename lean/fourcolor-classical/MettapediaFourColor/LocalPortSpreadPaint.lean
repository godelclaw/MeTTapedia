import MettapediaFourColor.LocalPortSpreadSlots

/-!
# Edge colouring a bipartite graph by peeling one matching at a time
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Sheets
attribute [local instance] Classical.propDecidable
variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

omit [Fintype X] in
theorem row_mem {R : X → Y → Prop} {x : X} {y : Y} : y ∈ row R x ↔ R x y :=
  by simp [row]

omit [Fintype Y] in
theorem col_mem {R : X → Y → Prop} {x : X} {y : Y} : x ∈ col R y ↔ R x y :=
  by simp [col]

theorem peel {P Q : Y → Prop} (bound : (Finset.univ.filter P).card ≤ n + 1)
    (sat : (Finset.univ.filter P).card = n + 1 → ∃ j, P j ∧ Q j) :
    (row (fun (_ : Unit) j => P j ∧ ¬Q j) ()).card ≤ n := by
  let s := Finset.univ.filter P
  let t := row (fun (_ : Unit) j => P j ∧ ¬Q j) ()
  have sub : t ⊆ s := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(row_mem.mp hi).1⟩
  change t.card ≤ n
  rcases Nat.lt_or_eq_of_le bound with a|a
  · exact (Finset.card_le_card sub).trans (Nat.le_of_lt_succ a)
  obtain ⟨j,h,q⟩ := sat a
  have sm : t ⊂ s := ⟨sub,fun z =>
    (row_mem.mp (z (Finset.mem_filter.mpr ⟨Finset.mem_univ j,h⟩))).2 q⟩
  exact Nat.le_of_lt_succ ((Finset.card_lt_card sm).trans_eq a)

structure Palette (R : X → Y → Prop) (n : ℕ) (f : X → Y → ℕ) : Prop where
  range : ∀ {i j}, R i j → f i j ∈ Finset.Icc 1 n
  lhs : ∀ {i j k}, R i j → R i k → f i j = f i k → j = k
  rhs : ∀ {i j k}, R i k → R j k → f i k = f j k → i = j

theorem paint (R : X → Y → Prop)
    (a : ∀ x, (row R x).card ≤ n) (b : ∀ y, (col R y).card ≤ n) :
    ∃ f, Palette R n f := by
  induction n generalizing R with
  | zero =>
    have none {i j} (h : R i j) : False := by
      have m : j ∈ row R i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      exact (a i).not_gt (Finset.card_pos.mpr ⟨j,m⟩)
    exact ⟨fun _ _ => 0, fun h => (none h).elim, fun h => (none h).elim,
      fun h => (none h).elim⟩
  | succ n ih =>
    obtain ⟨H,d⟩ := pick R (Nat.succ_pos n) a b
    obtain ⟨f,t⟩ := ih (fun i j => R i j ∧ ¬H i j)
      (fun i => peel (a i) fun e => (d.left i e).imp fun _ h => ⟨d.ok h,h⟩)
      (fun j => peel (b j) fun e => (d.right j e).imp fun _ h => ⟨d.ok h,h⟩)
    have low {i j} (h : R i j) (k : ¬ H i j) :=
      (Finset.mem_Icc.mp (t.range ⟨h,k⟩)).2
    refine ⟨fun i j => if H i j then n+1 else f i j, ?_, ?_, ?_⟩
    · intro i j h
      split
      · exact Finset.mem_Icc.mpr ⟨Nat.succ_pos n,le_rfl⟩
      next k =>
        obtain ⟨r,l⟩ := Finset.mem_Icc.mp (t.range ⟨h,k⟩)
        exact Finset.mem_Icc.mpr ⟨r,Nat.le_succ_of_le l⟩
    · intro i j k u v e
      split_ifs at e with l r r
      · exact d.luniq l r
      · have := low v r; omega
      · have := low u l; omega
      exact t.lhs ⟨u,l⟩ ⟨v,r⟩ e
    intro i j k u v e
    split_ifs at e with l r r
    · exact d.runiq l r
    · have := low v r; omega
    · have := low u l; omega
    exact t.rhs ⟨u,l⟩ ⟨v,r⟩ e

end Sheets

end
end FourColor.Augment.Local.Port.Height
