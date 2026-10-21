import FourColor.Color
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic

/-!
# Joint list reconstruction on two rims with a shared edge

Two junctions are joined by an edge and two internally disjoint paths.
The junctions avoid one common colour. Each internal vertex avoids that
colour and one further colour, supplied by the same exterior colouring.
The entire theta graph has a compatible colouring, for arbitrary path
lengths. No parity or independently chosen path witnesses are assumed.

This is the theta case of degree choosability, specialized to the four
colour palette. The argument starts a junction with a colour excluded
from the final vertex's list, then closes the two paths in one order.

Reference: P. Erdős, A. L. Rubin and H. Taylor, Choosability in Graphs,
Congressus Numerantium XXVI (1980), 125–157, pp. 140–142.
-/

namespace FourColor.ThetaWheelListRepair

open SimpleGraph Color

abbrev Vertex (p q : ℕ) := Bool ⊕ (Fin (p + 1) ⊕ Fin (q + 1))

def graph (p q : ℕ) : SimpleGraph (Vertex p q) where
  Adj
    | .inl a, .inl b => a ≠ b
    | .inl false, .inr (.inl i) | .inr (.inl i), .inl false => i = 0
    | .inl true, .inr (.inl i) | .inr (.inl i), .inl true => i = Fin.last p
    | .inl false, .inr (.inr i) | .inr (.inr i), .inl false => i = 0
    | .inl true, .inr (.inr i) | .inr (.inr i), .inl true => i = Fin.last q
    | .inr (.inl i), .inr (.inl j) => i.val + 1 = j.val ∨ j.val + 1 = i.val
    | .inr (.inr i), .inr (.inr j) => i.val + 1 = j.val ∨ j.val + 1 = i.val
    | .inr (.inl _), .inr (.inr _) | .inr (.inr _), .inr (.inl _) => False
  symm := ⟨by
    rintro (a | (i | i)) (b | (j | j)) edge
    · exact edge.symm
    · cases a <;> exact edge
    · cases a <;> exact edge
    · cases b <;> exact edge
    · exact edge.symm
    · exact edge.elim
    · cases b <;> exact edge
    · exact edge.elim
    · exact edge.symm⟩
  loopless := ⟨by
    rintro (a | (i | i)) edge
    · exact edge rfl
    · omega
    · omega⟩

instance (p q : ℕ) : DecidableRel (graph p q).Adj := by
  rintro (a | (i | i)) (b | (j | j))
  all_goals dsimp only [graph]
  all_goals first | cases a <;> infer_instance | cases b <;> infer_instance | infer_instance

noncomputable section

private theorem fourth : ∀ a b c : Color, ∃ d : Color, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  decide +kernel

private def next (a b c : Color) : Color := Classical.choose (fourth a b c)

private theorem next_spec (a b c : Color) :
    next a b c ≠ a ∧ next a b c ≠ b ∧ next a b c ≠ c :=
  Classical.choose_spec (fourth a b c)

private def greedy (a : Color) (blocked : ℕ → Color) (start : Color) : ℕ → Color
  | 0 => next a (blocked 0) start
  | i + 1 => next a (blocked (i + 1)) (greedy a blocked start i)

private theorem path {n : ℕ} (a start : Color) (blocked : Fin (n + 1) → Color) :
    ∃ c : Fin (n + 1) → Color,
      c 0 ≠ start ∧ (∀ i, c i ≠ a ∧ c i ≠ blocked i) ∧
      ∀ i j, (i.val + 1 = j.val ∨ j.val + 1 = i.val) → c i ≠ c j := by
  let lift : ℕ → Color := fun i => if h : i < n + 1 then blocked ⟨i,h⟩ else a
  let c : Fin (n + 1) → Color := fun i => greedy a lift start i.val
  refine ⟨c, (next_spec _ _ _).2.2, ?_, ?_⟩
  · intro i
    have bound : greedy a lift start i.val ≠ a ∧
        greedy a lift start i.val ≠ lift i.val := by
      cases hi : i.val with
      | zero => exact ⟨(next_spec _ _ _).1, (next_spec _ _ _).2.1⟩
      | succ j => exact ⟨(next_spec _ _ _).1, (next_spec _ _ _).2.1⟩
    simpa only [c, lift, dite_eq_left i.isLt] using bound
  · intro i j edge
    change greedy a lift start i.val ≠ greedy a lift start j.val
    rcases edge with forward | backward
    · rw [← forward]
      exact (next_spec _ _ _).2.2.symm
    · rw [← backward]
      exact (next_spec _ _ _).2.2

private theorem reverse_adj {n : ℕ} (i j : Fin (n + 1))
    (edge : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    i.rev.val + 1 = j.rev.val ∨ j.rev.val + 1 = i.rev.val := by
  simp only [Fin.val_rev]
  omega

/-- One joint choice colours both rims, including their shared junctions.
The two internal paths and the exterior may have arbitrary size. -/
theorem repair {p q : ℕ} (a : Color)
    (upper : Fin (p + 1) → Color) (lower : Fin (q + 1) → Color)
    (upper_ne : ∀ i, upper i ≠ a) :
    ∃ C : (graph p q).Coloring Color,
      (∀ v, C v ≠ a) ∧
      (∀ i, C (.inr (.inl i)) ≠ upper i) ∧
      (∀ i, C (.inr (.inr i)) ≠ lower i) := by
  let first := upper 0
  obtain ⟨down, down_first, down_avoids, down_edges⟩ := path a first lower
  let last := next a first (down (Fin.last q))
  obtain ⟨back, back_first, back_avoids, back_edges⟩ :=
    path a last (fun i : Fin (p + 1) => upper i.rev)
  let value : Vertex p q → Color
    | .inl false => first
    | .inl true => last
    | .inr (.inl i) => back i.rev
    | .inr (.inr i) => down i
  have back_left : back (0 : Fin (p + 1)).rev ≠ first := by
    simpa only [Fin.rev_rev, first] using (back_avoids (0 : Fin (p + 1)).rev).2
  have back_right : back (Fin.last p).rev ≠ last := by
    simpa using back_first
  have valid : ∀ u v, (graph p q).Adj u v → value u ≠ value v := by
    rintro (u | (i | i)) (v | (j | j)) edge
    · cases u <;> cases v
      · exact (edge rfl).elim
      · exact (next_spec _ _ _).2.1.symm
      · exact (next_spec _ _ _).2.1
      · exact (edge rfl).elim
    · cases u
      · change j = 0 at edge
        simpa only [value, edge] using back_left.symm
      · change j = Fin.last p at edge
        simpa only [value, edge] using back_right.symm
    · cases u
      · change j = 0 at edge
        simpa only [value, edge] using down_first.symm
      · change j = Fin.last q at edge
        simpa only [value, edge] using (next_spec a first (down (Fin.last q))).2.2
    · cases v
      · change i = 0 at edge
        simpa only [value, edge] using back_left
      · change i = Fin.last p at edge
        simpa only [value, edge] using back_right
    · exact back_edges _ _ (reverse_adj i j edge)
    · exact edge.elim
    · cases v
      · change i = 0 at edge
        simpa only [value, edge] using down_first
      · change i = Fin.last q at edge
        simpa only [value, edge] using (next_spec a first (down (Fin.last q))).2.2.symm
    · exact edge.elim
    · exact down_edges _ _ edge
  refine ⟨.mk value (fun edge => valid _ _ edge), ?_, ?_, ?_⟩
  · rintro (b | (i | i))
    · cases b
      · exact upper_ne 0
      · exact (next_spec _ _ _).1
    · exact (back_avoids _).1
    · exact (down_avoids _).1
  · intro i
    change back i.rev ≠ upper i
    simpa only [Fin.rev_rev] using (back_avoids i.rev).2
  · intro i
    exact (down_avoids i).2

end
end FourColor.ThetaWheelListRepair
