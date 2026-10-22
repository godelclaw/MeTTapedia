import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic

/-!
# Three colours from two earlier neighbours

An explicit vertex order with at most two earlier neighbours gives one
uniform greedy construction. The input records those neighbours, rather
than a table of vertex colours. The law applies at every finite size.
-/

namespace FourColor.OrderedGreedyColouring

open SimpleGraph
abbrev Palette := Fin 3

def spare (a b : Palette) : Palette :=
  if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2
theorem spare_spec : ∀ a b : Palette, spare a b ≠ a ∧ spare a b ≠ b := by decide +kernel

def value (parent : ℕ → ℕ × ℕ) (i : ℕ) : Palette :=
  spare (if _h : (parent i).1 < i then value parent (parent i).1 else 0)
    (if _h : (parent i).2 < i then value parent (parent i).2 else 0)
termination_by i

theorem avoids_first (parent : ℕ → ℕ × ℕ) (i : ℕ) (earlier : (parent i).1 < i) :
    value parent i ≠ value parent (parent i).1 := by
  rw [value,dite_eq_left earlier]
  exact (spare_spec _ _).1
theorem avoids_second (parent : ℕ → ℕ × ℕ) (i : ℕ) (earlier : (parent i).2 < i) :
    value parent i ≠ value parent (parent i).2 := by
  rw [value,dite_eq_left earlier]
  exact (spare_spec _ _).2

def colouring {n : ℕ} (G : SimpleGraph (Fin n))
    (parent : Fin n → Fin 2 → Fin n)
    (complete : ∀ u v, G.Adj u v → v.val < u.val → v = parent u 0 ∨ v = parent u 1) :
    G.Coloring Palette := by
  let p (i : ℕ) : ℕ × ℕ := if h : i < n then ((parent ⟨i,h⟩ 0).val,(parent ⟨i,h⟩ 1).val) else (0,0)
  have valid_later (u v : Fin n) (edge : G.Adj u v) (earlier : v.val < u.val) :
      value p u.val ≠ value p v.val := by
    rcases complete u v edge earlier with rfl | rfl
    · have h : (p u.val).1 < u.val := by simpa only [p,dite_eq_left u.isLt] using earlier
      simpa only [p,dite_eq_left u.isLt] using avoids_first p u.val h
    · have h : (p u.val).2 < u.val := by simpa only [p,dite_eq_left u.isLt] using earlier
      simpa only [p,dite_eq_left u.isLt] using avoids_second p u.val h
  refine .mk (fun v => value p v.val) ?_
  intro u v edge
  rcases lt_trichotomy u.val v.val with h | h | h
  · exact (valid_later v u edge.symm h).symm
  · exact (edge.ne (Fin.ext h)).elim
  · exact valid_later u v edge h

end FourColor.OrderedGreedyColouring
