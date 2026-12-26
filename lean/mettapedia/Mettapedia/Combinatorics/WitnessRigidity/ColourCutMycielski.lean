import Mettapedia.Combinatorics.WitnessRigidity.ColourCut

/-!
# Mycielski's construction and the Grötzsch cuts

An original vertex has tag false, a shadow has tag true and the
apex is none. For an undirected edge list it suffices to keep one
orientation of each edge. Properness checks inequality.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ColourCut
open DynamicCover

variable {V C : Type*}

abbrev Cone (V : Type*) := Option (Bool × V)

def mycielski (E : V → V → Prop) : Cone V → Cone V → Prop
  | none, some (b, _) => b = true
  | some (a, i), some (b, j) => E i j ∧ (a = false ∨ b = false)
  | _, _ => False

def Painted (E : V → V → Prop) (x : V → C) := ∀ i j, E i j → x i ≠ x j

/-- Recover a colouring of the base graph avoiding the apex colour. -/
theorem remove_apex {E : V → V → Prop} {x : Cone V → C}
    (h : Painted (mycielski E) x) :
    ∃ y : V → C, Painted E y ∧ ∀ i, y i ≠ x none := by
  classical
  refine ⟨fun i => if x (some (false, i)) = x none then x (some (true, i))
    else x (some (false, i)), ?_, ?_⟩
  · intro i j ij
    have old := h (some (false, i)) (some (false, j)) ⟨ij, .inl rfl⟩
    dsimp only
    split <;> split
    · rename_i e f
      exact (old (e.trans f.symm)).elim
    · exact h _ _ ⟨ij, .inr rfl⟩
    · exact h _ _ ⟨ij, .inl rfl⟩
    · exact old
  · intro i
    dsimp only
    split
    · exact (h none (some (true, i)) rfl).symm
    · assumption

def pentagon (i j : Fin 5) := i + 1 = j

theorem odd_cycle (x : Fin 5 → Colour) (h : Painted pentagon x) (c : Colour) :
    ∃ i, x i = c := by
  have force : ∀ a b d e f g : Colour,
      a ≠ b → b ≠ d → d ≠ e → e ≠ f → f ≠ a →
      a = g ∨ b = g ∨ d = g ∨ e = g ∨ f = g := by decide +kernel
  rcases force (x 0) (x 1) (x 2) (x 3) (x 4) c
      (h _ _ rfl) (h _ _ rfl) (h _ _ rfl) (h _ _ rfl) (h _ _ rfl) with
    a | b | d | e | f
  · exact ⟨0, a⟩
  · exact ⟨1, b⟩
  · exact ⟨2, d⟩
  · exact ⟨3, e⟩
  · exact ⟨4, f⟩

theorem groetzsch (x : Cone (Fin 5) → Colour) :
    ¬ Proper (mycielski pentagon) x := by
  intro h
  obtain ⟨y, hy, miss⟩ := remove_apex (x := x) (E := pentagon) h
  obtain ⟨v, e⟩ := odd_cycle y hy (x none)
  exact miss v e

theorem groetzsch_zero (K : Type*) [Field K] (s : Cone (Fin 5) → Bool) :
    (flat K (Proper (mycielski pentagon)) s).rank = 0 := by
  have hz : flat K (Proper (mycielski pentagon)) s = 0 := by
    ext x y
    simp [flat, groetzsch]
  rw [hz, Matrix.rank_zero]

end Mettapedia.Combinatorics.WitnessRigidity.ColourCut
