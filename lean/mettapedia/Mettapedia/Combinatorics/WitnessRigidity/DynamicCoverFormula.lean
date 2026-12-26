import Mettapedia.Combinatorics.WitnessRigidity.DynamicCoverMatching
import Mathlib.Data.Fintype.Sum

/-!
# A literal-level 3-CNF and its exact model set

Use three bits per vertex. A positive ternary clause asks for a colour.
Three binary clauses enforce uniqueness, and every edge contributes
three further binary clauses. Binary clauses repeat a literal to fill
three positions. The encoding introduces no extra variables.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DynamicCover
open Sum

abbrev Clause (I : Type*) := Fin 3 → I × Bool

def Holds {I : Type*} (x : I → Bool) (C : Clause I) := ∃ i, x (C i).1 = (C i).2

def Models {I J : Type*} (F : J → Clause I) (x : I → Bool) := ∀ j, Holds x (F j)

def exclude {I : Type*} (a b : I) : Clause I :=
  fun i => if i = 0 then (a, false) else (b, false)

theorem exclude_iff {I : Type*} {a b : I} (x : I → Bool) :
    Holds x (exclude a b) ↔ ¬ (x a = true ∧ x b = true) := by
  constructor
  · rintro ⟨i, hi⟩ ⟨ha, hb⟩
    by_cases h : i = 0 <;> simp [exclude, h, ha, hb] at hi
  · intro h
    by_cases ha : x a = true
    · exact ⟨1, by simpa [exclude, show (1 : Fin 3) ≠ 0 by decide] using
        Bool.eq_false_of_not_eq_true (fun hb => h ⟨ha, hb⟩)⟩
    · exact ⟨0, by simpa [exclude] using Bool.eq_false_of_not_eq_true ha⟩

namespace Network
variable {R B : Type*} (G : Network R B)

abbrev Vars (R B : Type*) := (R ⊕ B) × Colour
abbrev Clauses (R B : Type*) :=
  (R ⊕ B) ⊕ ((R ⊕ B) × Colour) ⊕ (B × Bool × Colour)

def formula : Clauses R B → Clause (Vars R B)
  | inl v => fun i => ((v, i), true)
  | inr (inl (v, i)) => exclude (v, i) (v, i+1)
  | inr (inr (b, false, i)) => exclude (inl (G.src b), i) (inr b, i)
  | inr (inr (b, true, i)) => exclude (inr b, i) (inl (G.dst b), i)

theorem consecutive : ∀ i j : Colour, i ≠ j → j = i + 1 ∨ i = j + 1 := by decide

theorem unique_colour {x : Bits (R ⊕ B)} (h : Models G.formula x) (v : R ⊕ B)
    {i j : Colour} (a : x (v,i) = true) (b : x (v,j) = true) : i = j := by
  by_contra e
  rcases consecutive i j e with rfl | rfl
  · exact (exclude_iff (a := (v,i)) (b := (v,i+1)) x).mp (h (inr (inl (v,i)))) ⟨a,b⟩
  · exact (exclude_iff (a := (v,j)) (b := (v,j+1)) x).mp (h (inr (inl (v,j)))) ⟨b,a⟩

theorem models_iff (x : Bits (R ⊕ B)) : Models G.formula x ↔ Valid G.edge x := by
  constructor
  · intro h
    choose y hy using fun v => show ∃ i, x (v, i) = true from h (inl v)
    refine ⟨y, ?_, ?_⟩
    · rintro (v|b) (w|c) e
      · contradiction
      · change G.src c = v at e
        subst v
        intro same
        have hc := h (inr (inr (c, false, y (inr c))))
        rw [formula, exclude_iff] at hc
        exact hc ⟨by rw [← same]; apply hy, hy _⟩
      · change G.dst b = w at e
        subst w
        intro same
        have hb := h (inr (inr (b, true, y (inr b))))
        rw [formula, exclude_iff] at hb
        exact hb ⟨hy _, by rw [same]; apply hy⟩
      · contradiction
    · funext ⟨v,i⟩
      apply Bool.eq_iff_iff.mpr
      simp only [encode, decide_eq_true_eq]
      exact ⟨G.unique_colour h v (hy v), fun eq => eq ▸ hy v⟩
  · rintro ⟨y, ok, rfl⟩ (v | ⟨v,i⟩ | ⟨b,(_|_),i⟩)
    · exact ⟨y v, by simp [formula, encode]⟩
    · rw [formula, exclude_iff]
      simp only [encode, decide_eq_true_eq]
      exact fun ⟨a,b⟩ => (show ∀ j : Colour, j ≠ j + 1 by decide) i (a.symm.trans b)
    · rw [formula, exclude_iff]
      simp only [encode, decide_eq_true_eq]
      exact fun ⟨a,c⟩ => ok (inl (G.src b)) (inr b) rfl (a.trans c.symm)
    · rw [formula, exclude_iff]
      simp only [encode, decide_eq_true_eq]
      exact fun ⟨a,c⟩ => ok (inr b) (inl (G.dst b)) rfl (a.trans c.symm)

theorem paint_models (x : R → Colour) : Models G.formula (encode (G.paint x)) :=
  (G.models_iff _).mpr ⟨_, G.proper x, rfl⟩

theorem sizes (m : ℕ) :
    Fintype.card (Roots m ⊕ Bridges m) = 294*m ∧
    Fintype.card (Vars (Roots m) (Bridges m)) = 882*m ∧
    Fintype.card (Clauses (Roots m) (Bridges m)) = 2904*m := by
  simp only [Roots, Bridges, Vars, Clauses, Colour, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool]
  omega

end Network
end Mettapedia.Combinatorics.WitnessRigidity.DynamicCover
