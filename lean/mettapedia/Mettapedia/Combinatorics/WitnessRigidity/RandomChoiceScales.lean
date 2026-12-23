import Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoiceScales

/-!
# Two-scale choice as a pair of finite incidence conditions
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.RandomChoice
open Finset
open scoped Classical
open HierarchicalChoice
variable {A B W : Type*}


/-- Group of answers, pair of requests, answer within its group, request within its pair. -/
abbrev Table (A B W : Type*) := B → A → W → Bool → Bool

def accept (T : Table A B W) (x : A × Bool) (y : B × W) :=
  T y.1 x.1 y.2 x.2 = true

def atLevel (T : Table A B W) (a : ℕ) :=
  ∃ f : A × Bool → B × W, (∀ x, accept T x (f x)) ∧
    ∀ x u, two 1 x u ≤ a → f x = f u ∨ two 2 (f x) (f u) ≤ a

def Joint (T : Table A B W) := ∃ f, Rule (two 1) (two 2) (accept T) f

def Gap (T : Table A B W) := (∀ a, atLevel T a) ∧ ¬ Joint T

def Good (w : W → Bool → Bool) := ∃ j, ∀ b, w j b = true

def Fine (T : Table A B W) := ∀ i, ∃ j, Good (T j i)

def Wide (T : Table A B W) (j : B) := ∀ i b, ∃ w, T j i w b = true

def Common (T : Table A B W) := ∃ j, ∀ i, Good (T j i)

variable {T : Table A B W}

theorem separate (h : Fine T) {j : B} (hj : Wide T j) : ∀ a, atLevel T a := by
  intro a
  by_cases ha : 2 ≤ a
  · unfold Wide at hj
    choose w hw using hj
    refine ⟨fun x => (j,w x.1 x.2),fun x => hw _ _,?_⟩
    exact fun _ _ _ => Or.inr (by simpa [two] using ha)
  unfold Fine Good at h
  choose v w hw using h
  refine ⟨fun x => (v x.1,w x.1),fun x => hw _ _,?_⟩
  intro x u hu
  by_cases hh : x.1 = u.1
  · exact Or.inl (by simp [hh])
  exact (ha (by simpa [two,hh] using hu)).elim

theorem together [Nonempty A] : Joint T ↔ Common T := by
  constructor
  · rintro ⟨f,hf,hl⟩
    obtain ⟨a⟩ := ‹Nonempty A›
    let j := (f (a,false)).1
    have group (x) : (f x).1 = j := by
      rcases hl x (a,false) with he|he
      · exact congrArg Prod.fst he
      by_contra hn
      change (f x).1 ≠ (f (a,false)).1 at hn
      simp only [two,hn,↓reduceIte] at he
      split at he <;> omega
    refine ⟨j,fun i => ⟨(f (i,false)).2,?_⟩⟩
    intro b
    have he : f (i,b) = f (i,false) := by
      apply (hl (i,b) (i,false)).resolve_right
      simp [two,group]
    have h := hf (i,b)
    rw [he] at h
    simpa [accept,group] using h
  rintro ⟨j,h⟩
  unfold Good at h
  choose w hw using h
  refine ⟨fun x => (j,w x.1),fun x => hw _ _,?_⟩
  intro x u
  by_cases he : x.1 = u.1
  · exact Or.inl (by simp [he])
  exact Or.inr (by simp [two,he])

end Mettapedia.Combinatorics.WitnessRigidity.RandomChoice
