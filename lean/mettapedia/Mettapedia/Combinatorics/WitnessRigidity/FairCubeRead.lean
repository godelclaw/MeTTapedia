import Mettapedia.Combinatorics.WitnessRigidity.FairCubeSharp

/-!
# Reading all except a single pair of coordinates
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FairCube
open Finset JointTest
open scoped Classical

variable {I : Type*}

noncomputable section

variable {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {C : Ω → Prop} {X Y : Ω → Vec I}

def table (p : Ω → ℝ) (C : Ω → Prop) (X Y : Ω → Vec I) : Table I :=
  fun x y => mean p (bit fun z => C z ∧ X z = x ∧ Y z = y)

def rest (C : Ω → Prop) (X Y : Ω → Vec I) (i : I) (x y : Vec I) (z : Ω) :=
  C z ∧ (∀ j, j ≠ i → X z j = x j) ∧ (∀ j, j ≠ i → Y z j = y j)

theorem agree (u x : Vec I) (i : I) :
    (∀ j, j ≠ i → u j = x j) ↔ u = x ∨ u = flip i x := by
  constructor
  · intro h
    by_cases he : u i = x i
    · left
      funext j
      exact (eq_or_ne j i).elim (fun hj => hj.symm ▸ he) (h j)
    right
    funext j
    by_cases hj : j = i
    · subst j
      rw [flip_at]
      cases ha : u i <;> cases hb : x i <;> simp_all
    rw [flip_else hj,h j hj]
  · rintro (rfl|rfl) j hj
    · rfl
    exact flip_else hj _

theorem flip_ne (i : I) (x : Vec I) : flip i x ≠ x := by
  intro h
  have he := congrFun h i
  rw [flip_at] at he
  cases hx : x i <;> simp_all

theorem merge (p : Ω → ℝ) (S T : Ω → Prop) (h : ∀ z, S z → ¬ T z) :
    mean p (bit S) + mean p (bit T) = mean p (bit fun z => S z ∨ T z) := by
  rw [← mean_add]
  congr 1
  funext z
  specialize h z
  simp [bit]
  split_ifs <;> simp_all

theorem row (p : Ω → ℝ) (C : Ω → Prop) (X Y : Ω → Vec I) (i : I) (x y : Vec I) :
    table p C X Y x y + table p C X Y x (flip i y) =
      mean p (bit fun z => rest C X Y i x y z ∧ X z i = x i) := by
  unfold table
  rw [merge p _ _ (by rintro z ⟨_,_,h⟩ ⟨_,_,he⟩; exact flip_ne i y (he.symm.trans h))]
  congr 2
  ext z
  simp only [rest,agree]
  have hs : X z = flip i x → X z i ≠ x i := by
    intro he
    rw [he,flip_at]
    cases x i <;> decide
  grind

omit [Fintype Ω] in
theorem rest_flip (C : Ω → Prop) (X Y : Ω → Vec I) (i : I) (x y : Vec I) :
    rest C X Y i (flip i x) y = rest C X Y i x y := by
  ext z
  simp only [rest,agree,twice,or_comm]

theorem column (p : Ω → ℝ) (C : Ω → Prop) (X Y : Ω → Vec I) (i : I) (x y : Vec I) :
    table p C X Y x y + table p C X Y (flip i x) y =
      mean p (bit fun z => rest C X Y i x y z ∧ Y z i = y i) := by
  simpa only [table,rest,and_comm (a := Y _ = _),and_comm (a := ∀ j, j ≠ i → Y _ j = _)] using
    row p C Y X i y x

end

end Mettapedia.Combinatorics.WitnessRigidity.FairCube
