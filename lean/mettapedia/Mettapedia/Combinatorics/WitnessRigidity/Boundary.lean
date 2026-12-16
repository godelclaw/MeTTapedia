import Mettapedia.Combinatorics.WitnessRigidity.Thin

/-!
# Sharp obstruction at three halves

Six strings on five coordinates form a degree-three ternary indicator.
Every coordinate varies. No two columns are identical or complementary.
Any encoding by constants and copies therefore requires at least five
active labels, even if the relation on those labels is unrestricted.
A pivot also exhibits three extensions of one observation.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq J]
  {f : Finset ι → F} {D : CopyMap ι J} {U : Finset J} {A : Finset (Finset J)}

/-- Every column is nonconstant, and every pair can be distinguished
even if one column is complemented. -/
def Separated (f : Finset ι → F) : Prop :=
  (∀ i b, ∃ x, f x ≠ 0 ∧ bit F i x ≠ flip b 0) ∧
  (∀ i j, i ≠ j → ∀ b, ∃ x, f x ≠ 0 ∧ bit F i x ≠ flip b (bit F j x))

/-- The lower bound only needs that each hit has a representation. -/
theorem Separated.lower (h : Separated f)
    (cover : ∀ x, f x ≠ 0 → ∃ z ⊆ U, D.out z = x) : Fintype.card ι ≤ U.card := by
  rw [← card_univ]
  apply card_le_card_of_injOn D.label
  · intro i _
    by_contra hn
    obtain ⟨x,hx,he⟩ := h.1 i (D.inverted i)
    obtain ⟨z,hz,rfl⟩ := cover x hx
    apply he
    rw [D.read,bit,ite_eq_right (notMem_mono hz hn)]
  · intro i _ j _ eq
    by_contra hn
    obtain ⟨x,hx,he⟩ := h.2 i j hn (xor (D.inverted i) (D.inverted j))
    obtain ⟨z,hz,rfl⟩ := cover x hx
    apply he
    rw [D.read,D.read,eq]
    exact (show ∀ b c : Bool, ∀ u : F, flip b u = flip (xor b c) (flip c u) by decide) _ _ _

theorem Encodes.lower (he : Encodes f D U A) (h : Separated f) : Fintype.card ι ≤ U.card := by
  apply h.lower (D := D)
  intro x hx
  obtain ⟨z,hz,hx⟩ := (he.eq x).mp hx
  exact ⟨z,he.active _ hz,hx⟩

namespace Boundary

abbrev I := Fin 5

def points : Finset (Finset I) :=
  {{2},{0,1,3},{1,2,3},{0,1,2,4},{3,4},{1,2,3,4}}

def table (x : Finset I) : F := if x ∈ points then 1 else 0

theorem indicator : Indicator table := by
  intro x; unfold table; split <;> simp

theorem weight_eq : weight table = 6 := by
  have he : (univ.filter fun x => table x ≠ 0) = points := by ext; simp [table]
  rw [weight,he]
  decide

theorem separate : Separated table := by
  have h₁ : ∀ i : I, ∀ b, ∃ x ∈ points, bit F i x ≠ flip b 0 := by decide
  have h₂ : ∀ i j : I, i ≠ j → ∀ b, ∃ x ∈ points,
      bit F i x ≠ flip b (bit F j x) := by decide
  simpa only [Separated,table,ne_eq,ite_eq_right_iff,one_ne_zero,imp_false,not_not] using
    And.intro h₁ h₂

private theorem cells (Y y : Finset I) :
    cell (twist table) Y y = points.filter (fun x => x ∩ Y = y) := by
  ext x
  simp [mem_cell,twist_ne,table]

private theorem marginal (Y : Finset I) :
    face (twist table) Y ∅ = ∑ x ∈ points with x ∩ Y = ∅, (-1:F)^x.card := by
  rw [face_eq_sum,cells]
  apply sum_congr rfl
  intro x hx
  simp [twist,table,(mem_filter.mp hx).1]

theorem order : Vanishes (twist table) 2 := by
  intro S hs
  rw [marginal]
  rcases Nat.eq_zero_or_pos S.card with h|h
  · rw [card_eq_zero.mp h]
    decide
  · obtain ⟨i,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
    revert i
    decide

theorem degree : DegreeLE table 3 := by
  apply degree_iff.mpr
  rw [Fintype.card_fin]
  exact order

theorem tight : ∀ d < 3, ¬ DegreeLE table d := by
  exact degree.tight (m := 2) (by decide) (by rw [weight_eq]; decide) (by rw [weight_eq]; decide)

theorem triple : Pivot (twist table) {0,2} ∧ (cell table {0,2} {2}).card = 3 := by
  constructor
  · constructor
    · rw [show ({0,2} : Finset I).card = 2 from by decide]
      exact order
    · rw [marginal]; decide
  · rw [← cell_twist, cells]; decide

/-- At the endpoint, even arbitrary relations on four labels fail. -/
theorem obstruction (D : CopyMap I J) (U : Finset J) (hu : U.card = 4) :
    ¬ (∀ x, table x ≠ 0 → ∃ z ⊆ U, D.out z = x) := by
  intro h
  have hl := separate.lower h
  rw [Fintype.card_fin,hu] at hl
  omega

end Boundary
end Mettapedia.Combinatorics.WitnessRigidity
