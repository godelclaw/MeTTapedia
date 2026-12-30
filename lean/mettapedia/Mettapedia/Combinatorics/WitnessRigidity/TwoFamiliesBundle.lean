import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesSublinear

/-!
# A width cost for realizing binary observations as positive conjunctions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

variable [Fintype I] [Fintype J] {B A : Finset (I ⊕ I × J)}
variable {D' : Finset (Finset (I ⊕ I × J))} {c q : ℕ}

def term (J : Type) [Fintype J] (S : Finset I) : Finset (I ⊕ I × J) :=
  (univ \ S).disjSum (S ×ˢ univ)

def code (J : Type) [Fintype J] (G : Finset (Finset I)) := G.image (term J)

/-- The columns with free core site. -/
def free (A : Finset (I ⊕ I × J)) := univ \ A.toLeft

/-- All columns with at least one pad among the zero sites. -/
def padLabels (B : Finset (I ⊕ I × J)) := B.toRight.image Prod.fst

omit [Fintype I] [Fintype J] in
theorem padLabels_le (B : Finset (I ⊕ I × J)) :
    B.toLeft.card + (padLabels B).card ≤ B.card :=
  (Nat.add_le_add_left card_image_le _).trans_eq card_toLeft_add_card_toRight

theorem mem_left : Sum.inl i ∈ term J S ↔ i ∉ S := by simp [term]

theorem mem_right {j : J} : Sum.inr (i,j) ∈ term J S ↔ i ∈ S := by simp [term]

omit [Fintype J] in
theorem mem_free : i ∈ free A ↔ Sum.inl i ∉ A := by simp [free]

theorem free_term (S : Finset I) : free (term J S) = S := by
  ext i
  simp [mem_free,mem_left]

theorem code_size (J : Type) [Fintype J] (G : Finset (Finset I)) :
    (code J G).card = G.card :=
  card_image_of_injective _ (Function.LeftInverse.injective (g := free) free_term)

theorem term_width (hj : Fintype.card J = c+2) (S : Finset I) :
    (term J S).card = Fintype.card I + S.card*(c+1) := by
  rw [term,card_disjSum,card_sdiff_of_subset (subset_univ _),
    card_product,card_univ,card_univ,hj]
  have := card_le_univ S
  rw [show c+2=c+1+1 by omega,mul_add S.card (c+1),mul_one]
  omega

theorem term_iff : Disjoint (term J S) B ↔ S ⊇ B.toLeft ∧ Disjoint S (padLabels B) := by
  constructor
  · intro h
    refine ⟨fun i hi => by_contra fun hn =>
      disjoint_left.mp h (mem_left.mpr hn) (mem_toLeft.mp hi),disjoint_left.mpr ?_⟩
    intro i hi hx
    obtain ⟨⟨j,k⟩,hj,rfl⟩ := mem_image.mp hx
    exact disjoint_left.mp h (mem_right.mpr hi) (mem_toRight.mp hj)
  rintro ⟨hs,hd⟩
  apply disjoint_left.mpr
  rintro (i|⟨i,j⟩) hi hj
  · exact mem_left.mp hi (hs (mem_toLeft.mpr hj))
  exact disjoint_left.mp hd (mem_right.mp hi)
    (mem_image_of_mem Prod.fst (mem_toRight.mpr hj))

theorem code_iff :
    DNF (code J G) B ↔ ∃ S ∈ G, B.toLeft ⊆ S ∧ Disjoint S (padLabels B) := by
  simp [DNF,code,term_iff]

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
