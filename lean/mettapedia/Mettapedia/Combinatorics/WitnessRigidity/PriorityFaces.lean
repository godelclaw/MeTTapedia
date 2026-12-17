import Mettapedia.Combinatorics.WitnessRigidity.PrioritySharp

/-!
# Monomial tests in decreasing cardinality

Order a named test for each set by decreasing cardinality, breaking
ties by a fixed enumeration. The test for x fails exactly when the
state contains x. The state x itself passes all preceding tests.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Priority

variable {J : Type*} [Fintype J] [DecidableEq J] {K : Type*} [Field K]
  {A D E : Finset (Finset J)} {x y : Finset J} {k d : ℕ}

open OrderDual

abbrev Name (J : Type*) [Fintype J] := Lex (ℕᵒᵈ × Fin (Fintype.card (Finset J)))

omit [DecidableEq J] in
noncomputable def nameOf (x : Finset J) : Name J :=
  toLex (toDual x.card,Fintype.equivFin _ x)

omit [DecidableEq J] in
noncomputable def faceOf (i : Name J) : Finset J :=
  (Fintype.equivFin (Finset J)).symm (ofLex i).2

omit [DecidableEq J] in
@[simp] theorem face_name (x : Finset J) : faceOf (nameOf x) = x := by
  simp [faceOf,nameOf]

omit [DecidableEq J] in
theorem name_inj : Function.Injective (nameOf (J := J)) :=
  Function.LeftInverse.injective face_name

omit [DecidableEq J] in
theorem name_lt (h : nameOf y < nameOf x) : ¬ y ⊆ x := by
  intro sub
  have le : x.card ≤ y.card := by
    rcases Prod.Lex.lt_iff.mp h with l|⟨e,_⟩
    · exact le_of_lt (show x.card < y.card from l)
    exact le_of_eq (show y.card = x.card from e).symm
  exact h.ne (congrArg _ (eq_of_subset_of_card_le sub le))

noncomputable def names (A : Finset (Finset J)) := A.image nameOf

omit [DecidableEq J] in
theorem names_card : (names A).card = A.card := card_image_of_injective _ name_inj

omit [DecidableEq J] in
def forbids (i : Name J) (x : Finset J) := faceOf i ⊆ x

omit [DecidableEq J] in
theorem face_mem {i : Name J} (h : i ∈ names A) : faceOf i ∈ A := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  rwa [face_name]

omit [DecidableEq J] in
theorem face_chain (sub : A ⊆ D) : Chain forbids (↑D) (names A) := by
  intro i hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  refine ⟨x,sub hx,by simp [forbids],?_⟩
  intro j hj lt
  obtain ⟨y,_,rfl⟩ := mem_image.mp hj
  simpa only [forbids,face_name] using name_lt lt

def Downward (D : Finset (Finset J)) : Prop :=
  ∀ ⦃x y⦄, x ∈ D → y ⊆ x → y ∈ D

def space (K : Type*) [Field K] (A : Finset (Finset J)) : Submodule K (Finset J → K) :=
  Submodule.span K (monomial K '' (↑A : Set (Finset J)))

omit [Fintype J] in
theorem mono_mem (hx : x ∈ A) : monomial K x ∈ space K A :=
  Submodule.subset_span ⟨x,hx,rfl⟩

theorem face_certifies (h : E ⊆ A) :
    Certifies (space K A) forbids (↑D) (names E) := by
  intro i hi x _ b
  refine ⟨_,mono_mem (h (face_mem hi)),?_,?_⟩
  · exact (ite_eq_left b).trans_ne one_ne_zero
  exact fun _ _ z => ite_eq_right z

end Priority

end Mettapedia.Combinatorics.WitnessRigidity
