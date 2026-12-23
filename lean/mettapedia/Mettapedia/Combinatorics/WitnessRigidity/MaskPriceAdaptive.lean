import Mettapedia.Combinatorics.WitnessRigidity.MaskPriceMate

/-!
# A choice based on the other positions of the left half
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.MaskPrice
open Finset ParityFace LocalCertificate.Cylinder
open scoped Classical
namespace TwoHalves
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {p : Word G → Bool} {ψ : Equiv.Perm G}
variable {x : Word G} {a b : NZ G}

def first (a : NZ G) : Finset (Site G) :=
  (univ.erase a).image Sum.inl

theorem left_eq (x y : Word G) (h : ∀ i, x (.inl i) = y (.inl i)) :
    left x = left y := by
  apply sum_congr rfl
  intro i _
  cases i with
  | inl a => simp [h]
  | inr b => simp

omit [Fintype G] in
theorem same (h : Binary G) (ψ : Equiv.Perm G) (a : NZ G) (g : G) :
    mate ψ a (g + a.val) = mate ψ a g := by
  have hn (z : G) : -z = z := neg_eq_of_add_eq_zero_right (h z)
  apply Subtype.ext
  simp only [mate,add_assoc,h _,add_zero,sub_eq_add_neg,hn]
  exact add_comm _ _

theorem determined (h : Binary G) (ψ : Equiv.Perm G) (a : NZ G)
    (x y : Word G) (he : ∀ i ∈ first a, x i = y i) :
    mate ψ a (left x) = mate ψ a (left y) := by
  have hh (i : NZ G) (hi : i ≠ a) : x (.inl i) = y (.inl i) :=
    he _ (mem_image_of_mem Sum.inl (mem_erase.mpr ⟨hi,mem_univ i⟩))
  by_cases ha : x (.inl a) = y (.inl a)
  · rw [left_eq x y (fun i => if hi : i = a then hi.symm ▸ ha else hh i hi)]
  have heq : left (flip (.inl a) x) = left y := by
    apply left_eq
    intro i
    by_cases hi : i = a
    · subst i
      rw [flip_at]
      revert ha
      cases x (.inl a) <;> cases y (.inl a) <;> decide
    simp [flip_away (show Sum.inl i ≠ (Sum.inl a : Site G) by simp [hi]),hh i hi]
  rw [← heq,(left_flip h x a).1,same h]

theorem choose_pair (h : Binary G) (hp : Alternates p) (ψ : Equiv.Perm G) (a : NZ G) :
    ∃ u : QueryTree (Site G) Bool Bool (Fintype.card (Site G)),
      Fresh ∅ u ∧ Solves (Value (test ψ p)) u ∧
      ∀ x, p x ≠ test ψ p x → omitted u x = pair a (mate ψ a (left x)) := by
  let C := fun x => pair a (mate ψ a (left x))
  have hd (x) : Disjoint (first a) (C x) := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨j,hj',rfl⟩ := mem_image.mp hi
    simp [C,pair,(mem_erase.mp hj').1] at hj
  have he (x y) (ha : ∀ i ∈ first a, x i = y i) : C x = C y :=
    congrArg (pair a) (determined h ψ a x y ha)
  obtain ⟨u,hu,hv,hw⟩ := select (test ψ p) (first a) C hd he
  refine ⟨u,hu,hv,fun x hx => ?_⟩
  rw [hw,selected,leave,ite_eq_left (matched h hp hx a).2]

end TwoHalves

end Mettapedia.Combinatorics.WitnessRigidity.MaskPrice
