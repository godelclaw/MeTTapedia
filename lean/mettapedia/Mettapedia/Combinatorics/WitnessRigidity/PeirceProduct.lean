import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# A quadratic with an associative product

The map is x ↦ x + P x x. Its multiplication need not have an identity.
We use only commutativity, associativity and closure under multiplication.
A common fixed vector and a common null vector for one multiplier can be
preserved while passing to an idempotent.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Peirce
open Finset Module
open scoped Classical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {P : V →ₗ[K] V →ₗ[K] V} {S : Submodule K V} {x y e : V}

structure Laws (P : V →ₗ[K] V →ₗ[K] V) : Prop where
  swap : ∀ a b, P a b = P b a
  assoc : ∀ a b c, P (P a b) c = P a (P b c)

def Closed (P : V →ₗ[K] V →ₗ[K] V) (S : Submodule K V) : Prop :=
  ∀ ⦃a b⦄, a ∈ S → b ∈ S → P a b ∈ S

def value (P : V →ₗ[K] V →ₗ[K] V) (a : V) := a + P a a

def points [Fintype V] (S : Submodule K V) : Finset V :=
  univ.filter (fun x => x ∈ S)

@[simp] theorem mem_points [Fintype V] : x ∈ points S ↔ x ∈ S := by simp [points]

theorem size [Fintype K] [Fintype V] (S : Submodule K V) :
    #(points S) = Fintype.card K ^ finrank K S := by
  rw [← Module.card_eq_pow_finrank,← card_univ]
  exact card_bij (fun a h => (⟨a,mem_points.mp h⟩ : S)) (fun _ _ => mem_univ _)
    (fun _ _ _ _ h => congrArg Subtype.val h) (fun b _ => ⟨b,mem_points.mpr b.property,rfl⟩)

theorem Laws.idempotent (h : Laws P) (T : Finset V) (ne : T.Nonempty)
    (cl : ∀ a ∈ T, ∀ b ∈ T, P a b ∈ T) : ∃ a ∈ T, P a a = a := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    obtain ⟨a,i⟩ := ne
    let B := T.image (P a)
    have sub : B ⊆ T := by
      intro b r
      obtain ⟨c,j,rfl⟩ := mem_image.mp r
      exact cl _ i _ j
    rcases eq_or_ssubset_of_subset sub with eq|lt
    · have r : a ∈ B := eq.symm ▸ i
      obtain ⟨b,j,t⟩ := mem_image.mp r
      let C := T.filter (fun v => P a v = a)
      have k : b ∈ C := mem_filter.mpr ⟨j,t⟩
      rcases eq_or_ssubset_of_subset (show C ⊆ T from filter_subset _ _) with e|l
      · exact ⟨a,i,(mem_filter.mp (show a ∈ C by rw [e];exact i)).2⟩
      suffices p : ∀ a ∈ C, ∀ b ∈ C, P a b ∈ C by
        obtain ⟨d,r,s⟩ := ih C l ⟨b,k⟩ p
        exact ⟨d,l.1 r,s⟩
      intro x u y v
      obtain ⟨p,q⟩ := mem_filter.mp u
      obtain ⟨r,s⟩ := mem_filter.mp v
      exact mem_filter.mpr ⟨cl _ p _ r,by rw [← h.assoc,q,s]⟩
    suffices p : ∀ a ∈ B, ∀ b ∈ B, P a b ∈ B by
      obtain ⟨d,r,s⟩ := ih B lt ⟨_,mem_image_of_mem _ i⟩ p
      exact ⟨d,sub r,s⟩
    intro x u y v
    obtain ⟨z,p,rfl⟩ := mem_image.mp u
    exact mem_image.mpr ⟨_,cl _ p _ (sub v),(h.assoc a z y).symm⟩

theorem Laws.preserve [Fintype V] (h : Laws P) (c : Closed P S) (a : e ∈ S)
    (u : P e x = x) (v : P e y = 0) :
    ∃ b ∈ S, P b b = b ∧ P b x = x ∧ P b y = 0 := by
  let T := (points S).filter fun z => P z x = x ∧ P z y = 0
  have t : e ∈ T := mem_filter.mpr ⟨mem_points.mpr a,u,v⟩
  have w : ∀ p ∈ T, ∀ q ∈ T, P p q ∈ T := by
    intro p i q j
    obtain ⟨m,r,_⟩ := mem_filter.mp i
    obtain ⟨n,l,k⟩ := mem_filter.mp j
    exact mem_filter.mpr ⟨mem_points.mpr (c (mem_points.mp m) (mem_points.mp n)),
      by rw [h.assoc,l,r],by rw [h.assoc,k,map_zero]⟩
  obtain ⟨b,i,j⟩ := h.idempotent T ⟨e,t⟩ w
  exact ⟨b,mem_points.mp (mem_filter.mp i).1,j,(mem_filter.mp i).2⟩

end Mettapedia.Combinatorics.WitnessRigidity.Peirce
