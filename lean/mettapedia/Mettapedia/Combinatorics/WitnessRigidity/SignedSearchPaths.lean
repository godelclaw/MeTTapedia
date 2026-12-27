import Mettapedia.Combinatorics.WitnessRigidity.SignedSearchTree

/-!
# A path remembers precisely enough to splice its two private inputs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SignedSearch
open Finset
open scoped Classical

variable {X Y L J : Type*}

noncomputable section

def Cross (f : X → Y → J) : Prop :=
  ∀ x y u v, f x y = f u v → f x v = f x y

theorem paths (t : Tree X Y L) : ∃ (I : Type) (_ : Fintype I) (f : X → Y → I) (l : I → L),
    Fintype.card I = t.leaves ∧ Cross f ∧ ∀ x y, l (f x y) = t.output x y := by
  induction t with
  | leaf l =>
    exact ⟨Unit,inferInstance,fun _ _ => (),fun _ => l,by simp [Tree.leaves],fun _ _ _ _ _ => rfl,
      fun _ _ => rfl⟩
  | left p a b ha hb =>
    obtain ⟨I,_,f,l,hf,cf,ef⟩ := ha
    obtain ⟨K,_,g,r,hg,cg,eg⟩ := hb
    refine ⟨I ⊕ K,inferInstance,fun x y => if p x then .inl (f x y) else .inr (g x y),
      Sum.elim l r,by simp [Tree.leaves,hf,hg],?_,?_⟩
    · intro x y u v
      by_cases h : p x <;> by_cases k : p u <;> simp [h,k]
      · exact cf x y u v
      · exact cg x y u v
    · intro x y
      by_cases h : p x <;> simp [h,ef,eg,Tree.output]
  | right p a b ha hb =>
    obtain ⟨I,_,f,l,hf,cf,ef⟩ := ha
    obtain ⟨K,_,g,r,hg,cg,eg⟩ := hb
    refine ⟨I ⊕ K,inferInstance,fun x y => if p y then .inl (f x y) else .inr (g x y),
      Sum.elim l r,by simp [Tree.leaves,hf,hg],?_,?_⟩
    · intro x y u v
      by_cases h : p y <;> by_cases k : p v <;> simp [h,k]
      · exact cf x y u v
      · exact cg x y u v
    · intro x y
      by_cases h : p y <;> simp [h,ef,eg,Tree.output]

theorem tiles [Fintype X] [Fintype Y] (t : Tree X Y L) (S : L → X → Y → Prop)
    (ok : ∀ x y, S (t.output x y) x y) :
    ∃ (I : Type) (_ : Fintype I) (l : I → L) (A : I → Finset X) (B : I → Finset Y),
      Fintype.card I = t.leaves ∧ (∀ i, Valid S (l i) (A i) (B i)) ∧
      ∀ x y, ∃! i, x ∈ A i ∧ y ∈ B i := by
  obtain ⟨I,_,f,l,h,c,e⟩ := paths t
  let A := fun i => univ.filter fun x => ∃ y, f x y = i
  let B := fun i => univ.filter fun y => ∃ x, f x y = i
  have E (i) (x) (y) (hx : x ∈ A i) (hy : y ∈ B i) : f x y = i := by
    obtain ⟨v,hv⟩ := (mem_filter.mp hx).2
    obtain ⟨u,hu⟩ := (mem_filter.mp hy).2
    exact (c x v u y (hv.trans hu.symm)).trans hv
  refine ⟨I,‹Fintype I›,l,A,B,h,?_,?_⟩
  · intro i x hx y hy
    rw [← E i x y hx hy,e]
    exact ok x y
  · intro x y
    refine ⟨f x y,⟨?_,?_⟩,fun i hi => (E i x y hi.1 hi.2).symm⟩
    · exact mem_filter.mpr ⟨mem_univ _,y,rfl⟩
    · exact mem_filter.mpr ⟨mem_univ _,x,rfl⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SignedSearch
