import Mettapedia.Combinatorics.WitnessRigidity.PeirceGap

/-!
# The two possible nonzero factors at equality
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Peirce
open Finset Module
open scoped Classical

variable {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
  {P : V →ₗ[ZMod 3] V →ₗ[ZMod 3] V} {S : Submodule (ZMod 3) V} {x y e : V}

/-- Coordinates relative to the identity, with one optional square-zero direction. -/
def Block (P : V →ₗ[ZMod 3] V →ₗ[ZMod 3] V) (S : Submodule (ZMod 3) V) (e x : V) : Prop :=
  Identity P S e ∧ e ≠ 0 ∧ x ∈ S ∧ P x x = 0 ∧
  ∀ y ∈ S, ∃ a b : ZMod 3, a • e + b • x = y

inductive Standard (P : V →ₗ[ZMod 3] V →ₗ[ZMod 3] V) :
    Submodule (ZMod 3) V → Prop where
  | empty {S : Submodule (ZMod 3) V} : finrank (ZMod 3) S = 0 → Standard P S
  | field {S : Submodule (ZMod 3) V} {e : V} : finrank (ZMod 3) S = 1 → Block P S e 0 → Standard P S
  | dual {S : Submodule (ZMod 3) V} {e x : V} : finrank (ZMod 3) S = 2 → Block P S e x → x ≠ 0 → Standard P S
  | split {S A B : Submodule (ZMod 3) V} {e : V} : Split P S A B e → Standard P A → Standard P B → Standard P S

variable [Fintype V]

theorem Identity.line (i : Identity P S e) (j : e ≠ 0) (u : finrank (ZMod 3) S = 1) :
    Block P S e 0 := by
  refine ⟨i,j,S.zero_mem,by simp,?_⟩
  let f (a : ZMod 3) := a • e
  have n : Function.Injective f := fun _ _ g => (smul_left_injective (ZMod 3) j) g
  have t : univ.image f ⊆ points S := by
    intro y p
    obtain ⟨a,_,rfl⟩ := mem_image.mp p
    exact mem_points.mpr (S.smul_mem a i.1)
  have eq := eq_of_subset_of_card_le t (by rw [size,u,card_image_of_injective _ n,card_univ,pow_one])
  intro y p
  obtain ⟨a,_,rfl⟩ := mem_image.mp (eq.symm ▸ (mem_points.mpr p) : y ∈ univ.image f)
  exact ⟨a,0,by simp [f]⟩

theorem Identity.plane (i : Identity P S e) (j : x ∈ S) (k : x ≠ 0)
    (n : Singular P S x) (u : finrank (ZMod 3) S = 2) :
    ∀ y ∈ S, ∃ a b : ZMod 3, a • e + b • x = y := by
  obtain ⟨z,l,m,r⟩ := n
  let f (p : ZMod 3 × ZMod 3) := p.1 • e + p.2 • x
  have inj : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨d,g⟩ q
    change a • e + b • x = d • e + g • x at q
    have t := congrArg (fun y => P y z) q
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,r,i.2 z l,
      smul_zero,add_zero] at t
    have a1 := (smul_left_injective (ZMod 3) m) t
    subst d
    exact Prod.ext rfl ((smul_left_injective (ZMod 3) k) (add_left_cancel q))
  have sub : univ.image f ⊆ points S := by
    intro y p
    obtain ⟨⟨a,b⟩,_,rfl⟩ := mem_image.mp p
    exact mem_points.mpr (S.add_mem (S.smul_mem a i.1) (S.smul_mem b j))
  have eq := eq_of_subset_of_card_le sub (by
    rw [size,u,card_image_of_injective _ inj,card_univ,Fintype.card_prod,pow_two])
  intro y p
  obtain ⟨⟨a,b⟩,_,t⟩ := mem_image.mp (eq.symm ▸ (mem_points.mpr p) : y ∈ univ.image f)
  exact ⟨a,b,t⟩

theorem Laws.dual (h : Laws P) (c : Closed P S) (w : Whole P S)
    (i : Identity P S e) (r : e ≠ 0) (j : x ∈ S) (k : x ≠ 0)
    (n : Singular P S x) (u : finrank (ZMod 3) S = 2) : Block P S e x := by
  have p := i.plane j k n u
  refine ⟨i,r,j,?_,p⟩
  obtain ⟨a,b,g⟩ := p _ (c j j)
  obtain ⟨z,l,m,t⟩ := n
  have v := congrArg (fun y => P y z) g
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,h.assoc,
    i.2 z l,t,map_zero,smul_zero,add_zero] at v
  have : a = 0 := (smul_eq_zero.mp v).resolve_right m
  subst a
  rw [zero_smul,zero_add] at g
  have q : Singular P S (x-b • e) := by
    exact ⟨x,j,k,by rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
      i.2 _ j,g,sub_self]⟩
  have d := h.singular_sub c w j (S.sub_mem j (S.smul_mem b i.1)) ⟨z,l,m,t⟩ q
  rw [sub_sub_cancel] at d
  have : b = 0 := i.separate (by simpa using d)
  subst b
  simpa using g.symm

end Mettapedia.Combinatorics.WitnessRigidity.Peirce
