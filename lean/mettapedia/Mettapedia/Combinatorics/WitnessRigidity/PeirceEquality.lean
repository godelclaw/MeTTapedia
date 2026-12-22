import Mettapedia.Combinatorics.WitnessRigidity.PeirceStandard

/-!
# Equality in the ternary image bound
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Peirce
open Finset Module
open scoped Classical

variable {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
  {P : V →ₗ[ZMod 3] V →ₗ[ZMod 3] V} {S : Submodule (ZMod 3) V} {x y e : V}

variable [Fintype V]

theorem Laws.block_image (h : Laws P) (u : Block P S e x) :
    ((points S).image (value P)) ⊆
      insert (-e) (univ.image (fun a : ZMod 3 => a • x)) := by
  obtain ⟨i,_,j,k,p⟩ := u
  intro z t
  obtain ⟨y,r,rfl⟩ := mem_image.mp t
  obtain ⟨a,b,rfl⟩ := p _ (mem_points.mp r)
  have f : value P (a • e + b • x) = (a+a*a) • e + (b+a*b+b*a) • x := by
    simp only [value,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      h.swap x e,i.2 e i.1,i.2 x j,k,smul_zero,add_smul,mul_smul,smul_add]
    abel
  rw [f,mem_insert]
  have cases : ∀ a b : ZMod 3, a+a*a = 0 ∨
      a+a*a = -1 ∧ b+a*b+b*a = 0 := by decide
  rcases cases a b with t|⟨t,s⟩
  · right
    rw [t,zero_smul,zero_add]
    exact mem_image_of_mem _ (mem_univ _)
  left
  rw [t,s,zero_smul,add_zero,neg_one_smul]

theorem Laws.standard_count (h : Laws P) (p : Standard P S) :
    #((points S).image (value P)) ≤ 2 ^ finrank (ZMod 3) S := by
  induction p with
  | empty v =>
    exact card_image_le.trans (by rw [size,v,pow_zero,pow_zero])
  | field v b =>
    apply (card_le_card (h.block_image b)).trans
    apply (card_insert_le _ _).trans
    simp [v,image_const]
  | dual v b _ =>
    apply (card_le_card (h.block_image b)).trans
    apply (card_insert_le _ _).trans
    rw [v]
    exact Nat.add_le_add_right (card_image_le.trans (by rw [card_univ,ZMod.card])) 1
  | split d _ _ l r =>
    rw [d.image h,d.dimension,pow_add]
    exact Nat.mul_le_mul l r

theorem Laws.equality (h : Laws P) (c : Closed P S) :
    #((points S).image (value P)) = 2 ^ finrank (ZMod 3) S ↔ Standard P S :=
  ⟨h.standard c,fun p => le_antisymm (h.standard_count p) (h.lower c)⟩

end Mettapedia.Combinatorics.WitnessRigidity.Peirce
