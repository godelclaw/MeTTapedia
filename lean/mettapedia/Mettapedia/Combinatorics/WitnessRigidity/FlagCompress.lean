import Mettapedia.Combinatorics.WitnessRigidity.FlagQuadratic

/-!
# Induction on proper subspaces

Project the output by any nontrivial kernel. The image bound in
smaller dimension gives all the subspace bounds for the projected
observation, with no hypothesis of associativity.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Flag
open Finset Module
open scoped Classical

open Peirce
variable {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]
  {K : Submodule F V} {B : V →ₗ[F] V →ₗ[F] V}

def Smaller (V : Type*) [AddCommGroup V] [Module F V] [Fintype V] : Prop :=
  ∀ (U : Submodule F V), U ≠ ⊤ → ∀ C : U →ₗ[F] U →ₗ[F] U,
    (∀ x y, C x y = C y x) → 2 ^ finrank F U ≤ #(univ.image (value C))

theorem section_space (S K : Submodule F V) :
    ∃ U : Submodule F V, U ≤ S ∧ Disjoint U K ∧ finrank F U = visible S K := by
  obtain ⟨A,t⟩ := (S ⊓ K : Submodule F V).exists_isCompl
  let U := S ⊓ A
  have p : U ≤ S := inf_le_left
  have d : Disjoint U K := Submodule.disjoint_def.mpr fun x i j =>
    Submodule.disjoint_def.mp t.disjoint _ ⟨i.1,j⟩ i.2
  have r : U ⊔ S ⊓ K = S := by
    unfold U
    rw [inf_sup_assoc_of_le A (inf_le_left : S ⊓ K ≤ S),t.symm.sup_eq_top,
      inf_eq_left.mpr le_top]
  have z : U ⊓ (S ⊓ K) = ⊥ :=
    (d.mono_right (inf_le_right : S ⊓ K ≤ K)).eq_bot
  have a := Submodule.finrank_sup_add_finrank_inf_eq U (S ⊓ K)
  rw [r,z,finrank_bot] at a
  exact ⟨U,p,d,by unfold visible;omega⟩

def compressed (U : Submodule F V) (R : V →ₗ[F] U) (B : V →ₗ[F] V →ₗ[F] V) :
    U →ₗ[F] U →ₗ[F] U where
  toFun x := R.comp ((B x).comp U.subtype)
  map_add' x y := by
    ext z
    simp only [Submodule.coe_add,map_add,LinearMap.comp_apply,LinearMap.add_apply]
  map_smul' t x := by
    ext z
    simp only [Submodule.coe_smul,map_smul,LinearMap.comp_apply,
      RingHom.id_apply,LinearMap.smul_apply]

theorem Smaller.project (s : Smaller V) (n : K ≠ ⊥) (h : ∀ x y, B x y = B y x) :
    Wide K (fun x => K.mkQ (value B x)) := by
  intro S
  obtain ⟨U,i,d,j⟩ := section_space S K
  have t : U ≠ ⊤ := by
    intro u
    rw [u] at d
    exact n ((inf_eq_right.mpr le_top).symm.trans d.eq_bot)
  have p : (K.mkQ.comp U.subtype).ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x g
    apply Subtype.ext
    exact Submodule.disjoint_def.mp d x x.property ((Submodule.Quotient.mk_eq_zero K).mp g)
  obtain ⟨R,a⟩ := (K.mkQ.comp U.subtype).exists_leftInverse_of_injective p
  let C := compressed U (R.comp K.mkQ) B
  have sym (x y : U) : C x y = C y x := congrArg (R.comp K.mkQ) (h x y)
  rw [← j]
  apply (s U t C sym).trans
  refine le_trans (card_le_card ?_) (card_image_le (f := R))
  intro z f
  obtain ⟨x,_,rfl⟩ := mem_image.mp f
  have r : R (K.mkQ x) = x := LinearMap.congr_fun a x
  exact mem_image.mpr ⟨_,mem_image_of_mem _ (mem_points.mpr (i x.property)),
    by change R (K.mkQ (value B x)) = value C x
       rw [value,map_add,map_add,r]
       rfl⟩

end Mettapedia.Combinatorics.WitnessRigidity.Flag
