import Mettapedia.Combinatorics.WitnessRigidity.SparseProjection

/-!
# Representing ternary columns by two Boolean words

A basis of the column space supports both operations needed for
affine observations. It realizes each column as a difference of two
subset sums and it interpolates any assignment of linear coefficients
on that basis.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Syndrome

open Module

variable {ι V : Type*} [DecidableEq ι] [AddCommGroup V] [Module F V]
  {c : ι → V} {d : ι → F} {Y T U A B S x y : Finset ι} {i j : ι}

def total {G : Type*} [AddCommMonoid G] (c : ι → G) (x : Finset ι) := ∑ i ∈ x, c i

structure Columns (c : ι → V) (Y A : Finset ι) : Prop where
  sub : A ⊆ Y
  size : A.card ≤ finrank F V
  change : ∀ i ∈ Y, ∃ x ⊆ A, ∃ y ⊆ A, c i = total c x - total c y
  fit : ∀ d : ι → F, ∃ p : V →ₗ[F] F, ∀ i ∈ A, p (c i) = d i

omit [DecidableEq ι] in
theorem ternary (t : F) (v : V) :
    t • v = (if t = 1 then v else 0) - (if t = -1 then v else 0) := by
  rcases (show ∀ x : F, x = 0 ∨ x = 1 ∨ x = -1 by decide) t with rfl|rfl|rfl <;>
    simp [show (1:F) ≠ -1 by decide,show (-1:F) ≠ 1 by decide]

theorem columns [Module.Finite F V] (c : ι → V) (Y : Finset ι) :
    ∃ A, Columns c Y A := by
  classical
  let f (i : Y) := c i.val
  obtain ⟨κ,k,hk,e,b⟩ := exists_linearIndependent' F f
  let : Fintype κ := Fintype.ofInjective k hk
  let l (j : κ) := (k j).val
  have inj : Function.Injective l := fun _ _ h => hk (Subtype.ext h)
  let A := univ.image l
  have sub (j : ι) (h : j ∈ A) : j ∈ Y := by
    obtain ⟨z,_,rfl⟩ := mem_image.mp h
    exact (k z).property
  refine ⟨A,sub,?_,?_,?_⟩
  · rw [show A = univ.image l from rfl,card_image_of_injective _ inj,card_univ]
    exact b.fintype_card_le_finrank
  · intro i hi
    have mem : c i ∈ Submodule.span F (Set.range (f ∘ k)) := by
      rw [e]
      exact Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
    obtain ⟨w,hw⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp mem
    let pos := univ.filter fun j => w j = 1
    let neg := univ.filter fun j => w j = -1
    refine ⟨pos.image l,image_mono l (subset_univ _),neg.image l,image_mono l (subset_univ _),?_⟩
    rw [← hw,total,total,sum_image inj.injOn,sum_image inj.injOn]
    unfold pos neg
    rw [sum_filter,sum_filter,← sum_sub_distrib]
    exact sum_congr rfl fun j _ => ternary (w j) (c (l j))
  intro d
  let q := (Basis.span b).constr F (d ∘ l)
  obtain ⟨p,hp⟩ := q.exists_extend
  refine ⟨p,?_⟩
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  have v := LinearMap.congr_fun hp (Basis.span b j)
  unfold q at v
  rw [Basis.constr_basis,LinearMap.comp_apply,Basis.span_apply] at v
  exact v

end Syndrome

end Mettapedia.Combinatorics.WitnessRigidity
