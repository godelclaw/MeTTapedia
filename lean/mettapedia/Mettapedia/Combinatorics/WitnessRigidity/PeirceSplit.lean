import Mettapedia.Combinatorics.WitnessRigidity.PeirceSingular

/-!
# Orthogonal factors from a splitting idempotent
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Peirce
open Finset Module
open scoped Classical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {P : V →ₗ[K] V →ₗ[K] V} {S : Submodule K V} {x y e : V}

structure Split (P : V →ₗ[K] V →ₗ[K] V) (S A B : Submodule K V) (e : V) : Prop where
  left : A < S
  right : B < S
  first : Closed P A
  second : Closed P B
  fixed : ∀ a ∈ A, P e a = a
  zero : ∀ b ∈ B, P e b = 0
  add : ∀ x ∈ S, ∃ a ∈ A, ∃ b ∈ B, a+b = x

theorem Laws.decompose (h : Laws P) (c : Closed P S) (n : ¬Whole P S) :
    ∃ (A B : Submodule K V) (e : V), Split P S A B e := by
  unfold Whole at n
  push Not at n
  obtain ⟨e,i,j,k,x,p,q⟩ := n
  let A := S ⊓ LinearMap.ker (P e - LinearMap.id)
  let B := S ⊓ LinearMap.ker (P e)
  have f (a : V) : a ∈ A ↔ a ∈ S ∧ P e a = a := by
    simp [A,LinearMap.mem_ker,sub_eq_zero]
  have z (b : V) : b ∈ B ↔ b ∈ S ∧ P e b = 0 := by
    simp [B,LinearMap.mem_ker]
  refine ⟨A,B,e,?_,?_,?_,?_,fun a y => ((f a).mp y).2,fun b y => ((z b).mp y).2,?_⟩
  · exact ⟨inf_le_left,fun l => q ((f x).mp (l p)).2⟩
  · exact ⟨inf_le_left,fun l => k (j.symm.trans ((z e).mp (l i)).2)⟩
  · intro a b m r
    obtain ⟨t,u⟩ := (f a).mp m
    exact (f _).mpr ⟨c t ((f _).mp r).1,by rw [← h.assoc,u]⟩
  · intro a b m r
    obtain ⟨t,u⟩ := (z a).mp m
    exact (z _).mpr ⟨c t ((z _).mp r).1,by rw [← h.assoc,u,map_zero,LinearMap.zero_apply]⟩
  intro y m
  have t := c i m
  have r : P e (P e y) = P e y := by rw [← h.assoc,j]
  exact ⟨_,(f _).mpr ⟨t,r⟩,_,(z _).mpr ⟨S.sub_mem m t,by rw [map_sub,r,sub_self]⟩,
    by abel⟩

variable {A B : Submodule K V}

theorem Split.mixed (d : Split P S A B e) (h : Laws P) (a : x ∈ A) (b : y ∈ B) :
    P x y = 0 := by
  calc
    P x y = P (P e x) y := by rw [d.fixed x a]
    _ = P x (P e y) := by rw [h.swap e x,h.assoc]
    _ = 0 := by rw [d.zero y b,map_zero]

theorem Split.count [Fintype V] (d : Split P S A B e)
    (g : V → V) (m : ∀ a ∈ A, g a ∈ A) (n : ∀ b ∈ B, g b ∈ B)
    (t : ∀ a ∈ A, ∀ b ∈ B, g (a+b) = g a + g b) :
    #((points S).image g) = #((points A).image g) * #((points B).image g) := by
  rw [← card_product]
  symm
  apply card_bij (fun p _ => p.1 + p.2)
  · rintro ⟨x,y⟩ i
    obtain ⟨u,v⟩ := mem_product.mp i
    obtain ⟨a,p,rfl⟩ := mem_image.mp u
    obtain ⟨b,q,rfl⟩ := mem_image.mp v
    exact mem_image.mpr ⟨a+b,mem_points.mpr (S.add_mem (d.left.le (mem_points.mp p))
      (d.right.le (mem_points.mp q))),t a (mem_points.mp p) b (mem_points.mp q)⟩
  · have pick (x y : V) (i : (x,y) ∈ (points A).image g ×ˢ (points B).image g) :
        P e (x+y) = x := by
      obtain ⟨u,v⟩ := mem_product.mp i
      obtain ⟨a,p,rfl⟩ := mem_image.mp u
      obtain ⟨b,q,rfl⟩ := mem_image.mp v
      rw [map_add,d.fixed _ (m a (mem_points.mp p)),d.zero _ (n b (mem_points.mp q)),add_zero]
    rintro ⟨x,y⟩ i ⟨v,z⟩ j r
    change x+y = v+z at r
    have q := (pick x y i).symm.trans ((congrArg (P e) r).trans (pick v z j))
    subst v
    exact Prod.ext rfl (add_left_cancel r)
  intro x i
  obtain ⟨y,j,rfl⟩ := mem_image.mp i
  obtain ⟨a,u,b,v,rfl⟩ := d.add _ (mem_points.mp j)
  exact ⟨(g a,g b),mem_product.mpr ⟨mem_image_of_mem _ (mem_points.mpr u),
    mem_image_of_mem _ (mem_points.mpr v)⟩,(t a u b v).symm⟩

end Mettapedia.Combinatorics.WitnessRigidity.Peirce
