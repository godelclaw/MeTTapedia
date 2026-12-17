import Mettapedia.Combinatorics.WitnessRigidity.LiftSlope

/-!
# Vertical directions and an affine choice of roots

Suppose the slopes along a family of witness directions take only
opposite, independent values at the chosen roots. Require that their
vertical polars stay on the corresponding lines, with nonzero diagonal.
If the number of directions equals the dimension, there is an affine
choice of roots. This argument allows the signs to vary independently.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity.Lift

variable {I J Z Y : Type*} [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]
  {q : Point I Z → Y} {h : Vec I → Z} {d : J → Z} {b : J → Y}

theorem EitherSign.scalar {a c : Y} (s : EitherSign a c) :
    ∃ t : F, t ≠ 0 ∧ a = t • c := by
  rcases s with rfl|rfl
  · exact ⟨1,one_ne_zero,by simp⟩
  exact ⟨-1,by decide,by simp⟩

theorem EitherSign.mem {a c : Y} (s : EitherSign a c) : a ∈ F ∙ c := by
  obtain ⟨t,_,e⟩ := s.scalar
  exact Submodule.mem_span_singleton.mpr ⟨t,e.symm⟩

theorem sign_of_mem {a c : Y} (n : a ≠ 0) (m : a ∈ F ∙ c) : EitherSign a c := by
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp m
  have ht : ∀ t : F, t = 0 ∨ t = 1 ∨ t = -1 := by decide
  rcases ht t with rfl|rfl|rfl <;> simp_all [EitherSign]

structure Axes (q : Point I Z → Y) (h : Vec I → Z) (d : J → Z) (b : J → Y) : Prop where
  quad : Quadratic q
  zero : q 0 = 0
  base : ∀ x, q (x,0,h x) = 0
  origin : h 0 = 0
  independent : LinearIndependent F b
  signs : ∀ i x, EitherSign (slope q (vertical I Z (d i)) (x,0,h x)) (b i)
  along : ∀ i z, polar q (vertical I Z (d i)) (vertical I Z z) ∈ F ∙ b i
  diagonal : ∀ i, polar q (vertical I Z (d i)) (vertical I Z (d i)) ≠ 0

namespace Axes

variable (p : Axes q h d b)
include p

theorem orthogonal (i j : J) (ne : i ≠ j) :
    polar q (vertical I Z (d i)) (vertical I Z (d j)) = 0 := by
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (p.along i (d j))
  obtain ⟨e,he⟩ := Submodule.mem_span_singleton.mp (p.along j (d i))
  rw [symmetric] at he
  by_cases z : c = 0
  · simpa [z] using hc.symm
  exact (ne (p.independent.eq_of_smul_apply_eq_smul_apply c e i j z (hc.trans he.symm))).elim

variable [Fintype J]

theorem independent_steps : LinearIndependent F d := by
  let L := (p.quad.odd p.zero).comp (vertical I Z)
  have scalar (i : J) : EitherSign (L (d i)) (b i) := by
    have e := p.signs i 0
    rw [p.origin,show ((0,0,0) : Point I Z) = 0 from rfl,slope_zero] at e
    exact e
  choose t ne w using fun i => (scalar i).scalar
  apply LinearIndependent.of_comp L
  refine Fintype.linearIndependent_iff.mpr fun f eq i => ?_
  have r : ∑ j, (f j * t j) • b j = 0 := by
    simpa only [Function.comp_apply,w,smul_smul] using eq
  exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp p.independent
    (fun j => f j * t j) r i)).resolve_right (ne _)

theorem nondegenerate (span : Submodule.span F (Set.range d) = ⊤) (z : Z)
    (kill : ∀ i, polar q (vertical I Z (d i)) (vertical I Z z) = 0) : z = 0 := by
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp
    (show z ∈ Submodule.span F (Set.range d) by rw [span]; exact Submodule.mem_top)
  have g (i : J) : c i = 0 := by
    let L := (p.quad.lin (vertical I Z (d i))).comp (vertical I Z)
    have r : L (∑ j, c j • d j) = 0 := kill i
    rw [map_sum,sum_eq_single i] at r
    · rw [map_smul] at r
      exact (smul_eq_zero.mp r).resolve_right (p.diagonal i)
    · intro j _ ne
      rw [map_smul,show L (d j) = 0 from p.orthogonal i j ne.symm,smul_zero]
    simp
  simp [g]

theorem selection :
    ∃ g : Vec I → Z, (∀ x, q (x,0,g x) = 0) ∧
      ∀ i x, slope q (vertical I Z (d i)) (x,0,g x) =
        polar q (vertical I Z (d i)) (vertical I Z (d i)) := by
  classical
  have e (x : Vec I) : ∃ z, q (x,0,z) = 0 ∧ ∀ i, slope q (vertical I Z (d i)) (x,0,z) =
      polar q (vertical I Z (d i)) (vertical I Z (d i)) := by
    have g (i) := (p.signs i x).chain (sign_of_mem (p.diagonal i) (p.along i (d i))).flip
    obtain ⟨_,⟨t,rfl⟩,ok,all⟩ := fix_slopes p.quad p.zero _ (p.base x) p.orthogonal g
      (LinearMap.range (vertical I Z)) (fun i => ⟨d i,rfl⟩) univ
    refine ⟨h x + t,?_⟩
    simpa [vertical,Prod.mk_add_mk] using And.intro ok all
  choose g ok all using e
  exact ⟨g,ok,fun i x => all x i⟩

theorem affine (span : Submodule.span F (Set.range d) = ⊤) :
    ∃ g : Vec I → Z, (∀ x, q (x,0,g x) = 0) ∧ ∀ x y, g (-(x+y)) = -(g x + g y) := by
  obtain ⟨g,ok,all⟩ := p.selection
  refine ⟨g,ok,fun x y => eq_neg_of_add_eq_zero_left (p.nondegenerate span _ ?_)⟩
  intro i
  let v := vertical I Z (d i)
  let r (x) : Point I Z := (x,0,g x)
  have e (t : Vec I) : polar q v (r t) = polar q v (r 0) :=
    add_left_cancel ((all i t).trans (all i 0).symm)
  have w : vertical I Z (g (-(x+y)) + (g x + g y)) = r (-(x+y)) + (r x + r y) := by
    simp [r,vertical,Prod.mk_add_mk]
  rw [w,p.quad,p.quad,e,e x,e y,← add_assoc,triple]

theorem bound [Module.Finite F Z] : Fintype.card J ≤ finrank F Z :=
  p.independent_steps.fintype_card_le_finrank

end Axes

theorem Axes.strict [Fintype I] [Nonempty I] [Fintype J] {K : Type*} [Fintype K]
    {Q : Point I (Vec K) → Y} {H : Vec I → Vec K} {D : J → Vec K}
    (p : Axes Q H D b) (proj : Exact Q) (many : Fintype.card K ≤ Fintype.card J) :
    Fintype.card I < 2*Fintype.card K := by
  have e : finrank F (Vec K) = Fintype.card K := Module.finrank_pi _
  obtain ⟨g,ok,aff⟩ := p.affine (p.independent_steps.span_eq_top_of_card_eq_finrank'
    (le_antisymm p.bound (e.le.trans many)))
  exact baseline_bound p.quad proj g ok aff

end Mettapedia.Combinatorics.WitnessRigidity.Lift
