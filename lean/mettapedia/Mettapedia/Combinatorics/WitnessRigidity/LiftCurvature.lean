import Mettapedia.Combinatorics.WitnessRigidity.LiftMenus

/-!
# Curvature visible to a family of witness tests

Under an affine dependence on the witness at fixed y, with linear part
independent of x, the system needs at least m trits. The proof uses
only masks of weight zero and one. A more general rank test allows
arbitrary witnesses if the residuals have the indicated separations.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity.Lift

variable {X Y Z I J : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  [AddCommGroup Z] [Module F Z] [DecidableEq I]

theorem line_sum {q : X → Y} (h : Quadratic q) (x v : X) :
    q x + q (x+v) + q (x-v) = polar q v v := by
  have e (u z) : q (u+z) = q u + q z - q 0 + polar q u z := by
    unfold polar
    abel
  have t := e v (-v)
  rw [add_neg_cancel,h.neg] at t
  rw [sub_eq_add_neg,e,e,h.neg]
  calc
    _ = q x + q x + q x + ((q v + q (-v) - q 0 - polar q v v) - q 0) +
        polar q v v := by abel
    _ = _ := by rw [← sub_eq_add_neg] at t; rw [triple,← t,sub_self,zero_add,zero_add]

variable {q : Point I Z → Y}

def delta (i : I) : Point I Z := (Pi.single i 1,0,0)

def curvature (q : Point I Z → Y) (i : I) := polar q (delta i) (delta i)

def bare (q : Point I Z → Y) (x y : Vec I) := q (x,y,0)

theorem slice_sum (h : Quadratic q) (i : I) (x y : Vec I) :
    bare q x y + bare q (x + Pi.single i 1) y + bare q (x - Pi.single i 1) y =
      curvature q i := by
  simpa [delta,Prod.mk_add_mk,Prod.mk_sub_mk,bare,curvature] using
    line_sum h (x,y,0) (delta i)

structure Separates (q : Point I Z → Y) (W : Submodule F Y) (U : I → Submodule F Y) : Prop where
  base : ∀ x, bare q x 0 ∈ W
  unit : ∀ i x, x i ≠ 0 → bare q x (Pi.single i 1) ∈ U i
  reject : ∀ i, bare q 0 (Pi.single i 1) ∉ U i

namespace Separates

variable {W : Submodule F Y} {U : I → Submodule F Y} (p : Separates q W U)
include p

theorem member (h : Quadratic q) (i : I) : curvature q i ∈ W := by
  rw [← slice_sum h i 0 0]
  exact W.add_mem (W.add_mem (p.base _) (p.base _)) (p.base _)

theorem other (h : Quadratic q) {i j : I} (ne : i ≠ j) : curvature q j ∈ U i := by
  rw [← slice_sum h j (Pi.single i 1) (Pi.single i 1)]
  exact (U i).add_mem ((U i).add_mem (p.unit i _ (by simp))
    (p.unit i _ (by simp [ne]))) (p.unit i _ (by simp [ne]))

theorem personal (h : Quadratic q) (i : I) : curvature q i ∉ U i := by
  rw [← slice_sum h i 0 (Pi.single i 1)]
  intro v
  have a := (U i).sub_mem ((U i).sub_mem v
    (p.unit i (0-Pi.single i 1) (by simp))) (p.unit i (0+Pi.single i 1) (by simp))
  exact p.reject i (by simpa only [add_sub_cancel_right] using a)

theorem lower [Fintype I] [Module.Finite F W] (h : Quadratic q) :
    Fintype.card I ≤ finrank F W := by
  let c (i) : W := ⟨_,p.member h i⟩
  have g : LinearIndependent F c := by
    refine Fintype.linearIndependent_iff.mpr fun f t i => ?_
    have a : ∑ j, f j • curvature q j = 0 := by
      simpa [c] using congrArg W.subtype t
    rw [← add_sum_erase _ _ (mem_univ i)] at a
    have e : f i • curvature q i ∈ U i := by
      rw [eq_neg_of_add_eq_zero_left a]
      exact (U i).neg_mem ((U i).sum_mem fun j hj =>
        (U i).smul_mem _ (p.other h (Ne.symm (mem_erase.mp hj).1)))
    by_contra b
    exact p.personal h i (by simpa [inv_smul_smul₀ b] using (U i).smul_mem (f i)⁻¹ e)
  exact g.fintype_card_le_finrank

end Separates

omit [DecidableEq I] in
theorem residual (proj : Exact q) (A : Vec I → Z →ₗ[F] Y)
    (form : ∀ x y z, q (x,y,z) = bare q x y + A y z) (x y : Vec I) :
    bare q x y ∈ (A y).range ↔ Valid x y := by
  rw [← proj]
  constructor
  · rintro ⟨z,h⟩
    exact ⟨-z,by rw [form,map_neg,h,add_neg_cancel]⟩
  rintro ⟨z,h⟩
  rw [form] at h
  exact ⟨-z,by rw [map_neg,eq_neg_of_add_eq_zero_right h,neg_neg]⟩

theorem affine_witness [Fintype I] [Module.Finite F Z] (h : Quadratic q) (proj : Exact q)
    (A : Vec I → Z →ₗ[F] Y) (form : ∀ x y z, q (x,y,z) = bare q x y + A y z) :
    Fintype.card I ≤ finrank F Z := by
  have sep : Separates q (A 0).range (fun i => (A (Pi.single i 1)).range) := by
    constructor
    · exact fun x => (residual proj A form _ _).mpr (fun _ _ => rfl)
    · intro i x ne
      apply (residual proj A form ..).mpr
      intro j z
      have g : j ≠ i := by rintro rfl; contradiction
      simp [g]
    intro i r
    simpa using (residual proj A form ..).mp r i rfl
  exact (sep.lower h).trans (A 0).finrank_range_le

end Mettapedia.Combinatorics.WitnessRigidity.Lift
