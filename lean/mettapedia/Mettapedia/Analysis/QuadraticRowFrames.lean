/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Orthonormal frames for quadratic row forms

Every finite-dimensional row map admits lifts of a full orthonormal basis
of its range, including when the input has a gauge kernel. A functional
bounded by the row energy satisfies a finite-frame Bessel inequality.
The bound has no ambient-dimension factor and uses the specified row norm.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Finset Set
open scoped Classical InnerProductSpace
namespace Mettapedia.Analysis.QuadraticRowFrames
section Lifts
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

lemma exists_orthonormal_lifts (L : E→ₗ[ℝ] F) :
    ∃B : Fin (Module.finrank ℝ L.range)→E,
      Orthonormal ℝ (fun r=>L (B r)) ∧
        Submodule.span ℝ (Set.range (fun r=>L (B r)))=L.range :=by
  let v:=stdOrthonormalBasis ℝ L.range
  choose B hB using fun r : Fin (Module.finrank ℝ L.range)=>(v r).property
  refine ⟨B,?_,?_⟩
  · rw [orthonormal_iff_ite]
    intro r t
    rw [hB r,hB t]
    exact (orthonormal_iff_ite.mp v.orthonormal) r t
  · have h:=congrArg (Submodule.map L.range.subtype) v.toBasis.span_eq
    have he : (fun r=>L (B r))=(fun r=>(v r : F)):=funext hB
    rw [he]
    have himage : L.range.subtype '' Set.range v.toBasis=Set.range (fun r=>(v r : F)):=by
      ext x
      constructor
      · rintro ⟨y,⟨r,rfl⟩,rfl⟩
        exact ⟨r,rfl⟩
      · rintro ⟨r,rfl⟩
        exact ⟨v r,⟨r,rfl⟩,rfl⟩
    simpa only [Submodule.map_span,himage,Submodule.map_top,Submodule.range_subtype] using h

end Lifts

lemma dual_bessel {E F I : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype I] [DecidableEq I]
    (L : E→ₗ[ℝ] F) (ell : E→ₗ[ℝ] ℝ) {R : ℝ} (hR : 0≤R)
    (hdual : ∀x,(ell x)^2≤R*‖L x‖^2) (B : I→E)
    (hB : Orthonormal ℝ (fun a=>L (B a))) :
    (∑a : I,(ell (B a))^2)≤R :=by
  let y : I→ℝ:=fun a=>ell (B a)
  change (∑a : I,(y a)^2)≤R
  let U : E:=∑a : I,y a • B a
  have hy : 0≤∑a : I,(y a)^2:=sum_nonneg (fun _ _=>sq_nonneg _)
  have hrow : L U=∑a : I,y a • L (B a):=by simp only [U,map_sum,map_smul]
  have hnorm : ‖L U‖^2=∑a : I,(y a)^2:=by
    rw [hrow,←real_inner_self_eq_norm_sq]
    simpa [pow_two] using hB.inner_sum y y univ
  have heval : ell U=∑a : I,(y a)^2:=by
    simp only [U,map_sum,map_smul,smul_eq_mul,y,pow_two]
  have hsq:=hdual U
  rw [heval,hnorm] at hsq
  by_cases hz : (∑a : I,(y a)^2)=0
  · simpa only [hz] using hR
  · have hh : 0<∑a : I,(y a)^2:=lt_of_le_of_ne hy (Ne.symm hz)
    exact le_of_mul_le_mul_right (by simpa only [pow_two] using hsq) hh

end Mettapedia.Analysis.QuadraticRowFrames
