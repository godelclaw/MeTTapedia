import Mettapedia.Combinatorics.WitnessRigidity.CoreMinorLimits
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# A valuation place above a specialization of the coordinate ring
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PlaceArc
open Finset Equiv EdgeRank MvPolynomial IsLocalRing
open scoped Classical

variable {K F R I J V T : Type*} [Field K] [Field F] [CommRing R]

/-- A point satisfying the equations of the generic point lifts to a
valuation subring. Equations of the point vanish in the residue field. -/
theorem place (g : R →+* F) (e : R →+* K) (le : RingHom.ker g ≤ RingHom.ker e) :
    ∃ (B : ValuationSubring F) (c : R →+* B),
      (∀ r, B.subtype (c r) = g r) ∧ ∀ r, e r = 0 → residue B (c r) = 0 := by
  let d : {h : R →+* K // RingHom.ker g.rangeRestrict ≤ RingHom.ker h} :=
    ⟨e,by rwa [RingHom.ker_rangeRestrict]⟩
  let f := RingHom.liftOfSurjective g.rangeRestrict g.rangeRestrict_surjective d
  have eq : f.comp g.rangeRestrict = e := RingHom.liftOfSurjective_comp _ _ d
  obtain ⟨B,h,k⟩ := Ideal.image_subset_nonunits_valuationSubring (RingHom.ker f)
    (RingHom.ker_ne_top _)
  let c := g.codRestrict B.toSubring (fun r => h ⟨r,rfl⟩)
  refine ⟨B,c,fun _ => rfl,fun r hr => (residue_eq_zero_iff _).mpr ?_⟩
  apply B.coe_mem_nonunits_iff.mp
  apply k
  refine ⟨g.rangeRestrict r,RingHom.mem_ker.mpr ?_,rfl⟩
  exact (DFunLike.congr_fun eq r).trans hr

/-- All coefficients of a polynomial image can be specialized with the
same place. The residual point may live over a field extension. -/
theorem polynomial (P : I → MvPolynomial J K) (y : I → K)
    (van : ∀ q : MvPolynomial I K, (∀ a, eval (fun i => eval a (P i)) q = 0) → eval y q = 0)
    (g : MvPolynomial J K →+* F) (inj : Function.Injective g) :
    ∃ (B : ValuationSubring F) (φ : K →+* ResidueField B) (c : I → B),
      (∀ i, B.subtype (c i) = g (P i)) ∧ ∀ i, residue B (c i) = φ (y i) := by
  let f := eval₂Hom C P
  have le : RingHom.ker (g.comp f) ≤ RingHom.ker (eval y) := by
    intro q hq
    have zero := inj ((RingHom.mem_ker.mp hq).trans (map_zero g).symm)
    apply RingHom.mem_ker.mpr
    apply van
    intro a
    have eq : eval (fun i => eval a (P i)) = (eval a).comp f := by
      ext <;> simp [f]
    rw [eq,RingHom.comp_apply,zero,map_zero]
  obtain ⟨B,c,hc,h⟩ := place (g.comp f) (eval y) le
  refine ⟨B,(residue B).comp (c.comp C),fun i => c (X i),fun i => ?_,fun i => ?_⟩
  · rw [hc]
    simp [f]
  have z := h (X i - C (y i)) (by simp)
  rw [map_sub,map_sub,sub_eq_zero] at z
  exact z

end Mettapedia.Combinatorics.WitnessRigidity.PlaceArc
