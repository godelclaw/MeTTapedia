import Mettapedia.Combinatorics.WitnessRigidity.MonomialChartDenominators

/-!
# Primitive vectors after a change of coordinates

A common factor in the target can only divide a cleared denominator.
Thus a primitive presentation in the source gives precisely the term
counts of the reduced target minors.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MonomialChart
open Finset Matrix MvPolynomial PrimitiveRows
open scoped Classical

variable {r : ℕ} {σ τ K R I : Type*}

variable [Field K] {f : Poly σ K →+* Poly τ K}

theorem Chart.divisor [Fintype I] (h : Chart f) {p : I → Poly σ K} (prim : Primitive p)
    {g : Poly τ K} (div : ∀ j, g ∣ f (p j)) : Single g := by
  choose q eq using div
  obtain ⟨a,u,ha,eu⟩ := h.clear g
  obtain ⟨b,v,hb,ev⟩ := h.common q
  have du : u ∣ a*b := by
    apply prim.cancel
    intro i
    refine ⟨v i,h.inj ?_⟩
    rw [map_mul,map_mul,map_mul,eq,eu,ev]
    rw [mul_assoc, ← mul_assoc (f b), mul_comm (f b) g, mul_assoc g, mul_assoc]
  have dvd : g ∣ f (a*b) := dvd_trans ⟨f a, by rw [eu,mul_comm]⟩ (map_dvd f du)
  exact Single.of_dvd (by rw [map_mul]; exact ha.mul hb) dvd

theorem Chart.full (h : Chart f) {A : ArrayM r (Poly σ K)} :
    Full (A.map f) ↔ Full A := by
  unfold Full
  exact exists_congr fun j => by rw [← map_cof,← map_zero f,h.inj.ne_iff]

theorem Chart.reduced (h : Chart f) {A B : ArrayM r (Poly σ K)}
    (big : Full A) (kept : Kills B (cof A)) (prim : Primitive (cof B))
    {p : Row r (Poly τ K)} {g : Poly τ K}
    (gp : Content (cof (A.map f)) g) (e : ∀ i, cof (A.map f) i = g * p i) :
    ∃ d : Poly τ K, Single d ∧ ∀ j, f (cof B j) = d * p j := by
  have kills : Kills (B.map f) (cof (A.map f)) := by
    intro i
    have eq := congrArg f (kept i)
    simp only [dotProduct,map_sum,map_mul,map_zero,map_cof] at eq
    exact eq
  have full := h.full.mpr big
  obtain ⟨d,hd⟩ := full.proportional kills (gp.quotient full e) e
  have out (i) : f (cof B i) = d * p i := (map_cof _ _ _).trans (hd i)
  exact ⟨d,h.divisor prim (fun i => ⟨p i,out i⟩),out⟩

theorem Chart.sizes (h : Chart f) {A : ArrayM r (Poly σ K)}
    (big : Full (A.map f)) (dirs : Directions A)
    {p : Row r (Poly τ K)} {g : Poly τ K}
    (gp : Content (cof (A.map f)) g) (e : ∀ i, cof (A.map f) i = g * p i) :
    ∃ (s : Finset (Fin r)), ∃ B, Reduction A s B ∧
      dimension (A.map f) = s.card ∧
      ∀ j, (cof (B.map f) j).support.card = (p j).support.card := by
  obtain ⟨s,B,red,sat,prim⟩ := primitive_reduction (h.full.mp big) dirs
  obtain ⟨_,term,eq⟩ := h.reduced (h.full.mp big) red.kills prim gp e
  refine ⟨s,B,red,?_,fun j => ?_⟩
  · rw [dimension, relations_map f h.inj h.constants]
    exact sat.size (h.full.mp big) red
  · rw [← map_cof,eq,term.size]

end Mettapedia.Combinatorics.WitnessRigidity.MonomialChart
