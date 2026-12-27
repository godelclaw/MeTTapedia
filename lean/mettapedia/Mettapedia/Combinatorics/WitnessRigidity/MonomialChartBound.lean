import Mettapedia.Combinatorics.WitnessRigidity.MonomialChartInjections

/-!
# Factorial support bound after division by the common polynomial gcd

The support estimate is made in the target variables. The source
variables only need to exhibit the common row directions.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MonomialChart
open Finset Matrix MvPolynomial PrimitiveRows
open scoped Classical

variable {r : ℕ} {σ τ K R I : Type*}

variable [Field K] {f : Poly σ K →+* Poly τ K}

def Monomials (A : Matrix (Fin r) I (Poly τ K)) :=
  ∀ i j, ∃ m c, A i j = monomial m c

theorem reduced_injections {A B : ArrayM r (Poly σ K)} {s : Finset (Fin r)}
    (h : Chart f) (red : Reduction A s B) (terms : Monomials (A.map f)) (j : Fin (r+1)) :
    (cof (B.map f) j).support.card ≤ r.descFactorial (r - s.card) := by
  have each (i : Fin r) (l : Fin (r+1)) :
      ∃ m c, (B.map f) i l = monomial m c ∧ (i ∈ s → m = 0) := by
    by_cases mem : i ∈ s
    · obtain ⟨v,e⟩ := red.fixed i mem
      refine ⟨0,v l,?_,fun _ => rfl⟩
      simp only [Matrix.map_apply,e,Function.comp_apply,h.constants,← C_apply]
    obtain ⟨m,c,eq⟩ := terms i l
    exact ⟨m,c,by simpa only [Matrix.map_apply,red.keep i mem] using eq,
      fun hi => (mem hi).elim⟩
  choose m c eq fixed using each
  rw [cof,signed_size]
  exact injections _ s (fun i l => m i (j.succAbove l)) (fun i l => c i (j.succAbove l))
    (fun i l => eq i _) (fun i hi l => fixed i _ hi)

theorem Chart.bound (h : Chart f) {A : ArrayM r (Poly σ K)}
    (big : Full (A.map f)) (dirs : Directions A) (terms : Monomials (A.map f))
    {p : Row r (Poly τ K)} {g : Poly τ K}
    (gp : Content (cof (A.map f)) g) (e : ∀ i, cof (A.map f) i = g * p i)
    (j : Fin (r+1)) :
    (dimension (A.map f)).factorial * (p j).support.card ≤ r.factorial := by
  obtain ⟨s,B,red,size,counts⟩ := h.sizes big dirs gp e
  have le : s.card ≤ r := by simpa using card_le_univ s
  rw [size, ← counts]
  have eq := Nat.factorial_mul_descFactorial (Nat.sub_le r s.card)
  rw [Nat.sub_sub_self le] at eq
  exact (Nat.mul_le_mul_left _ (reduced_injections h red terms j)).trans_eq eq

theorem support_bound {Y : ArrayM r (Poly τ K)}
    (big : Full Y) (terms : Monomials Y) (h : Chart f)
    {A : ArrayM r (Poly σ K)} (dirs : Directions A) (transfer : A.map f = Y)
    {p : Row r (Poly τ K)} {g : Poly τ K}
    (gp : Content (cof Y) g) (e : ∀ i, cof Y i = g * p i)
    (j : Fin (r+1)) :
    (dimension Y).factorial * (p j).support.card ≤ r.factorial := by
  subst Y
  exact h.bound big dirs terms gp e j

end Mettapedia.Combinatorics.WitnessRigidity.MonomialChart
