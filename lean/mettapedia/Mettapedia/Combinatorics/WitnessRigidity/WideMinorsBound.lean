import Mettapedia.Combinatorics.WitnessRigidity.WideMinorsTransfer

/-!
# The injection count for a fixed choice of columns

The constant basis is chosen globally. Its restriction to these columns
need not remain independent.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WideMinors
open Finset Matrix MvPolynomial
open scoped Classical

variable {r : ℕ} {σ K R S I J : Type*}

open PrimitiveRows

open MonomialChart

variable {τ : Type*} [Field K] {A B : Table r J (Poly σ K)}
  {f : Poly σ K →+* Poly τ K}

theorem Frame.injections {s : Finset (Fin r)} (red : Frame A s B)
    (h : Chart f) (terms : Monomials (A.map f)) (j : Fin r → J) :
    (minors (B.map f) j).support.card ≤ r.descFactorial (r - s.card) := by
  have each (i : Fin r) (l : J) :
      ∃ m c, (B.map f) i l = monomial m c ∧ (i ∈ s → m = 0) := by
    by_cases mem : i ∈ s
    · obtain ⟨v,e⟩ := red.fixed i mem
      refine ⟨0,v l,?_,fun _ => rfl⟩
      simp only [Matrix.map_apply,e,Function.comp_apply,h.constants,← C_apply]
    obtain ⟨m,c,eq⟩ := terms i l
    exact ⟨m,c,by simpa only [Matrix.map_apply,red.keep i mem] using eq,
      fun hi => (mem hi).elim⟩
  choose m c eq fixed using each
  exact MonomialChart.injections ((B.map f).submatrix id j) s
    (fun i l => m i (j l)) (fun i l => c i (j l))
    (fun i l => eq i _) (fun i hi l => fixed i _ hi)

theorem support_bound [Fintype J] {Y : Table r J (Poly τ K)}
    (big : Large Y) (terms : Monomials Y) (h : Chart f)
    (dirs : Directions A) (transfer : A.map f = Y)
    {p : (Fin r → J) → Poly τ K} {g : Poly τ K}
    (gp : Content (minors Y) g) (e : ∀ i, minors Y i = g * p i)
    (j : Fin r → J) :
    (count Y).factorial * (p j).support.card ≤ r.factorial := by
  subst Y
  have ha := (chart_large h).mp big
  obtain ⟨s,T,red,sat⟩ := ha.close
  obtain ⟨d,term,hd⟩ := reduced h big red.full red.sub (sat.primitive ha red dirs) gp e
  have le : s.card ≤ r := by simpa using card_le_univ s
  have size : count (A.map f) = count A := by rw [count,count,chart_constants h]
  have bound := red.injections h terms j
  rw [← map_minors,hd,term.size] at bound
  rw [size,sat.count ha red]
  have eq := Nat.factorial_mul_descFactorial (Nat.sub_le r s.card)
  rw [Nat.sub_sub_self le] at eq
  exact (Nat.mul_le_mul_left _ bound).trans_eq eq

end Mettapedia.Combinatorics.WitnessRigidity.WideMinors
