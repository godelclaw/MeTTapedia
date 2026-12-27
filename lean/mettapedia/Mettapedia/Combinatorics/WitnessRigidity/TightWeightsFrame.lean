import Mettapedia.Combinatorics.WitnessRigidity.TightWeightsAvoid
import Mettapedia.Combinatorics.WitnessRigidity.WideMinorsStandard

/-!
# Equality persists under every maximal choice of constant rows
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TightWeights
open Finset Matrix MvPolynomial PrimitiveRows MonomialChart
open scoped Classical

variable {r : ℕ} {σ K I J : Type*}

open WideMinors

variable [Field K] {A B : Table r J (Poly σ K)} {s : Finset (Fin r)}

theorem enough (big : Large A) (f : Frame A s B) : s.card ≤ WideMinors.count A := by
  obtain ⟨t,T,sub,red,sat⟩ := f.close
  rw [sat.count big red]
  exact card_le_card sub

theorem maximal (big : Large A) (f : Frame A s B)
    (size : s.card = WideMinors.count A) : Closed A s B := by
  intro v con mem i out large
  have le := enough big (f.replace con mem large)
  rw [card_insert_of_notMem out,size] at le
  exact Nat.not_succ_le_self _ le

variable {τ : Type*} {φ : Poly σ K →+* Poly τ K}

theorem describe (h : Chart φ) (red : Frame A s B)
    (terms : Monomials (A.map φ)) (j : Fin r → J) :
    Nonempty (Terms ((B.map φ).submatrix id j) s) := by
  have each (i l : Fin r) :
      ∃ m c, B.map φ i (j l) = monomial m c ∧ (i ∈ s → m = 0) := by
    by_cases mem : i ∈ s
    · obtain ⟨v,e⟩ := red.fixed i mem
      refine ⟨0,v (j l),?_,fun _ => rfl⟩
      simp only [Matrix.map_apply,e,Function.comp_apply,h.constants,← C_apply]
    obtain ⟨m,c,eq⟩ := terms i (j l)
    exact ⟨m,c,by simpa only [Matrix.map_apply,red.keep i mem] using eq,
      fun hi => (mem hi).elim⟩
  choose m c eq fixed using each
  exact ⟨⟨m,c,eq,fun i hi l => fixed i l hi⟩⟩

def Attains (Y : Table r J (Poly τ K)) (j : Fin r → J) :=
  ∃ g p : Poly τ K, Content (minors Y) g ∧ minors Y j = g * p ∧
    (WideMinors.count Y).factorial * p.support.card = r.factorial

variable [Fintype J] {j : Fin r → J}

theorem Attains.every (hit : Attains (A.map φ) j) (h : Chart φ) (big : Large A)
    (dirs : Directions A) (f : Frame A s B) (sat : Closed A s B) :
    Sharp ((B.map φ).submatrix id j) s := by
  obtain ⟨g,p,gp,eq,top⟩ := hit
  have full := (chart_large h).mpr big
  obtain ⟨q,hq,_⟩ := gp.reduced full
  obtain ⟨d,term,hd⟩ := reduced h full f.full f.sub (sat.primitive big f dirs) gp hq
  obtain ⟨l,hl⟩ := full
  have same := mul_left_cancel₀ (ne_zero_of_dvd_ne_zero hl (gp.1 l)) (eq.symm.trans (hq j))
  have sz : WideMinors.count (A.map φ) = WideMinors.count A := by
    rw [WideMinors.count,WideMinors.count,chart_constants h]
  change s.card.factorial * (minors (B.map φ) j).support.card = _
  rw [← map_minors,hd,term.size,← same,← sat.count big f,← sz,top]

end Mettapedia.Combinatorics.WitnessRigidity.TightWeights
