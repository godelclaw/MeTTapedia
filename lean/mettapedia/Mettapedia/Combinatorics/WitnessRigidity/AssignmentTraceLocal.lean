import Mettapedia.Combinatorics.WitnessRigidity.AssignmentTraceCrossing

/-!
# Local rigidity when the constant space omits ones

If the column basis bound is attained, all constant rows vanish
on every position outside any one basis of the selected columns.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AssignmentTrace
open Finset Matrix MvPolynomial PrimitiveRows WideMinors GenericCompletion
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

open LaminarMinors MonomialChart ReachableRows

variable [Field K] {s : Finset (Fin r)} {j : Fin r → J} {D : Table r J K} {B : Table r J (Poly σ K)} [Fintype σ] {U : σ → Set (Fin r × J)} [Fintype J]

theorem vanish (rect : Rectangles U) (big : Large (linear K U))
    (root : 1 ∈ outputs (linear K U)) {l : J}
    (avoid : ∀ {e : σ} {L : Set (Fin r)} {R : Set J}, U e = L ×ˢ R →
      flag K L ∉ outputs (linear K U) → l ∉ R) :
    ∀ v ∈ constants (linear K U), v l = 0 := by
  choose L R eq using rect
  have sub : constants (linear K U) ≤ Submodule.span K {v : J → K | v l = 0} := by
    apply (rectangles_sum K eq).generators big (KernelDerivative.alternatives eq)
    intro t out _ _
    cases t with
    | none => exact (out root).elim
    | some e => exact ite_eq_right (avoid (eq e) out)
  intro v hv
  have mem := sub hv
  clear hv
  induction mem using Submodule.span_induction with
  | mem _ h => exact h
  | zero => rfl
  | add v w _ _ a b => simp [a,b]
  | smul c v _ a => simp [a]

def ExactAt (Y : Table r J (Poly σ K)) (j : Fin r → J) :=
  ∃ g p : Poly σ K, Content (minors Y) g ∧ minors Y j = g * p ∧
    p.support.card = profile (constants Y) j

omit [Fintype σ] in
theorem size {A : Table r J (Poly σ K)} {φ : Poly σ K →+* Poly σ K}
    (h : Chart φ) (big : Large A) (f : Frame A s B) (sat : Closed A s B)
    (dirs : Directions A) (hit : ExactAt (A.map φ) j) :
    (minors (B.map φ) j).support.card = profile (constants A) j := by
  have full := (chart_large h).mpr big
  obtain ⟨g,p,gp,eq,n⟩ := hit
  obtain ⟨q,hq,_⟩ := gp.reduced full
  obtain ⟨d,term,hd⟩ := reduced h full f.full f.sub (sat.primitive big f dirs) gp hq
  obtain ⟨l,hl⟩ := full
  have same := mul_left_cancel₀ (ne_zero_of_dvd_ne_zero hl (gp.1 l)) (eq.symm.trans (hq j))
  rw [← map_minors,hd,term.size,← same,n,chart_constants h]

theorem rigid (lam : Laminar U) (rect : Rectangles U) (big : Large (board K U))
    (root : 1 ∉ constants (board K U)) (hj : Function.Injective j) (hit : ExactAt (board K U) j)
    {x : Finset (Fin r)} (card : x.card = WideMinors.count (board K U))
    (free : IndependentOn (constants (board K U)) j x) {l : Fin r} (hl : l ∉ x) :
    ∀ v ∈ constants (board K U), v (j l) = 0 := by
  have h := lam.forest.chart K
  rw [← lam.transfer K] at big root hit card free ⊢
  rw [WideMinors.count,chart_constants h] at card
  rw [chart_constants h] at root free ⊢
  have one := KernelDerivative.root.resolve_right root
  have ha := (chart_large h).mp big
  obtain ⟨t,M,f,sat⟩ := ha.close
  obtain ⟨w,_,fixed,sp⟩ := sat.basis ha f
  have span := sp.trans (pad_span w).symm
  have dim := sat.count ha f
  have full := size h ha f sat (rect.directions K) hit
  rw [← intrinsic span dim hj] at full
  have rows : ∀ i : t, (M.map (change K (ancestors U))) i.val = C ∘ (pad w) i.val := by
    intro i
    funext k
    simp [pad_row,Matrix.map_apply,fixed,h.constants]
  apply vanish rect ha one
  intro e L R he out
  exact blocked ha f sat (rect.directions K) one (lam.transfer K) rows hj full he out
    (card.trans dim) ((independent_iff span j x).mp free) hl

end Mettapedia.Combinatorics.WitnessRigidity.AssignmentTrace
