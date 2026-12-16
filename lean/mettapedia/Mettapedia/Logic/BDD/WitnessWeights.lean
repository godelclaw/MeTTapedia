import Mettapedia.ProbabilityTheory.WitnessWeights
import Mettapedia.Logic.BDD.ProbMeTTaEndToEnd

/-!
# Counting hidden explanations in exact ProbMeTTa conditioning

An explanation family is empty exactly off the evidence. Each explanation of a world
contributes the same assignment weight and inherits the compiled query answer.
-/
namespace Mettapedia.Logic.BDDCore
open Mettapedia.ProbabilityTheory.WitnessWeights Finset
open Mettapedia.Logic.LP

noncomputable section
variable {n : ℕ} {H : Type*}

def factOdds (env : Fin n → ENNReal) (i : Fin n) : ℝ :=
  (env i).toReal / (1 - (env i).toReal)

def baseMass (env : Fin n → ENNReal) : ℝ := ∏ i, (1 - (env i).toReal)

def Interior (env : Fin n → ENNReal) := ∀ i, 0 < env i ∧ env i < 1

variable {env : Fin n → ENNReal}

private theorem remaining (h : Interior env) (i) : 0 < 1 - (env i).toReal := by
  apply sub_pos.mpr
  simpa using (ENNReal.toReal_lt_toReal ((h i).2.trans ENNReal.one_lt_top).ne
    ENNReal.one_ne_top).mpr (h i).2

theorem factOdds_pos (h : Interior env) (i) : 0 < factOdds env i :=
  div_pos (ENNReal.toReal_pos (h i).1.ne' ((h i).2.trans ENNReal.one_lt_top).ne)
    (remaining h i)

theorem assignmentWeight_real (h : Interior env) (x : World n) :
    (assignmentWeight env x).toReal = baseMass env * weight (factOdds env) x := by
  unfold assignmentWeight baseMass weight
  rw [ENNReal.toReal_prod, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  cases x i
  · simp [ENNReal.toReal_sub_of_le (h i).2.le ENNReal.one_ne_top]
  · simp [factOdds,mul_div_cancel₀ _ (remaining h i).ne']

theorem weightedSat_real (h : Interior env) (e : World n → Bool) (f : World n → ℕ)
    (hf : ∀ x, f x = if e x then 1 else 0) :
    (weightedSat e env).toReal = baseMass env * mass (factOdds env) f := by
  unfold weightedSat mass
  rw [ENNReal.toReal_sum, mul_sum]
  · apply sum_congr rfl
    intro x _
    cases he : e x <;> simp [hf,he,assignmentWeight_real h]
  · intro x _
    split
    · apply ENNReal.prod_ne_top
      intro i _
      cases hx : x i
      · rw [varWeight_false]
        exact (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top).ne
      · rw [varWeight_true]
        exact ((h i).2.trans ENNReal.one_lt_top).ne
    · simp

/-- Each certificate contributes once, including distinct certificates with the same answer. -/
def explanationMass (env : Fin n → ENNReal) (w : World n → Finset H)
    (q : World n → Bool) : ℝ :=
  ∑ x, ∑ _ ∈ w x, if q x then (assignmentWeight env x).toReal else 0

def explanationProb (env : Fin n → ENNReal) (w : World n → Finset H)
    (q : World n → Bool) : ℝ :=
  explanationMass env w q / explanationMass env w (fun _ => true)

theorem explanationProb_eq (h : Interior env) (w : World n → Finset H) (q : World n → Bool) :
    explanationProb env w q = posterior (ofWitnesses q w) (factOdds env) (ofWitnesses q w).m := by
  have hp : 0 < baseMass env := prod_pos fun i _ => remaining h i
  have sumq (r : World n → Bool) :
      explanationMass env w r = baseMass env *
        mass (factOdds env) (fun x => if r x then (w x).card else 0) := by
    unfold explanationMass mass
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    cases hr : r x <;> simp [hr,assignmentWeight_real h]
    ring
  unfold explanationProb posterior
  rw [sumq,sumq,mul_div_mul_left _ _ hp.ne']
  rfl

theorem probmetta_explanations_exact {σ : LPSignature}
    [IsEmpty σ.functionSymbols] [Nonempty (GroundTerm σ)]
    (state : ProbMeTTaSpaceState σ) (s : Stratification σ)
    (q : GroundAtom σ) (evidence : List (GroundAtom σ))
    (w : World state.numProbFacts → Finset H)
    (h : Interior state.toSourceProgram.probWmcEnv)
    (he : ∀ x, (w x).Nonempty ↔ (state.toSourceProgram.probEvidenceBDD s evidence).eval x = true)
    (hv : ∃ x, (w x).Nonempty)
    (hs : ∃ mask, Split (ofWitnesses (state.toSourceProgram.probQueryEvidenceBDD s q evidence).eval w)
      mask) :
    (state.evalProbGivenExact s q evidence).toReal =
      explanationProb state.toSourceProgram.probWmcEnv w
        (state.toSourceProgram.probQueryEvidenceBDD s q evidence).eval := by
  let prog := state.toSourceProgram
  let Q := prog.probQueryEvidenceBDD s q evidence
  let E := prog.probEvidenceBDD s evidence
  let P := ofWitnesses Q.eval w
  have valid : Valid P := by
    obtain ⟨x,hx⟩ := hv
    exact ⟨x,(card_pos.mpr hx).ne'⟩
  have le (x) : live P x = if E.eval x then 1 else 0 := by
    have hh : P.m x ≠ 0 ↔ E.eval x = true := (Nat.pos_iff_ne_zero.symm.trans card_pos).trans (he x)
    unfold live
    by_cases hx : P.m x = 0
    · simp [hx, mt hh.mpr (not_not.mpr hx)]
    · simp [hx, hh.mp hx]
  obtain ⟨_,eqQ,iffQ⟩ := prog.probQueryEvidenceBDD_spec s q evidence
  obtain ⟨_,eqE,iffE⟩ := prog.probEvidenceBDD_spec s evidence
  have ly (x) : yes P (live P) x = if Q.eval x then 1 else 0 := by
    change (if Q.eval x then live P x else 0) = _
    split
    next hx =>
      have ze : E.eval x = true := (iffE x).mpr ((iffQ x).mp hx).2
      simp [le,ze]
    next => rfl
  have hp : 0 < baseMass prog.probWmcEnv := prod_pos fun i _ => remaining h i
  rw [probmetta_literalState_conditioning_exact, eqQ, eqE, ENNReal.toReal_div,
      weightedSat_real h Q.eval _ ly, weightedSat_real h E.eval _ le,
      mul_div_mul_left _ _ hp.ne', explanationProb_eq h]
  exact ((safe_iff_split valid).mpr hs) _ (factOdds_pos h)

end
end Mettapedia.Logic.BDDCore
