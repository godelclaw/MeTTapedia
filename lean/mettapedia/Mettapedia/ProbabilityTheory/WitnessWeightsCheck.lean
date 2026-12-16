import Mettapedia.ProbabilityTheory.WitnessWeightsPrior

/-! Executable certificates for finite tables. The grid consists of odds, not probabilities. -/
namespace Mettapedia.ProbabilityTheory.WitnessWeights
open Finset
variable {n : ℕ}

instance (P : Profile n) : Decidable (Valid P) := by unfold Valid; infer_instance
instance (P : Profile n) (s : World n) : Decidable (Split P s) := by unfold Split; infer_instance
instance (P : Profile n) (k : Grid n) : Decidable (MatchAt P k) := by unfold MatchAt; infer_instance

def certificates (P : Profile n) := univ.filter (Split P)
def failures (P : Profile n) := univ.filter fun k => ¬ MatchAt P k

def exampleAt (P : Profile n) (k : Grid n) : (Fin n → ℚ) × ℚ × ℚ :=
  let z := odds k
  let prob := fun f => ((mass z (yes P f) : ℕ) : ℚ) / ((mass z f : ℕ) : ℚ)
  (fun i => (z i : ℚ) / (z i + 1), prob (live P), prob P.m)

inductive Report (n : ℕ) where
  | impossible
  | certified (masks : Finset (World n))
  | changed (points : Finset (Grid n))

def diagnose (P : Profile n) : Report n :=
  if Valid P then
    if (certificates P).Nonempty then .certified (certificates P)
    else .changed (failures P)
  else .impossible

theorem example_differs {P : Profile n} (hv : Valid P) {k} (hk : k ∈ failures P) :
    (exampleAt P k).2.1 ≠ (exampleAt P k).2.2 := by
  have pos (f : World n → ℕ) (h : ∃ x, f x ≠ 0) : ((mass (odds k) f : ℕ) : ℚ) ≠ 0 := by
    obtain ⟨x,hx⟩ := h
    have e : 0 < mass (odds k) f := sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨x,mem_univ _, Nat.mul_pos (by simpa using Nat.pos_of_ne_zero hx)
        (prod_pos fun i _ => pow_pos (Nat.succ_pos _) _)⟩
    exact_mod_cast e.ne'
  intro h
  apply (mem_filter.mp hk).2
  unfold MatchAt
  have he := (div_eq_div_iff (pos _ (live_valid hv)) (pos _ hv)).mp h
  rw [mul_comm (mass _ (live P))]
  exact_mod_cast he.symm

/-- The rational numbers returned by the checker are the actual prior and posteriors. -/
theorem example_exact (P : Profile n) (k : Grid n) :
    let p : Fin n → ℝ := fun i => ((exampleAt P k).1 i : ℝ)
    Full p ∧ ((exampleAt P k).2.1 : ℝ) = conditioned P p (live P) ∧
      ((exampleAt P k).2.2 : ℝ) = conditioned P p P.m := by
  let z : Fin n → ℝ := fun i => (odds k i : ℝ)
  have hz : ∀ i, 0 < z i := by intro i; unfold z odds; positivity
  have e : (fun i => ((exampleAt P k).1 i : ℝ)) = toPrior z := by
    funext i
    simp [exampleAt, toPrior,z]
  have m (f : World n → ℕ) :
      (((mass (odds k) f : ℕ) : ℚ) : ℝ) = mass z f := by simp [mass,weight,z]
  dsimp only
  rw [e]
  refine ⟨toPrior_full hz,?_⟩
  rw [conditioned_eq _ (toPrior_full hz),conditioned_eq _ (toPrior_full hz),toOdds_toPrior hz]
  simp only [exampleAt, Rat.cast_div,m,posterior, and_self]

def Correct (P : Profile n) : Report n → Prop
  | .impossible => ¬ Valid P
  | .certified ms => Valid P ∧ Safe P ∧ ms.Nonempty ∧ ∀ s ∈ ms, Split P s
  | .changed ks => Valid P ∧ ¬ Safe P ∧ ks.Nonempty ∧ ∀ k ∈ ks,
      (exampleAt P k).2.1 ≠ (exampleAt P k).2.2 ∧
      posterior P (fun i => (odds k i : ℝ)) (live P) ≠ posterior P (fun i => (odds k i : ℝ)) P.m

theorem diagnose_correct (P : Profile n) : Correct P (diagnose P) := by
  unfold diagnose
  split
  next hv =>
    split
    next h =>
      obtain ⟨s,hs⟩ := h
      exact ⟨hv,split_safe hv (mem_filter.mp hs).2,⟨s,hs⟩,fun _ e => (mem_filter.mp e).2⟩
    next h =>
      have bad : ¬ Safe P := by
        intro e
        obtain ⟨s,hs⟩ := (safe_iff_split hv).mp e
        exact h ⟨s,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
      obtain ⟨k,hk⟩ := not_forall.mp (mt (safe_iff_grid hv).mpr bad)
      exact ⟨hv,bad,⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩,
        fun t ht => ⟨example_differs hv ht,mt (match_iff hv t).mpr (mem_filter.mp ht).2⟩⟩
  next h => exact h

/-- Validate an answer bit carried by each hidden certificate before profiling it. -/
def forcedProfile {H : Type*} (w : World n → Finset (Bool × H)) : Option (Profile n) :=
  let q := fun x => decide (∃ b ∈ w x, b.1 = true)
  if ∀ x, ∀ b ∈ w x, b.1 = q x then some (ofWitnesses q w) else none

theorem forcedProfile_spec {H : Type*} {w : World n → Finset (Bool × H)}
    {P} (h : forcedProfile w = some P) :
    ∀ x, P.m x = (w x).card ∧ ∀ b ∈ w x, b.1 = P.q x := by
  unfold forcedProfile at h
  dsimp only at h
  split at h
  next ha =>
    cases h
    exact fun x => ⟨rfl,ha x⟩
  next => contradiction

theorem forcedProfile_rejects {H : Type*} {w : World n → Finset (Bool × H)}
    {x} {b c} (hb : b ∈ w x) (hc : c ∈ w x) (hne : b.1 ≠ c.1) :
    forcedProfile w = none := by
  cases h : forcedProfile w with
  | none => rfl
  | some P =>
    have e := (forcedProfile_spec h x).2
    exact False.elim (hne ((e b hb).trans (e c hc).symm))

end Mettapedia.ProbabilityTheory.WitnessWeights
