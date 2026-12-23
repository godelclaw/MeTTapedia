import Mettapedia.Combinatorics.WitnessRigidity.SeedChoiceSelector

/-!
# A full history on the positive side of a decision
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.BlockChoice
open Finset ParityFace Disclosure Disclosure.Strategy
open scoped Classical
open SeedChoice
variable {I W O : Type*} [Fintype I] [DecidableEq I] {f : (I → Bool) → Bool}
/-- Replay pairs the positive inputs whose histories miss at least one bit.
The entire alternating sum is carried by complete positive histories. -/
theorem restrict_complete (v : (I → Bool) → ℤ) (hv : Alternating v)
    (p : Strategy I O) (u : O → Bool) (hp : ∀ x, u (run x p).2 = f x) :
    test v f = ∑ x, if f x = true ∧ (∀ i, i ∈ (run x p).1) then v x else 0 := by
  let fix (l : List I) (x : I → Bool) :=
    if h : ∃ i : I, i ∉ l then ParityFace.flip h.choose x else x
  let e (x) := fix (run x p).1 x
  have he (x) : run x p = run (e x) p := by
    apply agree
    intro i hi
    dsimp [e,fix]
    split
    · rename_i h
      have hh : i ≠ h.choose := fun eq => h.choose_spec (eq ▸ hi)
      exact (flip_away hh x).symm
    rfl
  have hi : Function.Involutive e := by
    intro x
    change fix (run (e x) p).1 (e x) = x
    rw [← he]
    dsimp [e,fix]
    split <;> simp
  let g (x) := (if f x then v x else 0) -
    (if f x = true ∧ (∀ i, i ∈ (run x p).1) then v x else 0)
  have hc : ∑ x, g x = -∑ x, g x := by
    rw [← sum_neg_distrib]
    apply Fintype.sum_equiv hi.toPerm
    intro x
    change g x = -g (e x)
    have hh : f (e x) = f x := by rw [← hp, ← he, hp]
    dsimp [g]
    rw [hh, ← he]
    by_cases h : ∃ i : I, i ∉ (run x p).1
    · have ha : ¬∀ i, i ∈ (run x p).1 := fun ha => h.choose_spec (ha _)
      cases hb : f x <;> simp [ha,e,fix,h,hv _ _]
    push Not at h
    cases hb : f x <;> simp [h]
  have hz : ∑ x, g x = 0 := by omega
  unfold g at hz
  rw [sum_sub_distrib] at hz
  exact sub_eq_zero.mp hz

theorem positive (hf : Full f) (p : Strategy I O) (u : O → Bool)
    (hp : ∀ x, u (run x p).2 = f x) :
    ∃ x, f x = true ∧ ∀ i, i ∈ (run x p).1 := by
  obtain ⟨v,hv,ht⟩ := hf
  by_contra hn
  rw [restrict_complete v hv p u hp] at ht
  exact ht (sum_eq_zero fun x _ => ite_eq_right fun h => hn ⟨x,h⟩)

end Mettapedia.Combinatorics.WitnessRigidity.BlockChoice
