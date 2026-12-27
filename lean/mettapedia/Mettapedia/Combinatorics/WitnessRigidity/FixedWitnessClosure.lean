import Mettapedia.Combinatorics.WitnessRigidity.FixedWitnessExchange

/-!
# The exact threshold is included even without a worst continuation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FixedWitness
open Finset Priced
open scoped Classical

variable {W X : Type*} {R : W → X → Prop} {p : W → X → ℝ}
  {w v : W} {s d t : Finset W} {u : W → ℝ} {x : X} {ε : ℝ}

theorem Intersection.closed (h : ∀ δ : ℝ, ε < δ → Intersection R p w d δ) :
    Intersection R p w d ε := by
  intro b separate
  have one (v) (hv : v ∈ d) : ∃ t : ℝ, ε < t ∧
      ∃ z, R w z ∧ (R v z → b v + t < gap p w v z) := by
    obtain ⟨z,hz,ok⟩ := separate v hv
    by_cases r : R v z
    · obtain ⟨t,gt,lt⟩ := exists_between (show ε < gap p w v z - b v by linarith [ok r])
      exact ⟨t,gt,z,hz,fun _ => by linarith⟩
    exact ⟨ε+1,by linarith,z,hz,fun k => (r k).elim⟩
  choose! t gt test using one
  by_cases ne : d.Nonempty
  · obtain ⟨i,hi,low⟩ := exists_min_image d t ne
    refine h (t i) (gt i hi) b (fun v hv => ?_)
    obtain ⟨z,hz,k⟩ := test v hv
    exact ⟨z,hz,fun r => lt_of_le_of_lt (add_le_add_right (low v hv) _) (k r)⟩
  exact h (ε+1) (by linarith) b (fun v hv => (ne ⟨v,hv⟩).elim)

theorem Intersection.minimum (h : Intersection R p w d ε) (live : ∃ x, R w x)
    (hw : w ∈ d) :
    ∃ r, IsLeast {q | Intersection R p w d q} r := by
  let A := {q | Intersection R p w d q}
  have ne : A.Nonempty := ⟨ε,h⟩
  have b : BddBelow A := ⟨0,fun _ m => Intersection.nonneg m live hw⟩
  refine ⟨sInf A,Intersection.closed (fun δ lt => ?_),fun _ m => csInf_le b m⟩
  obtain ⟨r,hr,l⟩ := exists_lt_of_csInf_lt ne lt
  exact Intersection.weaken hr l.le

/-- Keeping the original row in the set of tests enforces nonnegative slack.
Only its competitors are eligible as replacements. -/
theorem remove_self [DecidableEq W] (live : ∃ x, R w x) (hw : w ∈ d) :
    Intersection R p w d ε ↔ 0 ≤ ε ∧ Uniform R p w (d.erase w) ε := by
  constructor
  · intro h
    exact ⟨h.nonneg live hw,(h.mono live (erase_subset ..)).uniform⟩
  rintro ⟨nn,h⟩
  have t := (h.intersection (notMem_erase w d)).insert nn
  rwa [insert_erase hw] at t

end Mettapedia.Combinatorics.WitnessRigidity.FixedWitness
