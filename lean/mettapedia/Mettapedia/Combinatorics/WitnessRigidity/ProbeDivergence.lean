import Mettapedia.Combinatorics.WitnessRigidity.ProbeRestore

/-!
# Preserving divergence in every state of a selector
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ProbeProjection.Wiring
open Finset CrossRead SkipProgram ProbeProjection
open scoped Classical

noncomputable section

variable {I J Q : Type*} [Fintype Q] {p : Wiring I J} {M : Machine J Q}
variable {x : Bits I} {s z : Q} {l : List I} {i : I}

/-- If there is no exit from a chain of fixed queries, keep asking a
designated logical bit in a self-loop. Neither answer escapes. -/
def faithful (p : Wiring I J) (M : Machine J Q) (i : I) : Machine I Q where
  start := M.start
  query s := if p.endpoint M s = none then some i else (p.pull M).query s
  next := (p.pull M).next
  final := (p.pull M).final

theorem faithful_halt (h : Halt (p.faithful M i) x s l z) :
    Halt (p.pull M) x s l z ∧ p.endpoint M z ≠ none := by
  induction h with
  | @stop a he =>
    by_cases ha : p.endpoint M a = none
    · simp [faithful,ha] at he
    exact ⟨.stop (by simpa [faithful,ha] using he),ha⟩
  | @ask a j t z he _ ih =>
    obtain ⟨ht,hz⟩ := ih
    change Halt (p.pull M) x ((p.pull M).next a (x j)) t z at ht
    by_cases ha : p.endpoint M a = none
    · have hnext : (p.pull M).next a (x j) = a := by simp [pull,ha]
      rw [hnext] at ht
      have heq := (ht.unique (.stop (diverges ha).1)).2
      exact False.elim (hz (heq ▸ ha))
    exact ⟨.ask (by simpa [faithful,ha] using he) ht,hz⟩

theorem halt_faithful (i : I) (h : Halt (p.pull M) x s l z)
    (hz : p.endpoint M z ≠ none) : Halt (p.faithful M i) x s l z := by
  induction h with
  | stop he => exact .stop (by simp [faithful,hz,he])
  | @ask a j t z he _ ih =>
    have hn : p.endpoint M a ≠ none := by
      intro ha
      rw [(diverges ha).1] at he
      contradiction
    exact .ask (by simpa [faithful,hn] using he) (ih hz)

theorem faithful_iff (i : I) :
    (∃ u, Halt (p.faithful M i) x s l u ∧ p.endpoint M u = some z) ↔
      ∃ h, Halt M (p.bit x) s h z ∧ p.trace h = l := by
  rw [← reports_iff]
  constructor
  · rintro ⟨u,hu,he⟩
    exact ⟨u,(faithful_halt hu).1,he⟩
  · rintro ⟨u,hu,he⟩
    exact ⟨u,halt_faithful i hu (by simp [he]),he⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ProbeProjection.Wiring
