import Mettapedia.Combinatorics.WitnessRigidity.ContingentCritical
import Mettapedia.Combinatorics.WitnessRigidity.ContingentDeadline
import Mettapedia.Combinatorics.WitnessRigidity.ContingentScript

/-!
# Exact arity of comparison at a deadline

Universal comparison of two additional sensors is equivalent to looking
at the common reports of groups up to a precise size. The threshold is
attained on deterministic systems. The implication is about existence
of policies, without a requirement to translate them efficiently.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent
open Finset
universe u
variable (A : Type u) [Fintype A] [Nonempty A] {I C D : Type*}
  {r : I → C → Prop} {s : I → D → Prop} {n : ℕ}

omit [Fintype A] in
theorem Word.critical [DecidableEq A] (n : ℕ) :
    (game A).system.Critical (population A n) n :=
  ⟨never n n,fun _ sub => (iff_missing sub).mpr⟩

/-- All input labellings of a single deterministic test suffice. -/
theorem Word.comparison [DecidableEq A] (tr : ∀ i, ∃ c, r i c) (ts : ∀ i, ∃ d, s i d) :
    (∀ k : State A → I, (game A).system.observed k s (population A n) n →
      (game A).system.observed k r (population A n) n) ↔ Refines r s (Fintype.card A ^ n) := by
  constructor
  · intro test
    obtain ⟨z,e,hz⟩ := size (A := A) n
    have crit := critical A n
    rw [← e] at crit test
    rw [← hz]
    exact crit.forces ts test
  · exact fun small k => (game A).visible.compare k tr ts small (common n)

/-- An exact comparison theorem with a base observation that already
determines acceptance of every immediate answer. -/
theorem visible_iff (tr : ∀ i, ∃ c, r i c) (ts : ∀ i, ∃ d, s i d) :
    (∀ {X : Type u} {O W : Type} [Nonempty W] (M : System X A O W) (o : X → O),
      M.Visible o → ∀ (k : X → I) (p : Set X), System.uniform o p →
        M.observed k s p n → M.observed k r p n) ↔ Refines r s (Fintype.card A ^ n) := by
  classical
  constructor
  · intro test
    exact (Word.comparison A tr ts).mp
      (fun k => test _ _ (Word.game A).visible k _ (Word.common n))
  · intro small X O W _ M o v k p hp
    exact v.compare k tr ts small hp

/-- Without visible verification the exact threshold counts all scripts,
including the time to stop and the terminal witness. -/
theorem arbitrary_iff (W : Type u) [Fintype W] [Nonempty W]
    (tr : ∀ i, ∃ c, r i c) (ts : ∀ i, ∃ d, s i d) :
    (∀ {X : Type u} {O : Type} (M : System X A O W) (k : X → I) (p : Set X),
        M.observed k s p n → M.observed k r p n) ↔
      Refines r s (cap (Fintype.card A) (Fintype.card W) n) := by
  classical
  constructor
  · intro test
    obtain ⟨z,hz,spec⟩ := Blind.sharp (A := A) (W := W) n
    have crit : (Blind.game A W).Critical ↑z n := by
      refine ⟨(spec _).mpr Set.Subset.rfl,fun t sub ne => ?_⟩
      by_contra no
      exact ne (Set.Subset.antisymm sub ((spec _).mp no))
    rw [← hz]
    exact crit.forces ts (fun k => test _ k ↑z)
  · intro small X O M k p
    exact System.arbitrary_compare k tr ts small

end Mettapedia.Combinatorics.WitnessRigidity.Contingent
