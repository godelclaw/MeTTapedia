import Mettapedia.Combinatorics.WitnessRigidity.ProofPullbackSequence

/-!
# Exact criterion for an unmodified line-by-line substitution
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ProofPullback
open Finset Mettapedia.Combinatorics.WitnessRigidity.Comparison
open scoped Classical

variable {X Y I : Type*}

noncomputable section

variable {m n : ℕ} {F : Source X Y m} {Q : Map X Y I} {A : Conditions I}
  {D : ℕ → Line I}

/-- Shift every original index by m. A substituted assumption uses a
single initial line twice, without adding any constant or weakening lines. -/
theorem transfer (source : ∀ i, single (F i)) (pre : weakened F Q A)
    (proof : Refutes A n D)
    (tests : ∀ i, i < n → single (fun x y => (D i).holds (Q x y))) :
    RCC F (m+n) (attach F Q D) := by
  have pos := proof.positive
  refine ⟨by omega,by omega,init,?_,?_,?_⟩
  · intro j hj
    by_cases small : j < m
    · have e := init (F := F) (Q := Q) (D := D) ⟨j,small⟩
      change attach F Q D j = _ at e
      exact e.symm ▸ source ⟨j,small⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt small)
    rw [translated]
    exact tests i (by omega)
  · intro j lo hi
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le lo
    rcases proof.steps i (by omega) with a|⟨u,v,s,t,h⟩
    · obtain ⟨r,p⟩ := pre _ a
      have l : r.val < m+i := by omega
      refine ⟨r,r,l,l,?_⟩
      rw [init,translated]
      exact fun x y h _ => p x y h
    exact ⟨m+u,m+v,parents s t h⟩
  rw [Nat.add_sub_assoc pos,translated]
  exact fun _ _ => proof.last _

theorem exact_test [Fintype X] (source : ∀ i, single (F i))
    (pre : weakened F Q A) (proof : Refutes A n D) :
    RCC F (m+n) (attach F Q D) ↔
      ∀ i, i < n → ferrers (fun x y => (D i).holds (Q x y)) := by
  constructor
  · intro h i hi
    have t := h.lines (m+i) (by omega)
    rw [translated] at t
    exact t.nested
  exact fun h => transfer source pre proof (fun i hi => (h i hi).single)

theorem by_probes [Fintype X] (source : ∀ i, single (F i))
    (pre : weakened F Q A) (ok : passes Q) (proof : Refutes A n D) :
    RCC F (m+n) (attach F Q D) :=
  transfer source pre proof (fun i _ =>
    (three.mpr ok) (D i).score (D i).integral (D i).bound)

theorem by_bits [Fintype X] (source : ∀ i, single (F i))
    (pre : weakened F Q A) (ok : localBits Q) (proof : Refutes A n D) :
    RCC F (m+n) (attach F Q D) :=
  by_probes source pre ok.squares.preserves.passes proof

def lower (F : Source X Y m) (b : ℕ) :=
  ∀ n D, RCC F n D → b ≤ n

theorem bound [Fintype X] (source : ∀ i, single (F i))
    (pre : weakened F Q A) (ok : passes Q) {b : ℕ} (lb : lower F b)
    (proof : Refutes A n D) : b-m ≤ n := by
  have := lb _ _ (by_probes source pre ok proof)
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.ProofPullback
