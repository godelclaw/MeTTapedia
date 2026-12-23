import Mettapedia.Combinatorics.WitnessRigidity.ObservationLawFinite

/-!
# Sharpness from opposite parity readings

There are k ordinary bits and one parity bit. The two sides have
exactly 2^k worlds each. Every deletion admits a bijective matching.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
open scoped Classical

namespace Parity

variable {I : Type*}

def toggle (i : I) (s : Finset I) := if i ∈ s then s.erase i else insert i s

theorem twice (i : I) : Function.Involutive (toggle i) := by
  intro s
  by_cases hi : i ∈ s
  · simp [toggle,hi,insert_erase hi]
  simp [toggle,hi,erase_insert hi]

theorem other (i j : I) (s : Finset I) (h : j ≠ i) : j ∈ toggle i s ↔ j ∈ s := by
  by_cases hi : i ∈ s <;> simp [toggle,hi,h]

def output (d : Bool) (s : Finset I) : Option I → Bool
  | none => if d then decide (s.card % 2 = 1) else decide (s.card % 2 = 0)
  | some i => decide (i ∈ s)

theorem disjoint (s t : Finset I) : output false s ≠ output true t := by
  intro h
  have he : s = t := by
    ext i
    simpa [output] using congrFun h (some i)
  subst t
  have hn := congrFun h none
  rcases Nat.mod_two_eq_zero_or_one s.card with he|he <;> simp [output,he] at hn

theorem toggle_out (i : I) (s : Finset I) : output false s none = output true (toggle i s) none := by
  simp only [output,Bool.false_eq_true,ite_false,ite_true]
  apply decide_eq_decide.mpr
  by_cases hi : i ∈ s
  · have hh := card_pos.mpr (show s.Nonempty from ⟨i,hi⟩)
    simp [toggle,hi,card_erase_of_mem]
    omega
  simp [toggle,hi]
  omega

def partner : Option I → Equiv.Perm (Finset I)
  | none => Equiv.refl _
  | some i => (twice i).toPerm

theorem retained (i : Option I) (s : Finset I) :
    omitAt i (output false s) = omitAt i (output true (partner i s)) := by
  funext j
  obtain ⟨j,hj⟩ := j
  cases i with
  | none =>
    cases j
    · exact (hj rfl).elim
    rfl
  | some i =>
    cases j with
    | none => exact toggle_out i s
    | some j =>
      have hn : j ≠ i := fun hi => hj (congrArg some hi)
      change decide (j ∈ s) = decide (j ∈ toggle i s)
      simp [other i j s hn]

variable [Fintype I]

def uniform (I : Type*) [Fintype I] (_ : Finset I) : ℝ := 1 / (Fintype.card (Finset I) : ℝ)

theorem law : Law (uniform I) := by
  have hk : 0 < (Fintype.card (Finset I) : ℝ) := by exact_mod_cast Fintype.card_pos
  exact ⟨fun _ => by unfold uniform; positivity, by simp [uniform]⟩

theorem deleted : Deletions (uniform I) (uniform I) (output false) (output true) := by
  intro i z
  exact Fintype.sum_equiv (partner i) _ _ (fun s => by
    simp [Function.comp_apply,retained i s,uniform])

theorem full : gap (uniform I) (uniform I) (output false) (output true) = 1 :=
  separated_gap law law (fun x y _ _ => disjoint x y)

end Parity

end Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
