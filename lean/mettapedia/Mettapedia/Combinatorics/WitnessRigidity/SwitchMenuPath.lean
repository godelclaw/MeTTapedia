import Mettapedia.Combinatorics.WitnessRigidity.SwitchMenuExact

/-!
# Four ordered regions suffice once the inputs are restricted to a chain
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SwitchMenu
open Finset InversionBatches SharedNot
open scoped Classical

variable {A B T J : Type*}

noncomputable section

variable [Fintype A] [Fintype B] {u : T → A} {v : T → B}
    {x y : Finset A × Finset B} {w : Option (Option T)} {n k : ℕ}
variable [Nonempty A] [Nonempty B]

def phase (x : Cube A B) : ℕ :=
  if x = ⊥ then 0 else if x = ⊤ then 3 else if x.1 = univ then 2 else 1

omit [Nonempty A] [Nonempty B] in
theorem phase_lt (x : Cube A B) : phase x < 4 := by
  unfold phase
  split_ifs <;> decide

omit [Nonempty A] [Nonempty B] in
theorem phase_mono : Monotone (phase (A := A) (B := B)) := by
  intro x y le
  have hb : y = ⊥ → x = ⊥ := fun h => le_bot_iff.mp (le.trans h.le)
  have ht : x = ⊤ → y = ⊤ := fun h => top_le_iff.mp (h.ge.trans le)
  have hu : x.1 = univ → y.1 = univ :=
    fun h => eq_univ_of_forall (fun i => le.1 (by rw [h];simp))
  unfold phase
  split_ifs <;> first | decide | solve_by_elim

def decode (l r : T) : ℕ → Label T
  | 0 => none
  | 1 => some (some l)
  | 2 => some (some r)
  | _ => some none

omit [Nonempty A] [Nonempty B] in
theorem decodes {l r : T}
    (hl : x.1 ≠ ∅ → u l ∈ x.1) (hr : x.2 ≠ univ → v r ∉ x.2) :
    Valid u v x (decode l r (phase x)) := by
  unfold phase
  split
  · assumption
  split
  · assumption
  next hn =>
    rename_i hb
    split
    next hu =>
      have hv : x.2 ≠ univ := fun h => hn (Prod.ext hu h)
      exact ⟨Or.inl (by rw [hu];simp),Or.inl (hr hv)⟩
    next hu =>
      refine ⟨?_,Or.inr hu⟩
      by_cases he : x.1 = ∅
      · exact Or.inr fun e => hb (Prod.ext he e)
      · exact Or.inl (hl he)

end

end Mettapedia.Combinatorics.WitnessRigidity.SwitchMenu
