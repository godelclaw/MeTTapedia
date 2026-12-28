import Mettapedia.Combinatorics.WitnessRigidity.SharedNotStatus

/-!
# Priority selection with nonuniform costs for changing availability
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SharedNot
open Finset InversionBatches
open scoped Classical

variable {X J : Type*}

noncomputable section

variable {I W : Type*} {R : X → W → Prop} {S : Pool X} {k : ℕ}
variable [Preorder X] {P : X → Prop}
variable {n m : ℕ} {a b w : W} {U : Finset W}

def Offered (R : X → W → Prop) (U : Finset W) (x : X) (w : W) :=
  (∃ i ∈ U, R x i) → R x w

def fallback (R : X → W → Prop) (w : W) : Schedule (Offered R {w}) 1 where
  pick _ := w
  level _ := 0
  valid x := by simp [Offered]
  bound _ := by decide
  rise := monotone_const
  agree _ _ _ _ := rfl

def Schedule.prepend (s : Schedule (Offered R U) n) (w : W) (d : Status (fun x => R x w) m) :
    Schedule (Offered R (insert w U)) (n+m) where
  pick x := if R x w then w else s.pick x
  level x := s.level x + d.level x
  bound x := Nat.add_lt_add_of_lt_of_le (s.bound _) (d.bound _)
  rise _ _ hxy := Nat.add_le_add (s.rise hxy) (d.rise hxy)
  valid x := by
    intro ht
    split
    · assumption
    · rename_i h
      apply s.valid
      simpa [h] using ht
  agree x y hxy h := by
    have hu := s.rise hxy
    have hv := d.rise hxy
    have he : R x w ↔ R y w := d.agree hxy (by omega)
    simp only [he,s.agree hxy (by omega)]

def Schedule.total (s : Schedule (Offered R U) n) (h : ∀ x, ∃ i ∈ U, R x i) :
    Schedule R n := {s with valid := fun x => s.valid x (h x)}

theorem priority (R : X → W → Prop) (u : W) (T : Finset W) (c : W → ℕ)
    (h : ∀ w ∈ T, Nonempty (Status (fun x => R x w) (c w))) :
    Nonempty (Schedule (Offered R (insert u T)) (1 + ∑ w ∈ T, c w)) := by
  induction T using Finset.induction_on with
  | empty => simpa using (show Nonempty _ from ⟨fallback R u⟩)
  | @insert w T hw ih =>
    obtain ⟨s⟩ := ih (fun i hi => h i (mem_insert_of_mem hi))
    obtain ⟨d⟩ := h w (mem_insert_self _ _)
    rw [insert_comm,sum_insert hw,add_comm (c w),← add_assoc]
    exact ⟨s.prepend w d⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SharedNot
