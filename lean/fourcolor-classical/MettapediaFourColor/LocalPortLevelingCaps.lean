import MettapediaFourColor.LocalPortLevelingLimit

/-!
# Two legal cycle caps with arbitrarily large separation
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Leveling
open Zigzag Rails

inductive Cap : Colour → Colour → Ribbon → Prop
  | nil (a) : Cap a a []
  | next {a b c d : Colour} {l : Ribbon} :
      Rails.triple a b c → Cap c d l → Cap a d (b :: l)

variable {a b c : Colour} {l r : Ribbon}

theorem Cap.append (h : Cap a b l) (v : Cap b c r) : Cap a c (l ++ r) := by
  induction h with
  | nil => exact v
  | next p _ ih => exact .next p (ih v)

theorem repeat_pair (t : Rails.triple a b c) (n : ℕ) :
    Cap a a (List.replicate (2*n) b) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    rw [Nat.mul_succ,List.replicate_succ,List.replicate_succ]
    exact .next t (.next ⟨t.2.2.symm,t.2.1.symm,t.1.symm⟩ ih)

theorem pair_cap (n : ℕ) : Cap 2 2 (pairs n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    exact .next (c := 1) (by unfold Rails.triple; decide)
      (.next (c := 2) (by unfold Rails.triple; decide)
        (.next (c := 0) (by unfold Rails.triple; decide)
        (.next (by unfold Rails.triple; decide) ih)))

theorem legal (n : ℕ) : Cap 1 1 (runs n) ∧ Cap 2 2 (stripes n) := by
  constructor
  · have l := repeat_pair (a := 1) (b := 0) (c := 2) (by unfold Rails.triple; decide) (2*n+1)
    have r := repeat_pair (a := 0) (b := 1) (c := 2) (by unfold Rails.triple; decide) (2*n)
    rw [show 2*(2*n+1) = 4*n+2 by omega] at l
    rw [show 2*(2*n) = 4*n by omega] at r
    rw [runs,List.append_assoc,List.append_assoc]
    exact l.append (.next (by unfold Rails.triple; decide)
      (r.append (.next (by unfold Rails.triple; decide) (.nil _))))
  have m : Cap 2 2 [0,2,2,0] :=
    .next (c := 1) (by unfold Rails.triple; decide)
        (.next (c := 0) (by unfold Rails.triple; decide)
      (.next (c := 1) (by unfold Rails.triple; decide)
        (.next (by unfold Rails.triple; decide) (.nil _))))
  exact ((pair_cap n).append m).append (pair_cap n)

theorem eventual (n : ℕ) (u : 0 < n) :
    ∃ m, Passage m (runs n) (stripes n) := by
  apply reachable.mpr
  have rd := (by decide +kernel : ∀ i : Colour, i = 0 ∨ i = 1 ∨ i = 2)
  constructor
  · apply List.perm_iff_count.mpr
    intro d
    rcases rd d with rfl|rfl|rfl <;>
      simp [runs,stripes,List.count_replicate,(blocks _ _).1] <;> omega
  left
  intro d
  rcases rd d with rfl|rfl|rfl <;> simp [runs,List.mem_replicate,u.ne']

/-- If the ends can be chosen together, one repeated colour works on any
number of rings. Alternate the two other colours around each end cycle. -/
theorem fresh (n m : ℕ) :
    ∃ l : Ribbon, l.length = (runs n).length ∧ Cap 1 1 l ∧ Passage m l l := by
  let l := List.replicate (2*(4*n+2)) (0 : Colour)
  have size : l.length = (runs n).length := by simp [l,runs]; omega
  have cap : Cap 1 1 l := repeat_pair (c := 2) (by unfold Rails.triple; decide) _
  refine ⟨l,size,cap,?_⟩
  have idle : Row l l := ⟨1,Line.idle 1 (by simp [l])⟩
  induction m with
  | zero => exact .nil _
  | succ m ih => exact .step idle ih

end Leveling

end
end FourColor.Augment.Local.Port.Height
