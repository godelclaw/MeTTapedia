import MettapediaFourColor.StraightRouteSpacing

/-!
# Five consecutive directions with no pair two or three apart

Every window of length five contains at most two marked positions.
If only five positions on the circle can be blank, this already
forces the circle down to seven or eight. There a nonadjacent pair
either works at once or sits opposite on an eight with no third mark.
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Singles
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Port.Wheel Parallel Ternary Surround.Incidence

open Fin.NatCast
namespace Window
variable {n : ℕ}

def Miss (f : Index n → Prop) :=
  ∀ i, f i → ¬ f (i+2) ∧ ¬ f (i+3)

theorem thin (f : Index n → Prop) [DecidablePred f] (stop : Miss f) :
    5 * (Finset.univ.filter f).card ≤ 2 * (n + 5) := by
  let c (i : Index n) : ℕ := if f i then 1 else 0
  have two (i : Index n) : c i + c (i+1) + c (i+2) + c (i+3) + c (i+4) ≤ 2 := by
    have a := stop i
    have b := stop (i+1)
    have d := stop (i+2)
    rw [show i+1+2 = i+3 by abel,show i+1+3 = i+4 by abel] at b
    rw [show i+2+2 = i+4 by abel] at d
    unfold c
    split_ifs <;> first | decide | grind
  have total := Finset.sum_le_sum (s := Finset.univ) fun i _ => two i
  have shift (j : Index n) : (∑ i, c (i+j)) = ∑ i, c i := Equiv.sum_comp (Equiv.addRight j) c
  have count : (∑ i, c i) = (Finset.univ.filter f).card := by simp [c,Finset.sum_boole]
  simp only [Finset.sum_add_distrib,shift,count,Finset.sum_const,Finset.card_univ,
    smul_eq_mul,Fintype.card_fin] at total
  omega

theorem small (f : Index n → Prop) [DecidablePred f] (high : 7 ≤ n + 5)
    (stop : Miss f) (zero : f 0) {j : Index n} (mj : f j) (ne : j ≠ 0)
    (left : j ≠ 0 + 1) (right : 0 ≠ j + 1) :
    (Finset.univ.filter f).card + 5 < n + 5 := by
  have size := thin f stop
  by_contra! full
  have split : n = 2 ∨ n = 3 := by omega
  have a := stop 0 zero
  have b := stop j mj
  rcases split with rfl|rfl
  · have impossible : ∀ i : Index 2, i = 0 ∨ i = 0+1 ∨ 0 = i+1 ∨
        i = 0+2 ∨ i = 0+3 ∨ 0 = i+2 ∨ 0 = i+3 := by decide
    rcases impossible j with e|e|e|e|e|e|e <;> grind
  have opp : j = 4 := by
    have possible : ∀ i : Index 3, i = 0 ∨ i = 0+1 ∨ 0 = i+1 ∨
        i = 0+2 ∨ i = 0+3 ∨ 0 = i+2 ∨ 0 = i+3 ∨ i = 4 := by decide
    rcases possible j with e|e|e|e|e|e|e|e <;> grind
  subst j
  have sub : Finset.univ.filter f ⊆ ({0,4} : Finset (Index 3)) := by
    intro i m
    have mi := (Finset.mem_filter.mp m).2
    have c := stop i mi
    have possible : ∀ i : Index 3, i = 0 ∨ i = 4 ∨ i = 0+2 ∨ i = 0+3 ∨
        0 = i+2 ∨ 0 = i+3 ∨ i = 4+3 ∨ 4 = i+3 := by decide
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rcases possible i with e|e|e|e|e|e|e|e <;> grind
  have := (Finset.card_le_card sub).trans Finset.card_le_two
  omega

/-- At most six blanks force a mark among the three positions on either
side of any prescribed blank. -/
theorem nearby (f : Index n → Prop) [DecidablePred f] (high : 7 ≤ n + 5)
    (zero : ¬ f 0) (full : n + 5 ≤ (Finset.univ.filter f).card + 6) :
    ∃ i, f i ∧ (i = 0+1 ∨ i = 0+2 ∨ i = 0+3 ∨ 0 = i+1 ∨ 0 = i+2 ∨ 0 = i+3) := by
  have v2 : (2 : Index n).val = 2 := Nat.mod_eq_of_lt (by omega : 2 < n + 5)
  have v3 : (3 : Index n).val = 3 := Nat.mod_eq_of_lt (by omega : 3 < n + 5)
  by_contra! empty
  have bound : (Finset.univ.filter f).card ≤ (Finset.range (n + 5-7)).card := by
    have lower (i : Index n) (m : f i) : 4 ≤ i.val := by
      obtain ⟨l,r,t,_⟩ := empty i m
      have z := mt Fin.ext (show i ≠ 0 from fun e => zero (e ▸ m))
      rw [Fin.val_zero] at z
      rw [zero_add] at l r t
      have a := mt Fin.ext l
      have b := mt Fin.ext r
      have c := mt Fin.ext t
      rw [Fin.val_one] at a
      rw [v2] at b
      rw [v3] at c
      omega
    apply Finset.card_le_card_of_injOn (fun i : Index n => i.val - 4)
    · intro i m
      have mi := (Finset.mem_filter.mp m).2
      have low := lower i mi
      obtain ⟨_,_,_,l,r,t⟩ := empty i mi
      apply Finset.mem_range.mpr
      by_contra! far
      have top := i.isLt
      have eq : i.val + 1 = n + 5 ∨ i.val + 2 = n + 5 ∨ i.val + 3 = n + 5 := by
        change n + 5-7 ≤ i.val - 4 at far
        omega
      rcases eq with e|e|e
      · apply l
        apply Fin.ext
        rw [Fin.val_add,Fin.val_one,e,Fin.val_zero,Nat.mod_self]
      · apply r
        apply Fin.ext
        rw [Fin.val_add,v2,e,
          Fin.val_zero,Nat.mod_self]
      · apply t
        apply Fin.ext
        rw [Fin.val_add,v3,e,
          Fin.val_zero,Nat.mod_self]
    intro i mi j mj e
    change i.val - 4 = j.val - 4 at e
    have low := lower i (Finset.mem_filter.mp mi).2
    have := lower j (Finset.mem_filter.mp mj).2
    apply Fin.ext
    omega
  rw [Finset.card_range] at bound
  omega

end Window

end
end FourColor.Augment.Local.Straight.Surround.Pay.Singles
