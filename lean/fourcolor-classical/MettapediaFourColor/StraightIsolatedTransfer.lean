import MettapediaFourColor.StraightIsolatedStates

/-!
# A longest path recurrence with a prescribed closing state
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Port.Wheel Parallel Ternary


namespace Transfer

/-- Each slot holds either zero for an unreachable state or one plus a
path cost, clipped at 1023. A clipped path is already over budget. -/
def slot (p i : ℕ) := (p >>> (10*i)) % 1024

def pin (i : ℕ) := 1 <<< (10*i)

def edgeValue (p : ℕ) (e : ℕ × ℕ) :=
  let v := slot p e.1
  if v = 0 then 0 else v + e.2

def best (p : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | e::es => max (edgeValue p e) (best p es)

def action (p : ℕ) : List (List (ℕ × ℕ)) → ℕ
  | [] => 0
  | es::ls => min 1023 (best p es) + 1024 * action p ls

theorem slot_pin (i) : slot (pin i) i = 1 := by
  simp [slot,pin,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,mul_comm]

theorem low (v a : ℕ) (h : v ≤ 1023) : slot (v + 1024 * a) 0 = v := by
  simp [slot,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : v < 1024)]

theorem rest (v a i : ℕ) (h : v ≤ 1023) :
    slot (v + 1024 * a) (i+1) = slot a i := by
  rw [slot,slot,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
    Nat.mul_add,Nat.mul_one,Nat.add_comm (10*i),pow_add,← Nat.div_div_eq_div_mul]
  have e : (v + 1024 * a) / 1024 = a := by omega
  rw [show 2^10 = (1024:ℕ) by decide,e]

theorem read_row (p : ℕ) {i : ℕ} {ls : List (List (ℕ × ℕ))} {es : List (ℕ × ℕ)}
    (h : ls[i]? = some es) :
    slot (action p ls) i = min 1023 (best p es) := by
  induction ls generalizing i with
  | nil => simp at h
  | cons e ls ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at h
      rw [action,low _ _ (min_le_left _ _),h]
    | succ i =>
      rw [action,rest _ _ _ (min_le_left _ _)]
      exact ih (by simpa using h)

theorem take_edge {p i a c : ℕ} {es : List (ℕ × ℕ)} (h : (i, c) ∈ es)
    (lo : min 1023 (1 + a) ≤ slot p i) :
    min 1023 (1 + (a + c)) ≤ min 1023 (best p es) := by
  have b : edgeValue p (i, c) ≤ best p es := by
    induction es with
    | nil => simp at h
    | cons e es ih =>
      rw [best]
      rcases List.mem_cons.mp h with rfl|u
      · exact le_max_left _ _
      exact le_trans (ih u) (le_max_right _ _)
  have m : slot p i ≠ 0 := by omega
  simp [edgeValue,m] at b
  omega

end Transfer


end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
