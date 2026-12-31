import MettapediaFourColor.AngleCircleActive

/-!
# Retain a whole ring of neighbouring words in one label
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Port Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Station Ternary EvenWheelBoundaryReading
set_option backward.isDefEq.respectTransparency false

/-- A root and at most ten neighbours. No digit carries into the next
one, including when a neighbouring vertex has degree ten. -/
def radix : ℕ := 2^35

theorem bounded {x : Word} (ok : Regular x) : encode x < radix := by
  have a := bound_pack ok.letters x.1
  have b := ok.upper
  have c := Nat.pow_le_pow_right (by decide : 0 < 8) b
  unfold encode radix
  omega

def stack (f : ℤ → Word) : ℕ → ℕ
  | 0 => 0
  | d+1 => encode (f 0) + radix * stack (fun i => f (i+1)) d

def mark (x : Halo) := encode x.1 + radix * stack x.2 x.1.1
def top (a : ℕ) := a % radix
def body (a : ℕ) := a / radix
def widthAt (a : ℕ) := size (top a)
def firstAt (a : ℕ) := body a % radix
def secondAt (a : ℕ) := body a / radix % radix
def lastAt (a : ℕ) := body a / radix^(widthAt a - 1)
def ahead (a : ℕ) := next (top a) + radix *
    (body a / radix + firstAt a * radix^(widthAt a - 1))
def behind (a : ℕ) := prev (top a) + radix *
    (lastAt a + radix * (body a % radix^(widthAt a - 1)))

def travel : Moves := ⟨ahead,behind⟩

variable {x : Halo} {f : ℤ → Word}

theorem stack_size (ok : ∀ i, Regular (f i)) (d : ℕ) : stack f d < radix^d := by
  induction d generalizing f with
  | zero => simp [stack]
  | succ d ih =>
    rw [stack,pow_succ]
    have := bounded (ok 0)
    specialize ih (f := fun i => f (i+1)) (fun i => ok (i+1))
    unfold radix at *
    omega

theorem stack_extra (f : ℤ → Word) (d : ℕ) :
    stack f (d+1) = stack f d + encode (f d) * radix^d := by
  induction d generalizing f with
  | zero => simp [stack]
  | succ d ih =>
    calc
      _ = encode (f 0) + radix * stack (fun i => f (i+1)) (d+1) := rfl
      _ = _ := by
        rw [ih]
        simp only [stack,pow_succ,Nat.cast_succ]
        ring

theorem top_mark (g : Good x) : top (mark x) = encode x.1 := by
  rw [top,mark,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (bounded (regular (centre g).here))]

theorem body_mark (g : Good x) : body (mark x) = stack x.2 x.1.1 := by
  rw [body,mark,Nat.add_mul_div_left _ _ (by decide : 0 < radix),
    Nat.div_eq_of_lt (bounded (regular (centre g).here)),zero_add]

theorem width_mark (g : Good x) : widthAt (mark x) = x.1.1 := by
  rw [widthAt,top_mark g,size_code (regular (centre g).here)]

theorem here (g : Good x) (i : ℤ) : Regular (x.2 i) := regular (entry g i).here

theorem last_data (g : Good x) :
    body (mark x) % radix^(widthAt (mark x) - 1) = stack x.2 (x.1.1-1) ∧
    lastAt (mark x) = encode (x.2 (-1)) := by
  let d := x.1.1 - 1
  have := (regular (centre g).here).lower
  have e : x.1.1 = d+1 := by unfold d;omega
  have a : x.2 d = x.2 (-1) :=
    (congrArg x.2 (show (d:ℤ) = -1 + (x.1.1 : ℤ) by omega)).trans (g.2 (-1))
  have b := stack_size (here g) d
  rw [lastAt,body_mark g,width_mark g,e,Nat.add_sub_cancel,stack_extra,a]
  have r : 0 < radix^d := pow_pos (by decide) d
  rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt b,Nat.add_mul_div_right _ _ r,
    Nat.div_eq_of_lt b,zero_add]
  exact ⟨rfl,rfl⟩

end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
