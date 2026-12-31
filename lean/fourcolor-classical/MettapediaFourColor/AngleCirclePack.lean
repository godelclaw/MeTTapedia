import MettapediaFourColor.StraightAngleRead

/-!
# Read a periodic list of neighbour degrees from a single natural number
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Port Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Station Ternary
set_option backward.isDefEq.respectTransparency false

/-- Three bits per tag. The first position is the least significant digit. -/
def pack (f : ℤ → ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => f 0 + 8 * pack (fun i => f (i+1)) d

def digit (p i : ℕ) := p / 8^i % 8

def rotate (d w : ℕ) := w/8 + (w%8)*8^(d-1)

def encode (x : Word) : ℕ := x.1 + 16 * pack x.2 x.1
def size (a : ℕ) := a%16
def number (a : ℕ) := a/16
def next (a : ℕ) := size a + 16 * rotate (size a) (number a)
def decode (a : ℕ) : Word :=
  (size a, fun i => digit (number a) (i % (size a : ℤ)).toNat)

variable {f : ℤ → ℕ} {d : ℕ}

theorem shift (all : ∀ i, Tag (f i)) : ∀ i, Tag ((fun j => f (j+1)) i) := fun i => all (i+1)

theorem small (all : ∀ i, Tag (f i)) (i) : f i < 8 := by
  have := all i
  unfold Tag at this
  omega

theorem at_pos (all : ∀ i, Tag (f i)) (i : ℕ) (h : i < d) :
    digit (pack f d) i = f i := by
  induction d generalizing i f with
  | zero => omega
  | succ d ih =>
    cases i with
    | zero =>
      simp [digit,pack,Nat.mod_eq_of_lt (small all 0)]
    | succ i =>
      specialize ih (shift all) i (by omega)
      simp only [digit,pack,pow_succ',← Nat.div_div_eq_div_mul,
        Nat.cast_succ] at ih ⊢
      have := small all 0
      rw [show (f 0 + 8 * pack (fun i => f (i+1)) d)/8 =
        pack (fun i => f (i+1)) d by omega]
      exact ih

theorem append (f : ℤ → ℕ) (d : ℕ) :
    pack f (d+1) = pack f d + f d * 8^d := by
  induction d generalizing f with
  | zero => simp [pack]
  | succ d ih =>
    calc
      _ = f 0 + 8 * pack (fun i => f (i+1)) (d+1) := rfl
      _ = _ := by
        rw [ih]
        simp only [pack,pow_succ,Nat.cast_succ]
        ring

theorem rotate_pack (all : ∀ i, Tag (f i)) (pos : 0 < d) (period : f d = f 0) :
    rotate d (pack f d) = pack (fun i => f (i+1)) d := by
  cases d with
  | zero => omega
  | succ d =>
    have := small all 0
    rw [rotate,pack,append (fun i => f (i+1)) d]
    rw [Nat.cast_succ] at period
    rw [period,Nat.add_sub_cancel]
    congr 1
    · omega
    · congr 1
      omega

end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
