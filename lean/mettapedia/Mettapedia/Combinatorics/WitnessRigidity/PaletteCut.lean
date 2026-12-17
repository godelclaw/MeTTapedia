import Mettapedia.Combinatorics.WitnessRigidity.LiftCurvature

/-!
# Quadratic maps separating valid inputs

Write a map as one scalar reading q and residual coordinates R.
When each nonzero value of q identifies at most one valid output,
affine recoding makes the residual coordinates vanish on those two fibers.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Palette

open Lift

abbrev Input (I : Type*) := Vec I × Vec I

def rise {I : Type*} : Vec I →ₗ[F] Input I := LinearMap.inr F _ _

def Signs {I : Type*} (x : Vec I) : Prop := ∀ i, x i ≠ 0

def Separating {I Y : Type*} (P : Input I → Y) : Prop :=
  ∀ a b, P a = P b → Valid a.1 a.2 → Valid b.1 b.2

structure Cut {I J : Type*} (q : Input I → F) (R : J → Input I → F) : Prop where
  quad : Quadratic q
  row : ∀ j, Quadratic (R j)
  agree : ∀ p : Input I, Valid p.1 p.2 → q p ≠ 0 → ∀ j, R j p = 0
  separate : ∀ a b, q a = q b → (∀ j, R j a = R j b) → Valid a.1 a.2 → Valid b.1 b.2

variable {I J : Type*} {q : Input I → F} {R : J → Input I → F}

theorem signs_valid {x : Vec I} (s : Signs x) (y : Vec I) : Valid x y :=
  fun i z => (s i z).elim

theorem Cut.at_origin (h : Cut q R) {v : Vec I} (a : q 0 = q (rise v))
    (b : ∀ j, R j 0 = R j (rise v)) : v = 0 :=
  funext fun i => h.separate _ _ a b (fun _ _ => rfl) i rfl

section Lines

variable {X : Type*} [AddCommGroup X] [Module F X] {f : X → F}

def sq (f : X → F) (v : X) := -polar f v v

def tilt (f : X → F) (v p : X) := f v - f 0 - sq f v + polar f v p

omit [Module F X] in
theorem tilt_move (h : Quadratic f) (p v w : X) :
    tilt f v (p+w) = tilt f v p + polar f v w := by
  rw [tilt,tilt,h,add_assoc]

omit [Module F X] in
theorem tilt_add (p v : X) : f (p+v) = f p + tilt f v p + sq f v := by
  unfold tilt
  rw [symmetric]
  unfold polar
  ring

theorem tilt_line (h : Quadratic f) (p v : X) (t : F) :
    f (p+t • v) = f p + t * tilt f v p + t^2 * sq f v := by
  have tr : ∀ t : F, t = 0 ∨ t = 1 ∨ t = -1 := by decide
  rcases tr t with rfl|rfl|rfl
  · simp
  · simpa using tilt_add (f := f) p v
  have e := line_sum h p v
  rw [tilt_add (f := f) p v] at e
  rw [neg_smul,one_smul,← sub_eq_add_neg]
  unfold sq at e ⊢
  linear_combination e + triple (polar f v v) - triple (f p)

theorem tilt_shift (h : Quadratic f) (p v w : X) (t : F) :
    tilt f v (p+t • w) = tilt f v p + t * polar f v w := by
  rw [tilt_move h,trit_scale (h v),smul_eq_mul]

omit [Module F X] in
theorem sq_add (h : Quadratic f) (v w : X) :
    sq f (v+w) = sq f v + sq f w + polar f v w := by
  unfold sq
  rw [h.left,h,h,symmetric w v]
  linear_combination - triple (polar f v w)

theorem sq_smul (h : Quadratic f) (v : X) (t : F) :
    sq f (t • v) = t^2 * sq f v := by
  unfold sq
  rw [trit_scale (h (t • v)),symmetric,trit_scale (h v),smul_eq_mul,smul_eq_mul]
  ring

omit [Module F X] in
theorem sq_zero (f : X → F) : sq f 0 = 0 := by simp [sq,polar]

end Lines

end Palette
end Mettapedia.Combinatorics.WitnessRigidity
