import Mettapedia.Combinatorics.WitnessRigidity.TernaryLift

/-!
# Four lifted letters and a forbidden input

The two differences p and t both project to the same forbidden letter.
Their negative sum projects there too. Its value has an exact expression
using two vertical vectors. Differences interact especially simply
with another site carrying a fixed correction.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Lift

variable {X Y : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  {q : X → Y}

theorem triple (x : X) : x+x+x = 0 := by
  have t : (1+1+1:F) = 0 := by decide
  simpa [add_smul] using congrArg (fun c : F => c • x) t

theorem twice (x : X) : x+x = -x := eq_neg_of_add_eq_zero_left (triple x)

def Quadratic.lin (h : Quadratic q) (u : X) : X →ₗ[F] Y where
  toFun := polar q u
  map_add' := h u
  map_smul' := trit_scale (h u)

@[simp] theorem Quadratic.lin_apply (h : Quadratic q) (u v : X) :
    h.lin u v = polar q u v := rfl

theorem Quadratic.sub (h : Quadratic q) (u v w : X) :
    polar q u (v-w) = polar q u v - polar q u w := map_sub (h.lin u) ..

theorem Quadratic.neg (h : Quadratic q) (u v : X) :
    polar q u (-v) = -polar q u v := map_neg (h.lin u) _

omit [Module F X] [Module F Y] in
theorem sum_value (z : q 0 = 0) (u v : X) :
    q (u+v) = q u + q v + polar q u v := by
  unfold polar
  rw [z]
  abel

theorem Quadratic.neg_value (h : Quadratic q) (z : q 0 = 0) (u : X) :
    q (-u) = -q u + polar q u u := by
  have e := sum_value z u (-u)
  rw [add_neg_cancel,z,h.neg] at e
  exact eq_neg_add_iff_add_eq.mpr (by rw [← sub_eq_zero,sub_eq_add_neg,← e])

theorem Quadratic.negative_sum (h : Quadratic q) (z : q 0 = 0) (p t : X) :
    q (-(p+t)) = -(q p + q t) + polar q (p-t) (p-t) := by
  rw [h.neg_value z,sum_value z,h.left,h,h,h.sub,
    symmetric (p-t) p,symmetric (p-t) t,h.sub,h.sub,symmetric t p]
  calc
    _ = -(q p + q t) + polar q p p + polar q t t + polar q p t := by abel
    _ = -(q p + q t) + polar q p p + polar q t t - (polar q p t + polar q p t) := by
      rw [twice,sub_neg_eq_add]
    _ = _ := by abel

structure Four (X : Type*) where
  a : X
  b : X
  c : X
  d : X

namespace Four

variable (f : Four X)

def mem (x : X) := x = f.a ∨ x = f.b ∨ x = f.c ∨ x = f.d

def p := f.c - f.a
def t := f.d - f.b
def s := -(f.a + f.b)
def r := f.p - f.t
def v := -(f.p + f.t)
def w := f.b - f.a + f.r

omit [Module F X] [Module F Y] in
theorem diff_value (z : q 0 = 0) (a b : X) (ha : q a = 0) (hb : q b = 0) :
    -q (b-a) = polar q (b-a) a := by
  have e := sum_value z (b-a) a
  rw [sub_add_cancel,hb,ha,add_zero] at e
  exact (eq_neg_of_add_eq_zero_right e.symm).symm

theorem value (h : Quadratic q) (z : q 0 = 0) (ok : ∀ u, f.mem u → q u = 0) :
    q f.v = -polar q f.v f.s + polar q f.r f.w := by
  have a : -q f.p = polar q f.p f.a :=
    diff_value z _ _ (ok f.a (.inl rfl)) (ok f.c (.inr (.inr (.inl rfl))))
  have b : -q f.t = polar q f.t f.b :=
    diff_value z _ _ (ok f.b (.inr (.inl rfl))) (ok f.d (.inr (.inr (.inr rfl))))
  have e : f.p = f.v - f.r := by
    unfold r v
    calc
      _ = -(f.p+f.p) := by rw [twice,neg_neg]
      _ = _ := by abel
  have d : f.t = f.p - f.r := by unfold r; abel
  have se : f.s - f.b = f.b - f.a := by
    unfold s
    calc
      _ = -(f.b+f.b) - f.a := by abel
      _ = _ := by rw [twice,neg_neg]
  have u : polar q f.t f.b = polar q f.p f.b - polar q f.r f.b := by
    conv_lhs => rw [d]
    rw [symmetric,h.sub,symmetric f.b f.p,symmetric f.b f.r]
  have j : polar q f.p f.a + polar q f.p f.b =
      -polar q f.v f.s + polar q f.r f.s := by
    rw [← h,show f.a+f.b = -f.s by simp [s],h.neg]
    conv_lhs => rw [e]
    rw [symmetric (f.v-f.r),h.sub,symmetric f.s f.v,symmetric f.s f.r]
    abel
  rw [show q f.v = -(q f.p + q f.t) + polar q f.r f.r from h.negative_sum z f.p f.t,neg_add,a,b,u,w,← se,h,h.sub]
  rw [← add_sub_assoc,j]
  abel

theorem differences (h : Quadratic q) (u : X)
    (same : ∀ x, f.mem x → polar q u x = polar q u f.a) :
    polar q u f.v = 0 ∧ polar q u f.r = 0 ∧ polar q u f.w = 0 ∧
      polar q u f.s = polar q u f.a := by
  have b := same f.b (.inr (.inl rfl))
  have c := same f.c (.inr (.inr (.inl rfl)))
  have d := same f.d (.inr (.inr (.inr rfl)))
  simp [s,w,r,v,p,t,h.neg,h.sub,h u,b,c,d,twice]

end Four
end Mettapedia.Combinatorics.WitnessRigidity.Lift
