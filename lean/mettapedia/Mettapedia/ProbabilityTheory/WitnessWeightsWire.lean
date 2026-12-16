import Mettapedia.ProbabilityTheory.WitnessWeightsBounds
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# Colour-dependent distortion in a four-child wire

The recursion and the proposed sharp colour-sensitive inequality come from
OpenGoat P vs NP tasks 5d8c4a785ef9 and df6dde0d9286 (TheLarkInn, f09b14540096).
We prove the inequality by simultaneously controlling the sum of two coordinates,
the cost of losing a colour and the cost of retaining only one.
-/
namespace Mettapedia.ProbabilityTheory.WitnessWeights.WireProfiles
abbrev C := Fin 3
abbrev V := C → ℚ
abbrev Triple (i j k : C) := i ≠ j ∧ i ≠ k ∧ j ≠ k
variable {i j k : C} {a b c d e f U V' A B : ℚ}

private theorem pairs (i j : C) (h : i ≠ j) : ∃ k, Triple i j k := by
  revert i j
  decide

private theorem Triple.swap (t : Triple i j k) : Triple i k j := ⟨t.2.1,t.1,t.2.2.symm⟩
private theorem Triple.rot (t : Triple i j k) : Triple j k i := ⟨t.2.2,t.1.symm,t.2.1.symm⟩

def Q (x y : V) : V := fun i =>
  (x (i+1)*y (i+2) + x (i+2)*y (i+1))/2

theorem cross (x y : V) (t : Triple i j k) :
    Q x y i = (x j*y k + x k*y j)/2 := by
  have H : ∀ i j k, Triple i j k →
      (j = i+1 ∧ k = i+2) ∨ (k = i+1 ∧ j = i+2) := by decide
  rcases H i j k t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [Q,add_comm]

/-- U is two to the total pin count. A i uses only the pins of colour i. -/
structure Bound (U : ℚ) (A x : V) : Prop where
  cost : 1 ≤ U
  low : ∀ i, 1 ≤ A i
  high : ∀ i, A i ≤ U
  nn : ∀ i, 0 ≤ x i
  cheap : U = 1 ∧ x = 1 ∨ 2 ≤ U
  ratio : ∀ i j, 0 < x j → 2*x i ≤ (U + A i)*x j
  total : ∀ i j k, Triple i j k → 0 < x i → x j + x k ≤ (U+1)*x i
  missing : ∀ i j k, Triple i j k → x i = 0 → 0 < x k →
    2*x j ≤ U*x k ∧ (A i < 2 → 4*x j ≤ U*x k)
  single : ∀ i j k, Triple i j k → 0 < x i → x j = 0 → x k = 0 →
    2 ≤ A i ∨ 4 ≤ U

variable {X Y x y : V}

theorem Bound.coarse (h : Bound U X x) (i j : C) (hj : 0 < x j) :
    x i ≤ U*x j := by
  linarith [h.ratio i j hj, mul_le_mul_of_nonneg_right (h.high i) hj.le]

private theorem Bound.expensive (h : Bound U X x) (hi : x i = 0) : 2 ≤ U := by
  rcases h.cheap with ⟨_,rfl⟩|h
  · simp at hi
  · exact h

private theorem two_terms (ha : 0 ≤ a) (hf : 0 ≤ f)
    (u : 1 ≤ U) (hb : b ≤ U*a) (hs : b+c ≤ (U+1)*a)
    (he : e ≤ V'*d) (ht : e+f ≤ (V'+1)*d) (hef : f ≤ e) :
    b*e + c*f ≤ (U*V'+1)*(a*d) := by
  have h : b*e+c*f ≤ a*((U-1)*e+(e+f)) := by
    linarith [mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hef),
      mul_le_mul_of_nonneg_right hs hf]
  have l := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr u)
  linarith [mul_le_mul_of_nonneg_left (add_le_add l ht) ha]

private theorem combine (h : Bound U X x) (g : Bound V' Y y) :
    Bound (U*V') (X*Y) (x*y) := by
  have hu := h.cost
  have hv := g.cost
  have hu' : 0 < U := by linarith
  have hv' : 0 < V' := by linarith
  have nX (i) : 0 ≤ X i := by linarith [h.low i]
  have nY (i) : 0 ≤ Y i := by linarith [g.low i]
  have pos (i) (hi : 0 < (x*y) i) : 0 < x i ∧ 0 < y i := by
    rw [Pi.mul_apply] at hi
    exact ⟨pos_of_mul_pos_left hi (g.nn i),pos_of_mul_pos_right hi (h.nn i)⟩
  have lX (i) : X i ≤ (X*Y) i := le_mul_of_one_le_right (nX i) (g.low i)
  have lY (i) : Y i ≤ (X*Y) i := le_mul_of_one_le_left (nY i) (h.low i)
  refine ⟨one_le_mul_of_one_le_of_one_le hu hv, fun i => (h.low i).trans (lX i),
    fun i => mul_le_mul (h.high i) (g.high i) (nY i) hu'.le,
    fun i => mul_nonneg (h.nn i) (g.nn i), ?_,?_,?_,?_,?_⟩
  · rcases h.cheap with ⟨rfl,rfl⟩|hx <;> rcases g.cheap with ⟨rfl,rfl⟩|hy
    · simp
    · right; simpa
    · right; simpa
    · exact .inr (hx.trans (le_mul_of_one_le_right hu'.le hv))
  · intro i j hj
    obtain ⟨p,q⟩ := pos j hj
    have r := mul_le_mul (h.ratio i j p) (g.ratio i j q)
      (by have := g.nn i; positivity) (mul_nonneg (add_nonneg hu'.le (nX i)) p.le)
    have l := mul_nonneg (sub_nonneg.mpr (h.high i)) (sub_nonneg.mpr (g.high i))
    simp only [Pi.mul_apply]
    linarith [mul_nonneg l (mul_pos p q).le]
  · intro i j k t hi
    obtain ⟨p,q⟩ := pos i hi
    simp only [Pi.mul_apply]
    rcases le_total (y k) (y j) with l|l
    · exact two_terms p.le (g.nn k) hu (h.coarse j i p) (h.total i j k t p)
        (g.coarse j i q) (g.total i j k t q) l
    · rw [add_comm]
      exact two_terms p.le (g.nn j) hu (h.coarse k i p) (h.total i k j t.swap p)
        (g.coarse k i q) (g.total i k j t.swap q) l
  · intro i j k t hi hk
    obtain ⟨p,q⟩ := pos k hk
    simp only [Pi.mul_apply] at hi ⊢
    rcases mul_eq_zero.mp hi with r|r
    · have w (m : ℚ) (l : m*x j ≤ U*x k) : m*(x j*y j) ≤ U*V'*(x k*y k) := by
        linarith [mul_le_mul l (g.coarse j k q) (g.nn j) (mul_pos hu' p).le]
      have z := h.missing i j k t r p
      exact ⟨w _ z.1,fun e => w _ (z.2 (lt_of_le_of_lt (lX i) e))⟩
    · have w (m : ℚ) (l : m*y j ≤ V'*y k) : m*(x j*y j) ≤ U*V'*(x k*y k) := by
        linarith [mul_le_mul l (h.coarse j k p) (h.nn j) (mul_pos hv' q).le]
      have z := g.missing i j k t r q
      exact ⟨w _ z.1,fun e => w _ (z.2 (lt_of_le_of_lt (lY i) e))⟩
  · intro i j k t hi hj hk
    rcases h.cheap with ⟨rfl,rfl⟩|hx
    · simp only [one_mul] at hi hj hk ⊢
      exact (g.single i j k t hi hj hk).imp_left fun l => l.trans (lY i)
    rcases g.cheap with ⟨rfl,rfl⟩|hy
    · simp only [mul_one] at hi hj hk ⊢
      exact (h.single i j k t hi hj hk).imp_left fun l => l.trans (lX i)
    · right; nlinarith

theorem Q_comm (x y : V) : Q x y = Q y x := by
  funext i
  simp [Q, mul_comm, add_comm]

private theorem uniform (h : Bound U X x) (t : Triple i j k) (p : 0 < Q x 1 j) :
    2 * Q x 1 i ≤ (U + X i) * Q x 1 j := by
  rw [cross x 1 t.rot] at p
  rw [cross x 1 t,cross x 1 t.rot]
  simp only [Pi.one_apply,mul_one] at p ⊢
  have u := h.cost
  have l := h.low i
  obtain za|pa := (h.nn i).eq_or_lt
  · have pc : 0 < x k := by linarith
    have m := h.missing i j k t za.symm pc
    by_cases hz : x j = 0
    · nlinarith
    by_cases hi : X i < 2
    · have h' := (h.missing i k j t.swap za.symm (lt_of_le_of_ne (h.nn j) (Ne.symm hz))).2 hi
      have m' := m.2 hi
      have u4 : 4 ≤ U := by nlinarith [h.nn j]
      nlinarith
    · nlinarith [m.1]
  obtain zc|pc := (h.nn k).eq_or_lt
  · nlinarith [(h.missing k j i t.swap.rot zc.symm pa).1]
  rcases le_total (x i) (x k) with e|e
  · nlinarith [h.total i j k t pa]
  · nlinarith [h.coarse j k pc]

private theorem lost (h : Bound U X x) (g : Bound V' Y y) (t : Triple i j k)
    (z : x i = 0) (p : 0 < Q x y j) :
    2 * Q x y i ≤ (U*V' + X i*Y i) * Q x y j := by
  rw [cross x y t.rot,z,zero_mul,add_zero] at p
  rw [cross x y t,cross x y t.rot,z,zero_mul,add_zero]
  have pc := pos_of_mul_pos_left (show 0 < x k * y i by linarith) (g.nn i)
  have pd := pos_of_mul_pos_right (show 0 < x k * y i by linarith) (h.nn k)
  have u := h.expensive z
  have hy := g.low i
  have hx := h.low i
  have ht := g.total i j k t pd
  have m := h.missing i j k t z pc
  have w := g.coarse k i pd
  have lo : 1 ≤ X i * Y i := one_le_mul_of_one_le_of_one_le hx hy
  by_cases hb : x j = 0
  · have w' := g.coarse j i pd
    have uw := mul_le_mul w' u (by norm_num) (le_trans (g.nn j) w')
    linarith [mul_le_mul_of_nonneg_right uw pc.le,
      mul_nonneg (show 0 ≤ X i * Y i by linarith) (mul_pos pc pd).le,congrArg (· * y k) hb]
  have aux (r : ℚ) (hr : 2 ≤ r) (br : 2*x j ≤ r*x k) :
      2 * (x j*y k + x k*y j) ≤ (r*V' + 2)*(x k*y i) := by
    have le : r*y k + 2*y j ≤ (r*V'+2)*y i := by
      linarith [mul_le_mul_of_nonneg_left w (sub_nonneg.mpr hr)]
    linarith [mul_le_mul_of_nonneg_left le pc.le, mul_le_mul_of_nonneg_right br (g.nn k)]
  by_cases hi : X i < 2
  · have pb := lt_of_le_of_ne (h.nn j) (Ne.symm hb)
    have m' := (h.missing i k j t.swap z pb).2 hi
    have n := m.2 hi
    have u4 : 4 ≤ U := by nlinarith [h.nn j]
    have ge : U/2*V'+2 ≤ U*V'+X i*Y i := by nlinarith [g.cost]
    linarith [aux (U/2) (by linarith) (by linarith),
      mul_le_mul_of_nonneg_right ge (mul_pos pc pd).le]
  · have ge : 2 ≤ X i*Y i := by nlinarith
    linarith [aux U u m.1, mul_le_mul_of_nonneg_right ge (mul_pos pc pd).le]

private theorem qratio (h : Bound U X x) (g : Bound V' Y y) (t : Triple i j k)
    (p : 0 < Q x y j) : 2 * Q x y i ≤ (U*V' + X i*Y i) * Q x y j := by
  have l := h.low i
  have r := g.low i
  rcases g.cheap with ⟨rfl,rfl⟩|v
  · have z := g.high i
    rw [mul_one,show Y i = 1 by linarith,mul_one]
    exact uniform h t p
  rcases h.cheap with ⟨rfl,rfl⟩|u
  · have z := h.high i
    rw [one_mul,show X i = 1 by linarith,one_mul,Q_comm]
    exact uniform g t (Q_comm _ _ ▸ p)
  rcases (h.nn i).eq_or_lt with z|a
  · exact lost h g t z.symm p
  rcases (g.nn i).eq_or_lt with z|d
  · rw [mul_comm U,mul_comm (X i),Q_comm]
    exact lost g h t z.symm (Q_comm _ _ ▸ p)
  have hu : 2*U ≤ U*V'+X i*Y i := by nlinarith
  have hv : 2*V' ≤ U*V'+X i*Y i := by nlinarith
  rw [cross x y t,cross x y t.rot]
  linarith [mul_le_mul_of_nonneg_right (h.coarse j i a) (g.nn k),
    mul_le_mul_of_nonneg_right (g.coarse j i d) (h.nn k),
    mul_le_mul_of_nonneg_right hu (mul_nonneg a.le (g.nn k)),
    mul_le_mul_of_nonneg_right hv (mul_nonneg d.le (h.nn k))]

private theorem qOneTerm (h : Bound U X x) (g : Bound V' Y y) (t : Triple i j k)
    (pc : 0 < x k) (pe : 0 < y j) (z : x j = 0) :
    Q x y j + Q x y k ≤ (U*V'+1)*Q x y i := by
  have u := h.expensive z
  have v := g.cost
  have h1 := (h.missing j i k t.rot.swap z pc).1
  have g1 := g.coarse i j pe
  have g2 := g.coarse k j pe
  have l : U*(1+V')+2*V' ≤ 2*(U*V'+1) := by nlinarith
  rw [cross x y t.rot,cross x y t.rot.rot,cross x y t,z]
  simp only [zero_mul,zero_add,add_zero]
  have z1 := mul_le_mul h1 (add_le_add (le_refl (y j)) g2) (add_nonneg pe.le (g.nn k))
    (mul_nonneg (by linarith) pc.le)
  linarith [mul_le_mul_of_nonneg_right l (mul_pos pc pe).le,
    mul_le_mul_of_nonneg_left g1 pc.le]

private theorem qBoth (h : Bound U X x) (g : Bound V' Y y) (t : Triple i j k)
    (pc : 0 < x k) (pe : 0 < y j) :
    Q x y j + Q x y k ≤ (U*V'+1)*Q x y i := by
  rcases (h.nn j).eq_or_lt with z|pb
  · exact qOneTerm h g t pc pe z.symm
  rcases (g.nn k).eq_or_lt with z|pf
  · rw [add_comm, mul_comm U, Q_comm]
    exact qOneTerm g h t.swap pe pc z.symm
  have aux (r s : C) (pr : 0 < x r) (ps : 0 < y s) :
      x i*y s + x r*y i ≤ (U*V'+1)*(x r*y s) := by
    have l : U + V' ≤ U*V'+1 := by nlinarith [h.cost,g.cost]
    linarith [mul_le_mul_of_nonneg_right l (mul_pos pr ps).le,
      mul_le_mul_of_nonneg_right (h.coarse i r pr) ps.le,
      mul_le_mul_of_nonneg_left (g.coarse i s ps) pr.le]
  rw [cross x y t.rot,cross x y t.rot.rot,cross x y t]
  linarith [aux j k pb pf,aux k j pc pe]

private theorem qtotal (h : Bound U X x) (g : Bound V' Y y) (t : Triple i j k)
    (p : 0 < Q x y i) : Q x y j + Q x y k ≤ (U*V'+1)*Q x y i := by
  rw [cross x y t] at p
  by_cases b : 0 < x k * y j
  · exact qBoth h g t (pos_of_mul_pos_left b (g.nn j)) (pos_of_mul_pos_right b (h.nn k))
  · have c : 0 < x j * y k := by linarith
    rw [add_comm]
    exact qBoth h g t.swap (pos_of_mul_pos_left c (g.nn k)) (pos_of_mul_pos_right c (h.nn j))

private theorem qSingle (h : Bound U X x) (g : Bound V' Y y) (t : Triple i j k)
    (b : x j = 0) (c : x k = 0) (p : 0 < Q x y k) :
    2 * Q x y j ≤ U*V'*Q x y k ∧ (X i*Y i < 2 → 4 * Q x y j ≤ U*V'*Q x y k) := by
  rw [cross x y t.rot.rot,b,zero_mul,add_zero] at p
  rw [cross x y t.rot,cross x y t.rot.rot,b,c,zero_mul,add_zero,zero_add]
  have w : 0 < x i * y j := by linarith
  have a := pos_of_mul_pos_left w (g.nn j)
  have e := pos_of_mul_pos_right w (h.nn i)
  have l (m : ℚ) (hm : m ≤ U) : m*(x i*y k/2) ≤ U*V'*(x i*y j/2) := by
    have w' := mul_le_mul hm (g.coarse k j e) (g.nn k) (by linarith [h.cost])
    linarith [mul_le_mul_of_nonneg_left w' a.le]
  refine ⟨l _ (h.expensive b),fun hi => l _ ?_⟩
  exact (h.single i j k t a b c).resolve_left (by nlinarith [g.low i])

private theorem qmissing (h : Bound U X x) (g : Bound V' Y y) (t : Triple i j k)
    (z : Q x y i = 0) (p : 0 < Q x y k) :
    2 * Q x y j ≤ U*V'*Q x y k ∧ (X i*Y i < 2 → 4 * Q x y j ≤ U*V'*Q x y k) := by
  rw [cross x y t] at z
  have u := mul_nonneg (h.nn j) (g.nn k)
  have v := mul_nonneg (h.nn k) (g.nn j)
  have m : x j*y k = 0 := by linarith
  have n : x k*y j = 0 := by linarith
  rcases mul_eq_zero.mp m with b|f <;> rcases mul_eq_zero.mp n with c|e
  · exact qSingle h g t b c p
  · rw [cross x y t.rot.rot] at p
    simp [b,e] at p
  · have l := mul_pos (mul_pos (show 0 < U by linarith [h.cost])
      (show 0 < V' by linarith [g.cost])) p
    rw [cross x y t.rot]
    simp [c,f,l.le]
  · rw [Q_comm,mul_comm U,mul_comm (X i)]
    exact qSingle g h t e f (Q_comm _ _ ▸ p)

private theorem average (h : Bound U X x) (g : Bound V' Y y) :
    Bound (U*V') (X*Y) (Q x y) := by
  have hg := combine h g
  have n (i) : 0 ≤ Q x y i := by
    unfold Q
    exact div_nonneg (add_nonneg (mul_nonneg (h.nn _) (g.nn _))
      (mul_nonneg (h.nn _) (g.nn _))) (by norm_num)
  refine ⟨hg.cost,hg.low,hg.high,n,?_,?_,fun _ _ _ => qtotal h g,
    fun _ _ _ => qmissing h g,?_⟩
  · rcases h.cheap with ⟨rfl,rfl⟩|u
    · rcases g.cheap with ⟨rfl,rfl⟩|v
      · left
        refine ⟨by norm_num,?_⟩
        funext i
        norm_num [Q]
      · right; simpa
    · exact .inr (u.trans (le_mul_of_one_le_right (by linarith) g.cost))
  · intro i j p
    by_cases he : i = j
    · subst j
      nlinarith [hg.low i,hg.cost]
    obtain ⟨k,t⟩ := pairs i j he
    exact qratio h g t p
  · intro i j k t p b c
    right
    rw [cross x y t] at p
    rw [cross x y t.rot] at b
    rw [cross x y t.rot.rot] at c
    rcases h.cheap with ⟨_,rfl⟩|u
    · simp only [Pi.one_apply,one_mul] at p b c
      linarith [g.nn i]
    rcases g.cheap with ⟨_,rfl⟩|v
    · simp only [Pi.one_apply,mul_one] at p b c
      linarith [h.nn i]
    nlinarith

abbrev Pins := C → ℕ
def size (p : Pins) := p 0 + p 1 + p 2
def Local (p : Pins) (x : V) := Bound (2 ^ size p) (fun i => 2 ^ p i) x

private theorem local_zero : Local 0 1 := by
  unfold Local size
  constructor <;> decide +kernel

private theorem local_pin (i : C) : Local (Pi.single i 1) (Pi.single i 1) := by
  unfold Local size
  constructor <;> revert i <;> decide +kernel

private theorem local_add {p q : Pins} (f : V → V → V)
    (pres : ∀ {U V' X Y x y}, Bound U X x → Bound V' Y y → Bound (U*V') (X*Y) (f x y))
    (h : Local p x) (g : Local q y) : Local (p+q) (f x y) := by
  have hs : size (p+q) = size p + size q := by simp [size]; omega
  unfold Local
  rw [hs,pow_add]
  simpa only [Pi.add_apply, pow_add, Pi.mul_def] using pres h g

inductive Wire : Pins → V → Prop
  | free : Wire 0 1
  | pin (i : C) : Wire (Pi.single i 1) (Pi.single i 1)
  | node {a b c d l r u v} : Wire a l → Wire b r → Wire c u → Wire d v →
      Wire (a+b+c+d) (l*r*Q u v)

theorem Wire.bound {p : Pins} (h : Wire p x) : Local p x := by
  induction h with
  | free => exact local_zero
  | pin i => exact local_pin i
  | node _ _ _ _ hl hr hu hv =>
    rw [add_assoc]
    exact local_add (· * ·) combine (local_add (· * ·) combine hl hr)
      (local_add Q average hu hv)

theorem Wire.ratio {p : Pins} (h : Wire p x) (i j : C) (hj : x j ≠ 0) :
    2*x i ≤ (2 ^ size p + 2 ^ p i)*x j :=
  Bound.ratio h.bound i j (lt_of_le_of_ne (Bound.nn h.bound j) hj.symm)

def balanced (r : ℕ) : Pins := fun _ => r
def factor (r : ℕ) : ℚ := (2^(3*r) + 2^r)/2

theorem balanced_upper {r : ℕ} (h : Wire (balanced r) x) (i j : C) (hj : x j ≠ 0) :
    x i ≤ factor r * x j := by
  have l := h.ratio i j hj
  rw [show size (balanced r) = 3*r by unfold size balanced; omega] at l
  unfold factor
  unfold balanced at l
  linarith

theorem Wire.series {p q : Pins} (h : Wire p x) (g : Wire q y) : Wire (p+q) (x*y) := by
  have e : Q 1 1 = 1 := by funext i; norm_num [Q]
  simpa [e] using node h g free free

theorem Wire.mix {p q : Pins} (h : Wire p x) (g : Wire q y) : Wire (p+q) (Q x y) := by
  simpa using node free free h g

def T (x : V) := Q x 1

theorem Wire.step {p : Pins} (h : Wire p x) : Wire p (T x) := by
  simpa [T] using h.mix free

def boost (i : C) (n : ℕ) : V := T (T (Pi.single i 1)) ^ n

theorem boost_wire (i : C) (n : ℕ) : Wire (Pi.single i n) (boost i n) := by
  induction n with
  | zero => simpa [boost] using Wire.free
  | succ n ih =>
    have e : (Pi.single i (n+1) : Pins) = Pi.single i n + Pi.single i 1 := by
      funext j
      by_cases hj : j = i <;> simp [hj]
    rw [boost,pow_succ,e]
    exact ih.series (Wire.pin i).step.step

def attaining (a b c : ℕ) : V :=
  boost 0 a * Q (T (Pi.single 0 1) * boost 1 b) (boost 2 c)

theorem attaining_wire (a b c : ℕ) :
    Wire ![a+1,b,c] (attaining a b c) := by
  have hp : (Pi.single 0 a : Pins) + (Pi.single 0 1 + Pi.single 1 b + Pi.single 2 c)
      = ![a+1,b,c] := by
    funext i
    fin_cases i <;> simp
  rw [← hp]
  exact (boost_wire 0 a).series (((Wire.pin 0).step.series (boost_wire 1 b)).mix (boost_wire 2 c))

private theorem boost_eval (i j : C) (n : ℕ) :
    boost i n j = (1/4 : ℚ)^n * (if j = i then 2^n else 1) := by
  have e : T (T (Pi.single i 1)) j = (1/4 : ℚ) * (if j = i then 2 else 1) := by
    revert i j
    decide +kernel
  rw [boost, Pi.pow_apply, e, mul_pow]
  split <;> simp

theorem attaining_pos (a b c : ℕ) (i : C) : 0 < attaining a b c i := by
  fin_cases i <;> simp (config := {decide := true}) [attaining, Q,T,boost_eval]
  positivity

theorem attaining_ratio (a b c : ℕ) :
    attaining a b c 0 = 2^a * (2^(b+c)+1) * attaining a b c 1 := by
  simp (config := {decide := true}) [attaining, Q,T,boost_eval,pow_add]
  ring

theorem balanced_sharp (r : ℕ) :
    ∃ x, Wire (balanced (r+1)) x ∧ (∀ i, 0 < x i) ∧ x 0 = factor (r+1) * x 1 := by
  have hp : balanced (r+1) = ![r+1,r+1,r+1] := by funext i; fin_cases i <;> rfl
  refine ⟨attaining r (r+1) (r+1),hp.symm ▸ attaining_wire r (r+1) (r+1),attaining_pos _ _ _,?_⟩
  rw [attaining_ratio,factor,show 3*(r+1) = r+1+(r+1+(r+1)) by omega]
  simp only [pow_add]
  ring

/-- The extra factor of two on proper supports is independent of the colour counts. -/
theorem Wire.support_ratio {p : Pins} (w : Wire p x) (i j : C) (hj : x j ≠ 0) :
    (if ∃ a, x a = 0 then (2 : ℚ) else 1) * x i ≤ 2 ^ size p * x j := by
  have h : Bound (2 ^ size p) (fun i => 2 ^ p i) x := w.bound
  have pj : 0 < x j := lt_of_le_of_ne (h.nn j) hj.symm
  split
  next hz =>
    obtain ⟨k,hk⟩ := hz
    by_cases ki : k = i
    · subst k
      rw [hk,mul_zero]
      exact mul_nonneg (by positivity) pj.le
    by_cases ij : i = j
    · subst i; exact mul_le_mul_of_nonneg_right (h.expensive hk) pj.le
    exact (h.missing k i j ⟨ki,fun e => hj (e ▸ hk),ij⟩ hk pj).1
  next => rw [one_mul]; exact h.coarse i j pj

theorem support_sharp (n : ℕ) (i : C) :
    (∃ x, Wire (Pi.single i n) x ∧ (∀ j, 0 < x j) ∧ ∀ j, j ≠ i → x i = 2^n * x j) ∧
    (∃ x, Wire (Pi.single i n + Pi.single (i+1) 1) x ∧ x (i+1) = 0 ∧
      0 < x (i+2) ∧ x i = 2^n*x (i+2)) := by
  have pos (j) : 0 < boost i n j := by rw [boost_eval]; split <;> positivity
  have eq (j) (hj : j ≠ i) : boost i n i = 2^n*boost i n j := by
    simp [boost_eval,hj,mul_comm]
  refine ⟨⟨_,boost_wire i n,pos,eq⟩,
    ⟨_,(boost_wire i n).series (Wire.pin (i+1)).step,?_⟩⟩
  have h : T (Pi.single (i+1) 1) (i+1) = 0 ∧ T (Pi.single (i+1) 1) i = 1/2 ∧
      T (Pi.single (i+1) 1) (i+2) = 1/2 ∧ i+2 ≠ i := by clear pos eq; revert i; decide +kernel
  simp only [Pi.mul_apply,h.1,h.2.1,h.2.2.1,mul_zero,eq _ h.2.2.2]
  exact ⟨trivial,mul_pos (pos _) (by norm_num),mul_assoc ..⟩

/-- Apply the exact colour bound to the probability of an event on surviving colours.
u and v carry the original masses inside and outside the event. -/
theorem balanced_distortion {r : ℕ} (h : Wire (balanced r) x) (u v : V)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (he : ∀ i, x i = 0 → u i = 0 ∧ v i = 0)
    (ht : 0 < (∑ i, u i) + ∑ i, v i)
    (ht' : 0 < (∑ i, u i * x i) + ∑ i, v i * x i) :
    let p := (∑ i, u i) / ((∑ i, u i) + ∑ i, v i)
    let p' := (∑ i, u i * x i) / ((∑ i, u i * x i) + ∑ i, v i * x i)
    lower (factor r) p ≤ p' ∧ p' ≤ upper (factor r) p := by
  have hr : 1 ≤ factor r := by
    unfold factor
    linarith [one_le_pow₀ (show (1 : ℚ) ≤ 2 by norm_num) (n := 3*r),
      one_le_pow₀ (show (1 : ℚ) ≤ 2 by norm_num) (n := r)]
  exact reweight_bounds u v x _ hu hv ht ht' hr fun i j hi hj =>
    ⟨balanced_upper h i j (fun e => hj (he j e).2),balanced_upper h j i (fun e => hi (he i e).1)⟩

end Mettapedia.ProbabilityTheory.WitnessWeights.WireProfiles
