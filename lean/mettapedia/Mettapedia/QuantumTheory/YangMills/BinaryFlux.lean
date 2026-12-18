import Mettapedia.QuantumTheory.YangMills.TwistPlanes

/-!
# Binary plaquette weights and the Walsh transform

Binary curvatures can be any additive image. Pairing two copies
compares twists and couplings in a single inequality. The transform
uses unnormalized sums, also for the convolution of two sectors.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.BinaryFlux

open TwistPlanes (Bit bit_cases sign sign_add)

abbrev Bits (ι : Type*) := ι → Bit

variable {ι : Type*} [Fintype ι]

theorem twice (x : Bit) : x+x = 0 := by
  rcases bit_cases x with rfl|rfl <;> decide

omit [Fintype ι] in
theorem dup (x : Bits ι) : x+x=0 := funext (fun i => twice (x i))

def inner (a b : Bits ι) : Bit := ∑ i, a i*b i

theorem inner_comm (a b : Bits ι) : inner a b = inner b a := by
  simp [inner,mul_comm]

theorem inner_add (a b c : Bits ι) : inner a (b+c) = inner a b + inner a c := by
  simp [inner,mul_add,sum_add_distrib]

def chi (a x : Bits ι) := sign (inner a x)

theorem chi_comm (a x : Bits ι) : chi a x = chi x a := by
  rw [chi,inner_comm,chi]

theorem chi_add (a x y : Bits ι) : chi a (x+y) = chi a x * chi a y := by
  rw [chi,inner_add,sign_add,chi,chi]

@[simp] theorem chi_zero (a : Bits ι) : chi a 0 = 1 := by simp [chi,inner,sign]

@[simp] theorem zero_chi (a : Bits ι) : chi 0 a = 1 := by rw [chi_comm,chi_zero]

@[simp] theorem chi_abs (a x : Bits ι) : |chi a x| = 1 := by
  simp [chi,sign,apply_ite abs]

theorem vanish [DecidableEq ι] (a : Bits ι) (ha : a ≠ 0) : ∑ x, chi a x = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  have he : a i = 1 := (bit_cases _).resolve_left hi
  let v : Bits ι := Pi.single i 1
  have hv : chi a v = -1 := by
    have hu : inner a v = 1 := by
      unfold inner
      rw [sum_eq_single i]
      · simp [v,he]
      · intro j _ hj
        simp [v,hj]
      · simp
    simp [chi,hu,sign]
  have hs : ∑ x, chi a (v+x) = ∑ x, chi a x :=
    Equiv.sum_comp (Equiv.addLeft v) (chi a)
  simp only [chi_add,hv,neg_one_mul,sum_neg_distrib] at hs
  linarith

def hat [DecidableEq ι] (F : Bits ι → ℝ) (a : Bits ι) := ∑ x, chi a x * F x

def conv [DecidableEq ι] (F G : Bits ι → ℝ) (z : Bits ι) := ∑ x, F x * G (x+z)

theorem hat_conv [DecidableEq ι] (F G : Bits ι → ℝ) (a : Bits ι) :
    hat (conv F G) a = hat F a * hat G a := by
  rw [mul_comm (hat F a)]
  simp only [hat,conv,mul_sum]
  rw [sum_comm]
  simp only [sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp (Equiv.addLeft x) (fun z => chi a z * (F x * G (x+z)))]
  simp only [Equiv.coe_addLeft,chi_add,← add_assoc,dup,zero_add]
  apply sum_congr rfl
  intros
  ring

theorem invert [DecidableEq ι] (F : Bits ι → ℝ) (z : Bits ι) :
    hat (hat F) z = (Fintype.card (Bits ι) : ℝ) * F z := by
  simp only [hat,mul_sum]
  rw [sum_comm,sum_eq_single z]
  · simp only [chi_comm z,← mul_assoc,← chi_add,dup,chi_zero,one_mul,sum_const,
      card_univ,nsmul_eq_mul]
  · intro x _ hx
    have hn : z+x ≠ 0 := by
      intro he
      have hh := congrArg (z + ·) he
      simp only [← add_assoc,dup,zero_add,add_zero] at hh
      exact hx hh
    simp only [chi_comm z,← mul_assoc,← chi_add,← sum_mul]
    rw [show ∑ a, chi a (z+x) = 0 by simp_rw [chi_comm _ (z+x)]; exact vanish _ hn,zero_mul]
  · simp

def wt (t : ℝ) (b : Bit) := if b = 0 then 1 else t

def mass (t : ℝ) (z : Bits ι) := ∏ i, wt t (z i)

def swap (t : ℝ) := (1-t)/(1+t)

theorem binary_sum (f : Bit → ℝ) : ∑ b, f b = f 0 + f 1 := by
  rw [show (univ : Finset Bit) = {0,1} by ext b; simp [bit_cases b]]
  simp

theorem chi_prod (a x : Bits ι) : chi a x = ∏ i, sign (a i*x i) := by
  suffices hh : ∀ s : Finset ι, sign (∑ i ∈ s, a i*x i) = ∏ i ∈ s, sign (a i*x i) from hh _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [sign]
  | insert j s hj ih => rw [sum_insert hj, sign_add, ih, prod_insert hj]

theorem hat_product [DecidableEq ι] (φ : ι → Bit → ℝ) (a : Bits ι) :
    hat (fun x => ∏ i, φ i (x i)) a =
      ∏ i, (φ i 0 + sign (a i) * φ i 1) := by
  simp only [hat,chi_prod,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (b : Bit) => sign (a i * b) * φ i b)]
  refine prod_congr rfl fun i _ => ?_
  rw [binary_sum]
  simp [sign]

theorem dual [DecidableEq ι] {t : ℝ} (ht : 0 ≤ t) (a : Bits ι) :
    hat (mass t) a = (1+t)^Fintype.card ι * mass (swap t) a := by
  unfold mass
  rw [hat_product (fun _ => wt t)]
  rw [← card_univ, ← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rcases bit_cases (a i) with h|h
  · simp [h,wt,sign]
  · have hn : 1+t ≠ 0 := by positivity
    simp [h,wt,sign,swap,mul_div_cancel₀ _ hn,sub_eq_add_neg]

variable {G : Type*} [AddCommGroup G] [Fintype G] (d : G →+ Bits ι)

def average (F : Bits ι → ℝ) (σ : Bits ι) := ∑ x, F (σ + d x)

theorem hat_average [DecidableEq ι] (F : Bits ι → ℝ) (a : Bits ι) :
    hat (average d F) a = (∑ x, chi a (d x)) * hat F a := by
  rw [sum_mul]
  simp only [hat,average,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight (d x)) (fun z => chi a z * F (z+d x))]
  simp only [Equiv.coe_addRight,chi_add,add_assoc,dup,add_zero]
  apply sum_congr rfl
  intros
  ring

theorem projected (a : Bits ι) :
    ∑ x, chi a (d x) = if ∀ x, inner a (d x) = 0 then (Fintype.card G : ℝ) else 0 := by
  split
  next h => simp [chi,h,sign]
  next h =>
    obtain ⟨x,hx⟩ := not_forall.mp h
    have hu : ∑ y, chi a (d (x+y)) = ∑ y, chi a (d y) :=
      Equiv.sum_comp (Equiv.addLeft x) (fun y => chi a (d y))
    have hc : chi a (d x) = -1 := by simp [chi,sign,hx]
    simp only [map_add,chi_add,hc,neg_one_mul,sum_neg_distrib] at hu
    linarith

theorem max_of_nonneg [DecidableEq ι] {F : Bits ι → ℝ} (h : ∀ a, 0 ≤ hat F a) (z : Bits ι) :
    F z ≤ F 0 := by
  have hc : (0:ℝ) < Fintype.card (Bits ι) := by positivity
  rw [← mul_le_mul_iff_right₀ hc,← invert,← invert]
  refine sum_le_sum fun a _ => ?_
  rw [chi_comm z,zero_chi,one_mul]
  exact mul_le_of_le_one_left (h _) ((le_abs_self _).trans_eq (chi_abs _ _))

theorem ferromagnetic (φ : ι → Bit → ℝ)
    (hp : ∀ i, 0 ≤ φ i 1) (hm : ∀ i, φ i 1 ≤ φ i 0) (z : Bits ι) :
    average d (fun x => ∏ i, φ i (x i)) z ≤ average d (fun x => ∏ i, φ i (x i)) 0 := by
  refine max_of_nonneg (fun a => ?_) z
  rw [hat_average,projected,hat_product]
  refine mul_nonneg (by split <;> positivity) (prod_nonneg fun i _ => ?_)
  rcases bit_cases (a i) with h|h
  · simp only [sign,h,ite_true,one_mul]
    exact add_nonneg ((hp i).trans (hm i)) (hp i)
  · simp [sign,h]
    linarith [hm i]

def part (t : ℝ) := average d (mass t)

theorem part_ge (σ : Bits ι) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ part d t σ :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => by unfold wt; split <;> positivity

theorem part_pos {t : ℝ} (ht : 0 ≤ t) : 0 < part d t 0 := by
  unfold part average
  refine sum_pos' (fun x _ => ?_) ⟨0,mem_univ _,?_⟩
  · exact prod_nonneg fun _ _ => by unfold wt; split <;> positivity
  · simp [mass,wt]

theorem part_le (σ : Bits ι) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    part d t σ ≤ part d t 0 :=
  ferromagnetic d (fun _ => wt t) (by simp [wt,ht]) (by simp [wt,ht']) σ

def pairWeight (s t : ℝ) (z : Bits ι) (i : ι) (b : Bit) :=
  wt s b * wt t (z i + b)

theorem duplicate (s t : ℝ) (a b : Bits ι) :
    part d s a * part d t b =
      ∑ y, average d (fun x => ∏ i, pairWeight s t (a+b+d y) i (x i)) a := by
  unfold part average
  rw [sum_mul]
  simp only [mul_sum]
  rw [sum_comm (f := fun y x => ∏ i, pairWeight s t (a+b+d y) i ((a+d x) i))]
  refine sum_congr rfl fun x _ => ?_
  refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun y => ?_
  rw [mass,mass,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have he : a+b+d (x+y)+(a+d x) = b+d y := by
    rw [map_add,show a+b+(d x+d y)+(a+d x) = a+a+(d x+d x)+(b+d y) by abel,
      dup,dup,zero_add,zero_add]
  simp only [pairWeight,Equiv.coe_addLeft,← Pi.add_apply,he]

/-- At equal coupling this gives supermultiplicativity of the twist
ratios. With the second twist zero it gives monotonicity in the activity. -/
theorem compare {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (a b : Bits ι) :
    part d s a * part d t b ≤ part d s 0 * part d t (a+b) := by
  rw [duplicate,duplicate,zero_add]
  refine sum_le_sum fun y _ => ferromagnetic d (pairWeight s t (a+b+d y)) ?_ ?_ a
  · intro i
    have := hs.trans hst
    unfold pairWeight wt
    split_ifs <;> positivity
  · intro i
    rcases bit_cases ((a+b+d y) i) with h|h
    · simp [pairWeight,h,wt]
      exact (mul_le_of_le_one_right hs ht).trans (hst.trans ht)
    · simpa [pairWeight,h,wt,show (1+1 : Bit) = 0 by decide] using hst

end Mettapedia.QuantumTheory.YangMills.BinaryFlux
