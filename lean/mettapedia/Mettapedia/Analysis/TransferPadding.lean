import Mettapedia.Analysis.CyclicReflection
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Star
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/-!
# Reflected trace estimates with a spare interval

For dyadically many marked slabs on a time circle, consolidate all unused
transfer powers into a single gap. Its position can be chosen separately
in each reflected product. The power comparison here is the dyadic
Lieb–Thirring inequality. Only cyclicity and the quadratic trace
inequality are needed.
-/

set_option autoImplicit false
noncomputable section

open Mettapedia.Analysis.CyclicReflection

namespace Mettapedia.Analysis.TransferPadding

variable {R : Type*} [Monoid R] [StarMul R]

/-- The properties of the trace used in the reflection argument. -/
structure Trace (R : Type*) [Monoid R] [StarMul R] where
  tr : R → ℝ
  rotate (a b : R) : tr (a * b) = tr (b * a)
  pair (a b : R) : 2 * tr (a * b) ≤ tr (a * star a) + tr (star b * b)

namespace Trace

variable (T : Trace R)

theorem cycle (a b : R) (n : ℕ) :
    T.tr ((a * b)^n) = T.tr ((b * a)^n) := by
  cases n with
  | zero => simp
  | succ n => rw [pow_succ,← mul_assoc,mul_pow_mul,T.rotate,pow_succ',mul_assoc]

def price (n : ℕ) (a : R) := T.tr ((a * star a)^n)

@[simp] theorem price_star (n : ℕ) (a : R) : T.price n (star a) = T.price n a := by
  rw [price,price,star_star,T.cycle]

omit [StarMul R] in
private theorem pairs {ι : Type*} {τ : ι → ι} (ht : Function.Involutive τ)
    (F : ι → R) (i : ι) (n : ℕ) :
    ((alternating τ i (2*n)).map F).prod = (F i * F (τ i))^n := by
  induction n with
  | zero => simp [alternating]
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,alternating,alternating,ht i]
    simp only [List.map_cons,List.prod_cons,ih,pow_succ',mul_assoc]

private theorem mirror_prod {ι : Type*} {τ : ι → ι} (F : ι → R)
    (hs : ∀ i, F (τ i) = star (F i)) (w : List ι) :
    ((mirror τ w).map F).prod = star (w.map F).prod := by
  induction w with
  | nil => simp [mirror]
  | cons i w ih => simp [mirror_cons,ih,star_mul,hs]

private theorem reflect {ι : Type*} [Fintype ι] {τ : ι → ι}
    (ht : Function.Involutive τ) (F : ι → R) (hs : ∀ i, F (τ i) = star (F i))
    (n : ℕ) (hn : 0 < n) (w : List ι) (hw : w.length = 2*n) :
    (↑(2*n : ℕ) : ℝ) * T.tr (w.map F).prod ≤
      (w.map fun i => T.price n (F i)).sum := by
  let c (i : ι) := T.price n (F i)
  let r : ℝ := ↑(2*n : ℕ)
  let G (u : List ι) := r * T.tr (u.map F).prod - (u.map c).sum
  have hc (a b : List ι) : G (a++b) = G (b++a) := by
    simp only [G,List.map_append,List.prod_append,List.sum_append]
    rw [T.rotate, add_comm]
  have hr (a : List ι) : ((mirror τ a).map c).sum = (a.map c).sum := by
    simp [mirror,List.map_reverse,Function.comp_def,c,hs]
  have hf (a b : List ι) (_ : a.length = n) (_ : b.length = n) :
      2 * G (a++b) ≤ G (a ++ mirror τ a) + G (mirror τ b ++ b) := by
    simp only [G,List.map_append,List.prod_append,List.sum_append,hr,mirror_prod F hs]
    linarith only [mul_le_mul_of_nonneg_left (T.pair (a.map F).prod (b.map F).prod)
      (show 0 ≤ r by dsimp [r]; positivity)]
  obtain ⟨i,hi⟩ := CyclicReflection.maximum ht hc hf hn w hw
  rw [alternating_cycle ht] at hi
  have hz : G (alternating τ i (2*n)) = 0 := by
    clear hi
    have hu : ∀ k, ((alternating τ i k).map c).sum = (k:ℝ) * c i := by
      intro k
      induction k generalizing i with
      | zero => simp [alternating]
      | succ k ih =>
        rw [alternating,List.map_cons,List.sum_cons,ih,show c (τ i) = c i by simp [c,hs]]
        push_cast
        ring
    simp only [G,pairs ht,hs,hu]
    exact sub_self _
  rw [hz] at hi
  exact sub_nonpos.mp hi

/-- Arithmetic trace Hölder inequality. Scaling each input separately gives
the geometric-mean version. -/
theorem mean {ι : Type*} [Fintype ι] (A : ι → R)
    {n : ℕ} (hn : 0 < n) (w : List ι) (hw : w.length = 2*n) :
    (↑(2*n : ℕ) : ℝ) * T.tr (w.map A).prod ≤
      (w.map fun i => T.price n (A i)).sum := by
  let τ : ι × Bool → ι × Bool := fun p => (p.1,!p.2)
  let F : ι × Bool → R := fun p => if p.2 then star (A p.1) else A p.1
  have ht : Function.Involutive τ := by intro p; simp [τ]
  have hs : ∀ i, F (τ i) = star (F i) := by
    rintro ⟨i,_|_⟩ <;> simp [τ,F]
  have h := T.reflect ht F hs n hn (w.map (fun i => (i,false))) (by simpa using hw)
  simpa [List.map_map,Function.comp_def,F] using h

/-- The arithmetic comparison for a repeated pair of words. -/
theorem repeat_pair (a b : R) (n : ℕ) :
    2 * T.tr ((a * b)^n) ≤ T.price n a + T.price n b := by
  by_cases hn : n = 0
  · simp [hn,price,two_mul]
  let A (i : Bool) := if i then b else a
  let c (i : Bool) := T.price n (A i)
  have hc : ∀ k, ((alternating Bool.not false (2*k)).map c).sum =
      k * (T.price n a + T.price n b) := by
    intro k
    induction k with
    | zero => simp [alternating]
    | succ k ih =>
      rw [show 2*(k+1)=2*k+1+1 by omega,alternating,alternating]
      simp only [Bool.not_false,Bool.not_true,List.map_cons,List.sum_cons,ih]
      simp only [c,A,Bool.false_eq_true,↓reduceIte,Nat.cast_succ]
      ring
  have h := T.mean A (Nat.pos_of_ne_zero hn) (alternating Bool.not false (2*n)) (by simp)
  have ht : Function.Involutive Bool.not := Bool.not_not
  change _ ≤ ((alternating Bool.not false (2*n)).map c).sum at h
  rw [hc,pairs ht] at h
  change ↑(2*n : ℕ) * T.tr ((a * b)^n) ≤ _ at h
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_comm (2:ℝ),mul_assoc] at h
  exact le_of_mul_le_mul_left h (by positivity)

/-- Dyadic trace comparison for two self-adjoint factors. -/
theorem dyadic {x y : R} (hx : star x = x) (hy : star y = y) (j : ℕ) :
    T.tr ((x*y)^(2^j)) ≤ T.tr (x^(2^j) * y^(2^j)) := by
  induction j generalizing x y with
  | zero => simp
  | succ j ih =>
    have h := T.repeat_pair (x*y) (x*y) (2^j)
    have hcyc : T.price (2^j) (x*y) = T.tr (((x*x)*(y*y))^(2^j)) := by
      rw [price,star_mul,hx,hy,← mul_assoc, T.cycle _ x,← mul_assoc,← mul_assoc,mul_assoc (x*x)]
    rw [hcyc] at h
    rw [pow_succ',pow_mul (x*y),sq,pow_mul x,pow_mul y,sq,sq]
    apply le_trans _ (ih (x := x*x) (y := y*y) (by simp [star_mul,hx]) (by simp [star_mul,hy]))
    linarith

private theorem toward_zero (f : ℕ → ℕ → ℝ)
    (hc : ∀ i j, 2 * f (i+1) (j+1) ≤ f i (j+2) + f (i+2) j)
    (i j : ℕ) (h : f (i+1) j ≤ f i (j+1)) :
    f (i+1) j ≤ f 0 (i+1+j) := by
  induction i generalizing j with
  | zero => simpa [add_comm] using h
  | succ i ih =>
    refine h.trans ?_
    rw [show i+1+1+j=i+1+(j+1) by omega]
    exact ih (j+1) (by linarith only [h,hc i j])

private theorem convex_pair (f : ℕ → ℕ → ℝ)
    (hc : ∀ i j, 2 * f (i+1) (j+1) ≤ f i (j+2) + f (i+2) j)
    (i j : ℕ) :
    f i j ≤ max (f 0 (i+j)) (f (i+j) 0) := by
  cases i with
  | zero => simp
  | succ i =>
    rcases le_total (f (i+1) j) (f i (j+1)) with h|h
    · exact (toward_zero f hc i j h).trans (le_max_left ..)
    · apply le_max_of_le_right
      cases j with
      | zero => simp
      | succ j =>
        have hh := toward_zero (fun x y => f y x) (fun u v => by
          rw [add_comm (f (v+2) u)]
          exact hc v u) j (i+1) (by linarith only [h,hc i j])
        rw [show j+1+(i+1)=i+1+(j+1) by omega] at hh
        exact hh

private theorem padded_midpoint {x : R} (hx : star x = x) (a : R) (n i j : ℕ) :
    2 * T.price n (x^(i+1) * a * x^(j+1)) ≤
      T.price n (x^i * a * x^(j+2)) + T.price n (x^(i+2) * a * x^j) := by
  have he (r s u v : ℕ) :
      T.tr (((x^r * a * x^s) * star (x^u * a * x^v))^n) =
        T.tr ((a * x^(s+v) * star a * x^(u+r))^n) := by
    simp only [star_mul,star_pow,hx,pow_add,mul_assoc]
    rw [T.cycle (x^r),mul_assoc]
    simp only [mul_assoc]
  have h := T.repeat_pair (x^i * a * x^(j+2)) (star (x^(i+2) * a * x^j)) n
  rw [price_star,he] at h
  rw [price,he,show j+1+(j+1)=j+2+j by omega,show i+1+(i+1)=i+2+i by omega]
  exact h

/-- At fixed total padding, the maximum occurs with all the spare
interval on one side. The two orientations can have different costs. -/
theorem one_side {x : R} (hx : star x = x) (a : R) (n l r : ℕ) :
    T.price n (x^l * a * x^r) ≤
      max (T.price n (a * x^(l+r))) (T.price n (x^(l+r) * a)) := by
  simpa only [pow_zero,mul_one,one_mul] using
    convex_pair (fun i j => T.price n (x^i * a * x^j)) (T.padded_midpoint hx a n) l r

private theorem after {x : R} (hx : star x = x) (a : R) (j t : ℕ) :
    T.price (2^j) (a * x^t) ≤ T.tr ((star a * a)^(2^j) * x^(t*(2*2^j))) := by
  rw [price,star_mul,star_pow,hx,←mul_assoc,T.cycle _ (star a),←mul_assoc,
    ←mul_assoc,mul_assoc (star a * a)]
  have h := T.dyadic (x := star a * a) (y := x^(t*2))
    (by simp [star_mul]) (by simp [star_pow,hx]) j
  rw [pow_mul x t, sq] at h
  rw [← Nat.mul_assoc,pow_mul x (t*2),pow_mul x t,sq]
  exact h


/-- With interval length measured in units of one root of the transfer,
the comparison on the right only uses powers of the transfer itself. -/
theorem slab {x : R} (hx : star x = x) (a : R) (j l r : ℕ) :
    T.price (2^j) (x^l * a * x^r) ≤
      max (T.tr ((star a * a)^(2^j) * (x^(2*2^j))^(l+r)))
          (T.tr ((a * star a)^(2^j) * (x^(2*2^j))^(l+r))) := by
  refine (T.one_side hx a _ _ _).trans (max_le_max ?_ ?_)
  · rw [← pow_mul,Nat.mul_comm (2*2^j)]
    exact T.after hx a j _
  · rw [← T.price_star,star_mul,star_pow,hx,← pow_mul,Nat.mul_comm (2*2^j)]
    simpa only [star_star] using T.after hx (star a) j (l+r)

/-- A finite collection of slabs of possibly different widths.
Each of the two reflected products, with all the spare steps collected
into a single ordinary gap, must have trace bounded by the same number. -/
theorem disseminate {ι : Type*} [Fintype ι] {x : R} (hx : star x = x)
    (A : ι → R) (l r : ι → ℕ) (j : ℕ) (w : List ι)
    (hw : w.length = 2*2^j) {Z : ℝ}
    (h₁ : ∀ i, T.tr ((star (A i) * A i)^(2^j) * (x^(2*2^j))^(l i+r i)) ≤ Z)
    (h₂ : ∀ i, T.tr ((A i * star (A i))^(2^j) * (x^(2*2^j))^(l i+r i)) ≤ Z) :
    T.tr (w.map fun i => x^(l i) * A i * x^(r i)).prod ≤ Z := by
  let F (i : ι) := x^(l i) * A i * x^(r i)
  have he (v : List ι) : (v.map fun i => T.price (2^j) (F i)).sum ≤ v.length * Z := by
    induction v with
    | nil => simp
    | cons i v ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm]
      exact add_le_add ih ((T.slab hx (A i) j _ _).trans (max_le (h₁ i) (h₂ i)))
  have hb := he w
  rw [hw] at hb
  exact le_of_mul_le_mul_left ((T.mean F (by positivity) w hw).trans hb) (by positivity)

end Trace


variable (σ : Type*) [Fintype σ] [DecidableEq σ]

/-- Ordinary trace on real matrices. -/
def matrix : Trace (Matrix σ σ ℝ) where
  tr := Matrix.trace
  rotate := Matrix.trace_mul_comm
  pair a b := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.star_apply,star_trivial]
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    nlinarith [sq_nonneg (a i j - b j i)]

variable {σ}

private theorem normalized (a b y : Matrix σ σ ℝ) (n : ℕ) {u z : ℝ} (hu : 0 < u)
    (h : Matrix.trace ((a*b)^n * y) ≤ u^(2*n) * z) :
    Matrix.trace (((u⁻¹ • a) * (u⁻¹ • b))^n * y) ≤ z := by
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,← sq,smul_pow,← pow_mul,
      Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,inv_pow]
  exact (inv_mul_le_iff₀ (pow_pos hu _)).mpr h

/-- Product bound for a periodic experiment. Here the ordinary transfer
matrix is the indicated even power of the symmetric matrix `x`. Taking
a positive root permits integer slab widths on a period of any length. -/
theorem product {ι : Type*} [Fintype ι] {x : Matrix σ σ ℝ} (hx : star x = x)
    (A : ι → Matrix σ σ ℝ) (l r : ι → ℕ) (j : ℕ) (w : List ι)
    (hw : w.length = 2*2^j) {Z : ℝ} (q : ι → ℝ) (hq : ∀ i, 0 < q i)
    (h₁ : ∀ i, Matrix.trace ((star (A i) * A i)^(2^j) * (x^(2*2^j))^(l i+r i)) ≤
      q i^(2*2^j) * Z)
    (h₂ : ∀ i, Matrix.trace ((A i * star (A i))^(2^j) * (x^(2*2^j))^(l i+r i)) ≤
      q i^(2*2^j) * Z) :
    Matrix.trace (w.map fun i => x^(l i) * A i * x^(r i)).prod ≤ (w.map q).prod * Z := by
  let B (i : ι) := (q i)⁻¹ • A i
  have hh (i : ι) : star (B i) = (q i)⁻¹ • star (A i) := by
    simp [B,star_smul]
  have h := (matrix σ).disseminate hx B l r j w hw (Z := Z)
    (fun i => by rw [hh]; exact normalized _ _ _ _ (hq i) (h₁ i))
    (fun i => by rw [hh]; exact normalized _ _ _ _ (hq i) (h₂ i))
  have hs (v : List ι) : (v.map fun i => x^(l i) * B i * x^(r i)).prod =
      (v.map q).prod⁻¹ • (v.map fun i => x^(l i) * A i * x^(r i)).prod := by
    induction v with
    | nil => simp
    | cons i v ih =>
      simp only [List.map_cons,List.prod_cons,ih]
      simp only [B,Matrix.mul_smul,
        Matrix.smul_mul,smul_smul,mul_inv]
      rw [mul_comm _ (q i)⁻¹]
  change Matrix.trace _ ≤ Z at h
  rw [hs,Matrix.trace_smul,smul_eq_mul] at h
  have hp : 0 < (w.map q).prod := List.prod_pos (by
    simp only [List.mem_map]
    rintro _ ⟨i,_,rfl⟩
    exact hq i)
  exact (inv_mul_le_iff₀ hp).mp h

end Mettapedia.Analysis.TransferPadding
