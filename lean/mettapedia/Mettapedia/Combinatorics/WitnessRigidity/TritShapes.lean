import Mettapedia.Combinatorics.WitnessRigidity.TritExtension

/-!
# Reading a factor or a signed clique from a truth table

The product test detects a vanishing contraction. The second test
compares values with the square of a sum of the oriented signs minus
one. Two sign differences then determine the edge coefficients.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Spin
open scoped symmDiff

namespace Packed

variable {ι : Type*} [DecidableEq ι] {i j : ι} {x : Finset ι}
variable {a b k n r t : ℕ} {u v : Frame ι} {f g : Finset ι → F} {p q : Mask} {S T : Finset ι}
variable {A : ι → ι → F} {e : F}
variable {c m : ℕ} {book : List ℕ}
variable [Fintype ι] {z : F}

def total {α : Type} [Zero α] [Add α] (y : ℕ → α) : ℕ → α
  | 0 => 0
  | r+1 => total y r + y r

def sphere (n : ℕ) : Mask :=
  let s := total axis n
  (s.times s).plus ((axis 0).times (axis 0)).opposite

def value (v : Frame ι) (n : ℕ) (x : Finset ι) := ∑ j ∈ range n, v.val x j

omit [Fintype ι] in
theorem total_at (h : Sees v n k x) (le : n ≤ 8) (hk : k < 2^8) :
    At (total axis n) k (value v n x) := by
  induction n with
  | zero => simp [total,value]; exact blank_at k
  | succ n ih =>
    have z := ih (h.mono (Nat.le_succ n)) (by omega)
    have e := (axis_at (show n < 8 by omega) hk)
    rw [h _ (Nat.lt_succ_self _)] at e
    rw [value,sum_range_succ,total]
    exact z.plus e

omit [Fintype ι] in
theorem sphere_reads (v : Frame ι) (le : n ≤ 8) :
    Reads v n (sphere n) (fun x => value v n x ^ 2 - 1) := by
  intro x k hk hx
  have t := total_at hx le hk
  have a := axis_at (by decide : 0 < 8) hk
  have s : signAt k 0 * signAt k 0 = 1 := sq (by unfold signAt; split <;> simp)
  have e := (t.times t).plus (a.times a).opposite
  rw [s,← pow_two,← sub_eq_add_neg] at e
  exact e

omit [Fintype ι] in
theorem value_turn (d : Distinct v n) (ha : a < n) (x : Finset ι) :
    value v n (turn (v.col a) x) = value v n x + v.val x a := by
  rw [← sub_eq_iff_eq_add',value,value,← sum_sub_distrib,sum_eq_single a]
  · rw [Frame.val_turn,sub_eq_add_neg,← neg_add,twice,neg_neg]
  · intro j hj ne
    rw [Frame.val_other (fun e => ne (d j (mem_range.mp hj) a ha e)),sub_self]
  · exact fun h => (h (mem_range.mpr ha)).elim

theorem sphere_edge (q : Quadratic f A) (d : Distinct v n) (ha : a < n)
    (hb : b < n) (ne : v.col a ≠ v.col b)
    (eq : ∀ x, e * f x = value v n x ^ 2 - 1) :
    e * A (v.col a) (v.col b) = v.sgn a * v.sgn b := by
  have diff (x) : e * spin (v.col a) x * linear (A (v.col a)) x =
      value v n x ^ 2 - (value v n x + v.val x a)^2 := by
    rw [mul_assoc,← q.diff,mul_sub,eq,eq,value_turn d ha]
    ring
  have u := diff ∅
  have z := diff (turn (v.col b) ∅)
  rw [spin_other ne,linear_turn,value_turn d hb,Frame.val_other ne] at z
  simp only [Frame.val,spin,notMem_empty,ite_false,one_mul,mul_one] at u z
  linear_combination z - u - two_mul (v.sgn a * v.sgn b)

theorem sphere_clique (q : Quadratic f A) (d : Distinct v n) (hs : slots v n = vertices A)
    (he : e ≠ 0) (eq : ∀ x, e * f x = value v n x ^ 2 - 1) :
    Clique A (vertices A) := by
  refine ⟨e,he,?_⟩
  rw [← hs]
  intro i hi j hj k hk ij jk ik
  obtain ⟨a,ha,rfl⟩ := mem_slots.mp hi
  obtain ⟨b,hb,rfl⟩ := mem_slots.mp hj
  obtain ⟨c,hc,rfl⟩ := mem_slots.mp hk
  have e₁ := sphere_edge q d ha hb ij eq
  have e₂ := sphere_edge q d ha hc ik eq
  have e₃ := sphere_edge q d hb hc jk eq
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero he he) he)
  calc
    _ = (e*A (v.col a) (v.col b)) * (e*A (v.col a) (v.col c)) *
        (e*A (v.col b) (v.col c)) := by ring
    _ = (v.sgn a * v.sgn a)*(v.sgn b * v.sgn b)*(v.sgn c * v.sgn c) := by rw [e₁,e₂,e₃]; ring
    _ = _ := by rw [sq (v.nz a),sq (v.nz b),sq (v.nz c),sq he]; simp [sq he]

def cancels (p : Mask) : Bool := (p.times ((axis 0).plus (axis 1))).same blank

theorem cancels_factored (q : Quadratic f A) (d : Distinct v n) (hs : slots v n = vertices A)
    (he : e ≠ 0) (rd : Reads v n p (fun x => e * f x)) (le : n ≤ 8) (lo : 2 ≤ n)
    (test : cancels p = true) : Factored f A := by
  let i := v.col 0
  let j := v.col 1
  let z := v.sgn 0 * v.sgn 1
  have ne : i ≠ j := fun h => (by decide : (0:ℕ) ≠ 1) (d _ (by omega) _ lo h)
  have hi : i ∈ vertices A := hs ▸ col_mem v (by omega : 0 < n)
  have hj : j ∈ vertices A := hs ▸ col_mem v lo
  have hz : z ≠ 0 := mul_ne_zero (v.nz _) (v.nz _)
  have zero (x : Finset ι) (eq : spin i x = z * spin j x) : f x = 0 := by
    obtain ⟨k,hk,h⟩ := realize v x 8
    have e₀ := axis_at (by decide : 0 < 8) hk
    have e₁ := axis_at (by decide : 1 < 8) hk
    rw [h _ (by decide)] at e₀ e₁
    have b := (rd x k hk (h.mono le)).times (e₀.plus e₁)
    rw [Mask.eq_of_same test] at b
    have w := b.unique (blank_at _)
    change e * f x * (v.val x 0 + v.val x 1) = 0 at w
    have ht : v.val x 0 = v.val x 1 := by
      change spin i x * v.sgn 0 = spin j x * v.sgn 1
      rw [eq]
      unfold z
      linear_combination spin j x * v.sgn 1 * sq (v.nz 0)
    rw [ht,twice] at w
    exact (mul_eq_zero.mp ((mul_eq_zero.mp w).resolve_right
      (neg_ne_zero.mpr (v.val_ne _ _)))).resolve_left he
  refine ⟨i,hi,j,hj,ne,z,hz,?_⟩
  have empty (x) : contract f A i j z x = 0 := by
    rw [contract_eq q hz]
    split
    · exact zero _ ‹_›
    next hn =>
      have h := (slope_sign _ _ (spin_ne i x) (mul_ne_zero hz (spin_ne j x))).resolve_left hn
      apply zero
      rw [spin_turn,spin_other ne.symm,h,neg_neg]
  simp [weight,empty]

end Packed

end Spin
end Mettapedia.Combinatorics.WitnessRigidity
