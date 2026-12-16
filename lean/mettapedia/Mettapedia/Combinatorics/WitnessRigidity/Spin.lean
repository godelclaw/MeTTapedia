import Mettapedia.Combinatorics.WitnessRigidity.Compile
import Mettapedia.Combinatorics.WitnessRigidity.Projected

/-!
# Linear forms in ternary signs

Encode a bit by a sign. After adjoining one reference sign, every
quadratic polynomial can be made invariant under simultaneous reversal.
Exchanging the reference with any other sign preserves this class.
The single-site difference of a linear form has a particularly simple
normalization in characteristic three.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Spin
open scoped symmDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {i j k : ι} {x : Finset ι}

/-- The two values are +1 and -1, with +1 at a zero bit. -/
def spin (i : ι) (x : Finset ι) : F := if i ∈ x then -1 else 1

def turn (i : ι) (x : Finset ι) := x ∆ {i}

def linear (a : ι → F) (x : Finset ι) := ∑ i, spin i x * a i

def active (a : ι → F) := univ.filter fun i => a i ≠ 0

theorem sq {a : F} (h : a ≠ 0) : a*a = 1 :=
  (show ∀ u : F, u ≠ 0 → u*u = 1 by decide) _ h

theorem twice (a : F) : a+a = -a := by revert a; decide

theorem two_mul (a : F) : 2*a = -a := by revert a; decide

omit [Fintype ι] in
@[simp] theorem spin_ne (i : ι) (x : Finset ι) : spin i x ≠ 0 := by
  unfold spin; split <;> simp

omit [Fintype ι] in
@[simp] theorem spin_sq (i : ι) (x : Finset ι) : spin i x * spin i x = 1 :=
  sq (spin_ne i x)

omit [Fintype ι] in
theorem spin_bit (i : ι) (x : Finset ι) : spin i x = 1 + bit F i x := by
  by_cases h : i ∈ x <;> simp [spin,bit,h,twice]

omit [Fintype ι] in
theorem spin_linear (i : ι) : LinearForm (spin i) := by
  rw [funext (spin_bit i)]
  exact (LinearForm.const _).add (LinearForm.bit _ _)

omit [Fintype ι] in
@[simp] theorem turn_turn (i : ι) (x : Finset ι) : turn i (turn i x) = x :=
  symmDiff_symmDiff_cancel_right ..

omit [Fintype ι] in
@[simp] theorem spin_turn (i : ι) (x : Finset ι) : spin i (turn i x) = -spin i x := by
  by_cases h : i ∈ x <;> simp [spin,turn,mem_symmDiff,h]

omit [Fintype ι] in
theorem spin_other (ne : j ≠ i) (x : Finset ι) : spin j (turn i x) = spin j x := by
  simp [spin,turn,mem_symmDiff,ne]

theorem sum_turn (i : ι) (g : Finset ι → ℕ) : ∑ x, g (turn i x) = ∑ x, g x :=
  Equiv.sum_comp (Function.Involutive.toPerm (turn i) (turn_turn i)) g

theorem linear_form (a : ι → F) : LinearForm (linear a) :=
  LinearForm.sum (u := fun i x => spin i x * a i) (fun i _ => (spin_linear i).mul_right _)

theorem linear_turn (a : ι → F) (i : ι) (x : Finset ι) :
    linear a (turn i x) = linear a x + spin i x * a i := by
  rw [← sub_eq_iff_eq_add',linear,linear,← sum_sub_distrib,sum_eq_single i]
  · rw [spin_turn,← sub_mul,sub_eq_add_neg,twice,neg_neg]
  · exact fun j _ ne => by rw [spin_other ne,sub_self]
  · simp

theorem linear_formula (a : ι → F) (x : Finset ι) :
    linear a x = (∑ i, a i) + ∑ i ∈ x, a i := by
  simp only [linear,spin_bit,add_mul,one_mul,sum_add_distrib,bit,ite_mul,zero_mul,
    sum_ite_mem _ _ a,univ_inter]

theorem linear_zero_iff (a : ι → F) : (∀ x, linear a x = 0) ↔ ∀ i, a i = 0 := by
  constructor
  · intro h i
    have e := linear_turn a i ∅
    simpa [h,spin] using e.symm
  · intro h x
    simp [linear,h]

theorem linear_residue (a : ι → F) :
    (2:ℤ)^(active a).card * (2 * 2^Fintype.card ι - 3 * (weight (linear a) : ℤ)) =
      2^Fintype.card ι * ((-1)^(active a).card * 2) := by
  let g := fun x => 2 + linear a x
  have hg : LinearForm g := (LinearForm.const 2).add (linear_form a)
  have he : slope g = a := by
    funext j
    simp [slope,g,linear_formula]
  have hc : centre univ g = 2 := by rw [centre,he]; simp [g,linear_formula]
  have hm : misses univ g + weight (linear a) = 2^Fintype.card ι := by
    rw [← sum_presence (linear a) univ (by exact fun _ h => (h (subset_univ _)).elim),
      misses,← sum_add_distrib,sum_const_nat (m := 1),card_powerset,card_univ,mul_one]
    intro x _
    by_cases h : linear a x = 0 <;> simp [miss,g,h]
  have h := hg.residue_count univ
  simp only [hc,contrast,ite_true,relevant,he,card_univ] at h
  have e : 2 * (2:ℤ)^Fintype.card ι - 3 * (weight (linear a) : ℤ) =
      3 * (misses univ g : ℤ) - 2^Fintype.card ι := by
    have hm' := congrArg (fun z : ℕ => (z:ℤ)) hm
    simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] at hm'
    omega
  rw [e]
  exact h

/-- With five or more summands the zero probability lies strictly
between a quarter and three eighths. -/
theorem linear_interval {a : ι → F} (h : 5 ≤ (active a).card) :
    5 * 2^Fintype.card ι < 8 * weight (linear a) ∧
    4 * weight (linear a) < 3 * 2^Fintype.card ι := by
  let k := (active a).card
  let N := (2:ℤ)^Fintype.card ι
  let w := (weight (linear a) : ℤ)
  have hn : 0 < N := by unfold N; positivity
  have hk : (32:ℤ) ≤ 2^k :=
    pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) h
  have h₁ : -2 ≤ (-1:ℤ)^k * 2 ∧ (-1:ℤ)^k * 2 ≤ 2 := by
    rcases Nat.even_or_odd k with e|e
    · rw [e.neg_one_pow]; decide
    · rw [e.neg_one_pow]; decide
  have e : (2:ℤ)^k * (2*N - 3*w) = N * ((-1)^k * 2) := linear_residue a
  have lo := mul_le_mul_of_nonneg_left h₁.1 hn.le
  have hi := mul_le_mul_of_nonneg_left h₁.2 hn.le
  have ans : 5*N < 8*w ∧ 4*w < 3*N := by
    constructor
    · by_contra! hlow
      have := mul_le_mul_of_nonneg_right hk (show 0 ≤ 2*N - 3*w by omega)
      linarith
    · by_contra! hhigh
      have := mul_le_mul_of_nonpos_right hk (show 2*N - 3*w ≤ 0 by omega)
      linarith
  unfold N w at ans
  exact_mod_cast ans

end Spin
end Mettapedia.Combinatorics.WitnessRigidity
