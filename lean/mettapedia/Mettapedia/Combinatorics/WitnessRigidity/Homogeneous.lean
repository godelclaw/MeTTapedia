import Mettapedia.Combinatorics.WitnessRigidity.ThroughEight

/-!
# Adjoining a reference sign

Multiply every sign by a common extra sign. The linear part of an
ordinary quadratic now consists of interactions with the reference.
This gives a two-to-one lift preserving support density.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Spin
open scoped symmDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {i j k : ι} {x : Finset ι}
variable {f g : Finset ι → F} {A B : ι → ι → F} {e : F} {S T : Finset ι}

def Form (f : Finset ι → F) : Prop := ∃ A, Quadratic f A

theorem Form.constant (c : F) : Form (fun _ : Finset ι => c) :=
  ⟨fun _ _ => 0,fun _ _ => rfl,fun _ => rfl,fun _ _ => by simp [linear]⟩

theorem Form.sub (hf : Form f) (hg : Form g) : Form (fun x => f x - g x) := by
  obtain ⟨A,a⟩ := hf
  obtain ⟨B,b⟩ := hg
  refine ⟨fun i j => A i j - B i j,?_,?_,?_⟩
  · intro i j
    rw [a.symm i j,b.symm i j]
  · intro i
    rw [a.diag,b.diag,sub_self]
  intro i x
  rw [sub_sub_sub_comm,a.diff,b.diff]
  simp [linear,mul_sub,sum_sub_distrib]

theorem Form.scale (hf : Form f) (c : F) : Form (fun x => c * f x) := by
  obtain ⟨A,a⟩ := hf
  refine ⟨fun i j => c * A i j,?_,?_,?_⟩
  · intro i j
    rw [a.symm i j]
  · intro i
    rw [a.diag,mul_zero]
  intro i x
  rw [← mul_sub,a.diff,mul_left_comm c,linear,linear,mul_sum]
  exact congrArg _ (sum_congr rfl fun _ _ => mul_left_comm ..)

theorem Form.add (hf : Form f) (hg : Form g) : Form (fun x => f x + g x) := by
  simpa using hf.sub (hg.scale (-1))

theorem Form.sum {J : Type*} (U : Finset J) {p : J → Finset ι → F}
    (h : ∀ i ∈ U, Form (p i)) : Form (fun x => ∑ i ∈ U, p i x) := by
  classical
  induction U using Finset.induction_on with
  | empty => simpa using Form.constant (ι := ι) 0
  | @insert i U hi ih =>
    simp_rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Form.product (i j : ι) : Form (fun x => spin i x * spin j x) := by
  by_cases ne : i = j
  · simpa [ne] using Form.constant (ι := ι) 1
  let A (a b : ι) : F := if a = i ∧ b = j ∨ a = j ∧ b = i then -1 else 0
  refine ⟨A,?_,?_,?_⟩
  · intro a b; simp [A,and_comm,or_comm]
  · intro a
    by_cases h : a = i <;> simp [A,h,ne]
  intro k x
  by_cases ki : k = i
  · subst k
    simp [spin_other (Ne.symm ne),linear,A,ne,mul_ite,sum_ite_eq',
      sub_eq_add_neg,twice]
  by_cases kj : k = j
  · subst k
    simp [spin_other ne,linear,A,ki,sum_ite_eq',sub_eq_add_neg,twice,mul_comm]
  simp [spin_other (Ne.symm ki),spin_other (Ne.symm kj),linear,A,ki,kj]

/-- Recover Boolean variables as disagreements with the reference. -/
def decode (x : Finset (Option ι)) : Finset ι :=
  univ.filter fun i => spin (some i) x ≠ spin none x

def lift (f : Finset ι → F) (x : Finset (Option ι)) : F := f (decode x)

theorem decode_bit (i : ι) (x : Finset (Option ι)) :
    bit F i (decode x) = spin (some i) x * spin none x - 1 := by
  by_cases hi : some i ∈ x <;> by_cases hn : none ∈ x <;>
    simp [bit,decode,spin,hi,hn,show (-1:F) ≠ 1 by decide,show (1:F) ≠ -1 by decide] <;> decide

theorem form_bit (i : ι) : Form (lift (bit F i)) := by
  change Form (fun x => bit F i (decode x))
  simp_rw [decode_bit]
  exact (Form.product ..).sub (Form.constant _)

theorem form_monomial (h : S.card ≤ 2) : Form (lift (monomial F S)) := by
  rcases Nat.eq_zero_or_pos S.card with e|e
  · rw [card_eq_zero.mp e]
    unfold lift
    simpa [monomial] using Form.constant (ι := Option ι) 1
  by_cases w : S.card = 1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp w
    unfold lift
    simp_rw [monomial_eq,prod_singleton]
    exact form_bit i
  obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp (show S.card = 2 by omega)
  have he : lift (monomial F {i,j}) = fun x =>
      spin (some i) x * spin (some j) x - spin (some i) x * spin none x -
        spin (some j) x * spin none x + 1 := by
    funext x
    rw [lift,monomial_eq,prod_pair ne,decode_bit,decode_bit]
    linear_combination spin (some i) x * spin (some j) x * spin_sq none x
  rw [he]
  exact (((Form.product ..).sub (Form.product ..)).sub (Form.product ..)).add (Form.constant _)

theorem lift_form (h : DegreeLE f 2) : Form (lift f) := by
  have v := WitnessRigidity.degree_iff.mp h
  have e : projected (twist f) univ = f := by
    funext x
    simp only [projected,inter_univ,signed,face_univ,twist,← mul_assoc,← mul_pow,
      neg_mul_neg,one_mul,one_pow]
  rw [← e,funext (projected_expansion (twist f) univ)]
  unfold lift
  apply Form.sum
  intro T ht
  by_cases ht : T.card ≤ 2
  · exact (form_monomial ht).scale _
  have hz := v (univ \ T) (by rw [card_sdiff_of_subset (subset_univ _),card_univ]
                              have := card_le_univ T
                              omega)
  simp only [hz,mul_zero,zero_mul]
  exact Form.constant _

end Spin
end Mettapedia.Combinatorics.WitnessRigidity
