import Mettapedia.Combinatorics.WitnessRigidity.Residual
import Mathlib.Data.Nat.Choose.Sum

/-!
# Boolean degree and support

The coefficient of a set of variables is an alternating sum on its
powerset, up to sign. Multiplying the truth table by parity converts
this degree condition into a lower bound on the order of its moments.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
variable {f : Finset ι → K} {Y y : Finset ι} {m : ℕ}
variable {d : ℕ}

/-- The degree of the multilinear interpolation on the cube is at most `d`. -/
def DegreeLE (f : Finset ι → K) (d : ℕ) : Prop :=
  ∀ S : Finset ι, d < S.card → ∑ T ∈ S.powerset, (-1 : K)^T.card * f T = 0

def twist (f : Finset ι → K) (x : Finset ι) : K := (-1 : K)^x.card * f x

omit [DecidableEq ι] in
theorem weight_twist [DecidableEq K] (f : Finset ι → K) : weight (twist f) = weight f := by
  simp [weight, twist]

theorem face_empty (f : Finset ι → K) (S : Finset ι) :
    face f S ∅ = ∑ T ∈ Sᶜ.powerset, f T := by
  unfold face
  apply sum_congr _ (fun _ _ => rfl)
  ext x
  simp only [mem_filter, mem_univ, true_and, mem_powerset,
    subset_compl_iff_disjoint_right, disjoint_iff_inter_eq_empty]

theorem degree_iff : DegreeLE f d ↔ Vanishes (twist f) (Fintype.card ι - d) := by
  constructor
  · intro h S hs
    rw [face_empty]
    exact h _ (by rw [card_compl]; omega)
  · intro h S hs
    have := card_le_univ S
    have H := h Sᶜ (by rw [card_compl]; omega)
    rw [face_empty, compl_compl] at H
    exact H

theorem parity_order (K : Type*) [Field K] (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Vanishes (fun x : Finset ι => (-1 : K)^x.card) (Fintype.card ι) := by
  intro S hs
  rw [face_empty]
  have hc : Sᶜ.Nonempty := card_pos.mp (by rw [card_compl]; omega)
  have he := congrArg (fun z : ℤ => (z : K)) (sum_powerset_neg_one_pow_card_of_nonempty hc)
  simpa only [Int.cast_sum, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_zero] using he

/-- A degree certificate by testing multiplication against tables of every order. -/
def Cost (g : Finset ι → K) (d : ℕ) : Prop :=
  ∀ (f : Finset ι → K) (m : ℕ), Vanishes f m → Vanishes (fun x => f x * g x) (m-d)

theorem Cost.degree (h : Cost f d) : DegreeLE f d :=
  degree_iff.mpr (h _ _ (parity_order K ι))

theorem LinearForm.cost (h : LinearForm f) : Cost f 1 :=
  fun _ _ hf => hf.mul_linear h

theorem Cost.one : Cost (fun _ : Finset ι => (1 : K)) 0 := by
  intro f m hf
  simpa using hf

theorem Cost.mono {e : ℕ} (h : Cost f d) (he : d ≤ e) : Cost f e :=
  fun g m hg => (h g m hg).mono (by omega)

theorem Cost.sub {g : Finset ι → K} (h : Cost f d) (k : Cost g d) :
    Cost (fun x => f x - g x) d := by
  intro q m hq
  simpa only [mul_sub] using (h q m hq).sub (k q m hq)

theorem Cost.mul {g : Finset ι → K} {e : ℕ} (h : Cost f d) (k : Cost g e) :
    Cost (fun x => f x * g x) (d+e) := by
  intro q m hq
  simpa only [Nat.sub_sub, mul_assoc] using k _ _ (h q m hq)

theorem Cost.prod {α : Type*} (s : Finset α) {g : α → Finset ι → K} {c : α → ℕ}
    (h : ∀ i ∈ s, Cost (g i) (c i)) :
    Cost (fun x => ∏ i ∈ s, g i x) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Cost.one (ι := ι) (K := K))
  | @insert i s hi ih =>
    rw [sum_insert hi]
    simp only [prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem scaled_gap {n d w : ℕ}
    (h : w = 0 ∨ w = 2^(n-d) ∨ 5 * 2^(n-d) ≤ 4*w) :
    w = 0 ∨ 2^d * w = 2^n ∨ 5 * 2^n ≤ 4 * (2^d * w) := by
  by_cases hw : w = 0
  · exact Or.inl hw
  right
  rcases le_or_gt d n with hd|hd
  · have e : 2^d * 2^(n-d) = 2^n := by rw [← pow_add, Nat.add_sub_of_le hd]
    rcases h with hz|he|hl
    · contradiction
    · exact Or.inl (he.symm ▸ e)
    · right
      calc
        _ = 2^d * (5 * 2^(n-d)) := by rw [mul_left_comm, e]
        _ ≤ 2^d * (4*w) := Nat.mul_le_mul_left _ hl
        _ = _ := mul_left_comm _ _ _
  · have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) (show n+1 ≤ d from hd)
    rw [pow_succ] at h₁
    have h₂ : 2^d ≤ 2^d*w := Nat.le_mul_of_pos_right _ (by omega)
    omega

/-- Sharp support gap for Boolean-cube polynomials over an arbitrary field. -/
theorem DegreeLE.gap [DecidableEq K] (h : DegreeLE f d) :
    weight f = 0 ∨ 2^d * weight f = 2^Fintype.card ι ∨
      5 * 2^Fintype.card ι ≤ 4 * (2^d * weight f) := by
  apply scaled_gap
  rw [← weight_twist f]
  exact (degree_iff.mp h).gap

end Mettapedia.Combinatorics.WitnessRigidity
