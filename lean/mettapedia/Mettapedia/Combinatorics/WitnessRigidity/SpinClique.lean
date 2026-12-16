import Mettapedia.Combinatorics.WitnessRigidity.SpinStar

/-!
# The weight of a signed clique or a factored quadratic

A constant triangle product allows a single change of signs to
make the clique uniform. The corresponding quadratic is an affine
function of the square of a signed sum. For a vanishing contraction
the weight is half the weight of a signed sum.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Spin
open scoped symmDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {i j k : ι} {x : Finset ι}
variable {f g : Finset ι → F} {A B : ι → ι → F} {e : F} {S T : Finset ι}

theorem Clique.switching (c : Clique A (vertices A)) (big : 3 ≤ (vertices A).card)
    (symm : ∀ i j, A i j = A j i) :
    ∃ (e : F) (a : ι → F), e ≠ 0 ∧ active a = vertices A ∧
      ∀ i j, i ≠ j → A i j = e * a i * a j := by
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (vertices A).card by omega)
  have edge {i j} (hi : i ∈ vertices A) (hj : j ∈ vertices A) (ne : i ≠ j) := c.edge big hi hj ne
  obtain ⟨e,he,t⟩ := c
  let a := fun i => if i = r then e else A r i
  have act : active a = vertices A := by
    ext i
    simp only [active,mem_filter,mem_univ,true_and]
    by_cases h : i = r
    · simp [a,h,hr,he]
    simp only [a,ite_eq_right h]
    exact ⟨fun ne => mem_vertices.mpr ⟨r,by rwa [symm]⟩,fun hi => edge hr hi (Ne.symm h)⟩
  refine ⟨e,a,he,act,?_⟩
  intro i j ij
  by_cases ir : i = r
  · subst i
    simp [a,Ne.symm ij,sq he]
  by_cases jr : j = r
  · subst j
    rw [symm i r,mul_right_comm]
    simp [a,ir,sq he]
  by_cases hi : i ∈ vertices A
  · by_cases hj : j ∈ vertices A
    · have h := t r hr i hi j hj (Ne.symm ir) ij (Ne.symm jr)
      simp only [a,ite_eq_right ir,ite_eq_right jr]
      have h₁ := sq (edge hr hi (Ne.symm ir))
      have h₂ := sq (edge hr hj (Ne.symm jr))
      rw [← h]
      calc
        _ = A i j * ((A r i * A r i) * (A r j * A r j)) := by rw [h₁,h₂,one_mul,mul_one]
        _ = _ := by ring
    have hz : ∀ k, A j k = 0 := by simpa [mem_vertices] using hj
    simp [a,jr,symm i j,symm r j,hz]
  have hz : ∀ k, A i k = 0 := by simpa [mem_vertices] using hi
  simp [a,ir,symm r i,hz]

omit [Fintype ι] in
theorem turn_constant (h : ∀ i x, f x - f (turn i x) = g x - g (turn i x)) :
    ∃ c : F, ∀ x, f x = c + g x := by
  refine ⟨f ∅ - g ∅,?_⟩
  intro x
  induction x using Finset.induction_on with
  | empty => rw [sub_add_cancel]
  | @insert i x hi ih =>
    have u : turn i x = insert i x := by
      ext k
      simp only [turn,mem_symmDiff,mem_singleton,mem_insert]
      by_cases hk : k = i <;> simp [hk,hi]
    have e := h i x
    rw [u,ih] at e
    linear_combination -e

theorem Quadratic.square (q : Quadratic f A) {a : ι → F}
    (h : ∀ i j, i ≠ j → A i j = e * a i * a j) :
    ∃ c : F, ∀ x, f x = c + e * (linear a x * linear a x) := by
  apply turn_constant
  intro i x
  have row : linear (A i) x = e * a i * linear a x - e * a i * spin i x * a i := by
    rw [eq_sub_iff_add_eq,linear,linear,mul_sum]
    rw [add_comm,← eq_sub_iff_add_eq,← sum_sub_distrib,sum_eq_single i]
    · rw [q.diag]; ring
    · intro j _ ne
      rw [h i j (Ne.symm ne)]
      ring
    · simp
  rw [q.diff,row,linear_turn]
  linear_combination e * spin i x * a i * twice (linear a x)

theorem Quadratic.clique_formula (q : Quadratic f A) (c : Clique A (vertices A))
    (big : 7 ≤ (vertices A).card) (lf : Light f) :
    ∃ (e : F) (a : ι → F), e ≠ 0 ∧ active a = vertices A ∧
      ∀ x, f x = e * (linear a x * linear a x - 1) := by
  obtain ⟨e,a,he,act,h⟩ := c.switching (by omega) q.symm
  obtain ⟨v,hv⟩ := q.square h
  have eq : v + e = 0 := by
    by_contra hn
    have sub : weight (linear a) ≤ weight f := by
      apply card_le_card
      intro x hx
      obtain ⟨hx,ne⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hx,by rwa [hv,sq ne,mul_one]⟩
    have := (linear_interval (a := a) (by rw [act]; omega)).1
    unfold Light at lf
    omega
  refine ⟨e,a,he,act,fun x => ?_⟩
  rw [hv,eq_neg_of_add_eq_zero_left eq]
  ring

theorem Quadratic.clique_interval (q : Quadratic f A) (c : Clique A (vertices A))
    (big : 7 ≤ (vertices A).card) (lf : Light f) :
    2^Fintype.card ι < 4 * weight f ∧ 8 * weight f < 3 * 2^Fintype.card ι := by
  obtain ⟨e,a,he,act,h⟩ := q.clique_formula c big lf
  have val (x) : present (f x) + present (linear a x) = 1 := by
    rw [h]
    by_cases hx : linear a x = 0
    · simp [hx,present,he]
    · rw [sq hx,sub_self,mul_zero,present_zero,present_ne hx,zero_add]
  have b := sum_congr (s₁ := univ) rfl (fun x _ => val x)
  rw [sum_add_distrib,present_sum,present_sum,sum_const_nat (m := 1) (fun _ _ => rfl),
    card_univ,Fintype.card_finset,mul_one] at b
  have := linear_interval (a := a) (by rw [act]; omega)
  omega

def Factored (f : Finset ι → F) (A : ι → ι → F) : Prop :=
  ∃ i ∈ vertices A, ∃ j ∈ vertices A, i ≠ j ∧
    ∃ e : F, e ≠ 0 ∧ weight (contract f A i j e) = 0

theorem Factored.star (h : Factored f A) (q : Quadratic f A) :
    ∃ i j, Star A i j := by
  obtain ⟨i,hi,j,hj,ne,e,he,h⟩ := h
  exact ⟨i,j,q.star hi hj ne he h⟩

theorem Factored.formula (h : Factored f A) (q : Quadratic f A) :
    ∃ i j e, Star A i j ∧ e ≠ (0:F) ∧
      (∀ x, f x = (e * spin j x - spin i x) * linear (A i) x) ∧
      2 * weight f = weight (linear (A i)) := by
  obtain ⟨i,hi,j,hj,ne,e,he,h⟩ := h
  have zero (x) : contract f A i j e x = 0 := by
    by_contra hn
    have := weight_pos.mpr (show ∃ x, contract f A i j e x ≠ 0 from ⟨x,hn⟩)
    omega
  have eq (x) : f x = (e * spin j x - spin i x) * linear (A i) x := by
    have hz := zero x
    unfold contract at hz
    rw [eq_neg_of_add_eq_zero_left hz]
    ring
  refine ⟨i,j,e,q.star hi hj ne he h,he,eq,?_⟩
  have u := q.split he i j
  rw [h,zero_add] at u
  rw [← u]
  unfold weight
  congr 1
  apply filter_congr
  intro x _
  have hx : contract f A i j (-e) x = 2 * e * spin j x * linear (A i) x := by
    rw [contract,eq]
    ring
  rw [hx]
  simp [he,show (2:F) ≠ 0 by decide]

theorem Factored.interval (h : Factored f A) (q : Quadratic f A)
    (big : 7 ≤ (vertices A).card) :
    2^Fintype.card ι < 4 * weight f ∧ 8 * weight f < 3 * 2^Fintype.card ι := by
  obtain ⟨i,j,e,s,_,_,w⟩ := h.formula q
  have := linear_interval (s.many big)
  omega

end Spin
end Mettapedia.Combinatorics.WitnessRigidity
