import Mettapedia.Combinatorics.WitnessRigidity.ParityDetect
import Mettapedia.Combinatorics.WitnessRigidity.ParityInputs

/-!
# Products of requested parities cancel inexpensive tests

The union of the selected blocks contains a position absent from
each monomial. Flipping that position cancels the entire sum.
-/

open Finset Module
open scoped BigOperators
namespace Mettapedia.Combinatorics.WitnessRigidity.Concentration

open Observation

variable {B L : Type*} [Fintype B] [Fintype L] [DecidableEq B] [DecidableEq L]
  {d : ℕ} {f : (B → L → Bool) → F}

def flip (p : B × L) := translate (fun b j => decide ((b,j) = p))

omit [Fintype B] [Fintype L] in
theorem flip_twice (p : B × L) : Function.Involutive (flip p) :=
  translate_twice _

omit [Fintype B] [Fintype L] in
theorem flip_other (x : B → L → Bool) {p q : B × L} (h : q ≠ p) :
    flip p x q.1 q.2 = x q.1 q.2 := by simp [flip,translate,h]

omit [Fintype B] [Fintype L] in
theorem flip_here (x : B → L → Bool) (p : B × L) :
    spin F (flip p x p.1 p.2) = -spin F (x p.1 p.2) := by
  simp only [flip,translate,spin_xor]
  simp [spin]

omit [Fintype B] in
theorem parity_flip (p : B × L) (x : B → L → Bool) (b : B) :
    signedParity (flip p x b) = signedParity (x b) * (if b = p.1 then -1 else 1) := by
  by_cases h : b = p.1
  · subst b
    simp only [signedParity,flip,translate,spin_xor,prod_mul_distrib]
    rw [prod_eq_single_of_mem p.2 (mem_univ _) (f := fun i =>
      spin F (decide ((p.1,i) = p))) (by intro j _ hj; simp [Prod.ext_iff,hj,spin])]
    simp [spin]
  simp only [h,↓reduceIte,mul_one]
  exact prod_congr rfl fun j _ => congrArg (spin F) (flip_other x (q := (b,j))
    (fun e => h (congrArg Prod.fst e)))

omit [Fintype B] in
theorem jointly_flip {S : Finset B} {p : B × L} (h : p.1 ∈ S) (x : B → L → Bool) :
    (∏ b ∈ S, signedParity (flip p x b)) = -(∏ b ∈ S, signedParity (x b)) := by
  simp_rw [fun b => parity_flip p x b,prod_mul_distrib,prod_ite_eq']
  simp [h]

theorem parity_cancels {S : Finset B} (low : d < #S * Fintype.card L)
    (hf : f ∈ power (raw B L) d) :
    ∑ x, f x * (∏ b ∈ S, signedParity (x b)) = 0 := by
  classical
  let P (x : B → L → Bool) := ∏ b ∈ S, signedParity (x b)
  refine power_induction (P := fun g => ∑ x, g x * P x = 0) ?_ ?_ hf
  · refine ⟨by simp,?_,?_⟩
    · intro u v hu hv
      simp only [add_mul,sum_add_distrib,hu,hv,add_zero]
    intro c u hu
    simp only [mul_assoc,← mul_sum,hu,mul_zero]
  intro n hn u hu
  choose i hi using hu
  have sm : #(univ.image i) < #(S ×ˢ (univ : Finset L)) := by
    rw [card_product,card_univ]
    exact card_image_le.trans_lt (by rw [card_univ,Fintype.card_fin]; omega)
  obtain ⟨p,hp,miss⟩ := exists_mem_notMem_of_card_lt_card sm
  let g x := (∏ j, u j x) * P x
  have neg (x) : g (flip p x) = -g x := by
    have eq (j) : u j (flip p x) = u j x := by
      rw [← hi j]
      exact congrArg (spin F) (flip_other x (q := i j)
        (fun e => miss (mem_image.mpr ⟨j,mem_univ _,e⟩)))
    unfold g P
    simp_rw [eq,jointly_flip (mem_product.mp hp).1,mul_neg]
  have eq := Fintype.sum_equiv (flip_twice p).toPerm (fun x => -g x) g (fun x => (neg x).symm)
  rw [sum_neg_distrib] at eq
  exact (by decide : ∀ a : F, -a = a → a = 0) _ eq

end Mettapedia.Combinatorics.WitnessRigidity.Concentration
