import Mettapedia.Combinatorics.WitnessRigidity.ProbePrice

/-!
# Ternary quadratic indicators cannot miss half by one

On two parallel slices the equality test is quadratic because
their difference is affine. The two possible types of agreement
are also individually detected by quadratic tests.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LocalMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x z S T : Finset ι} {i : ι} {k m n : ℕ}
variable {D : Finset ι} {a b : ℕ}
variable {r : ℕ}
variable {B : ℕ}

open Spin

def tally (S : Finset ι) (f : Finset ι → F) := ∑ x ∈ S.powerset, present (f x)

omit [Fintype ι] [DecidableEq ι] in
theorem tally_eq (S : Finset ι) (f : Finset ι → F) :
    tally S f = (S.powerset.filter fun x => f x ≠ 0).card :=
  (card_filter (fun x => f x ≠ 0) S.powerset).symm

theorem tally_min (c : Cost f k) (S : Finset ι) :
    tally S f = 0 ∨ 2^(S.card-k) ≤ tally S f := by
  let v (x : Finset ι) : F := if x ⊆ S then (-1:F)^x.card else 0
  have t : weight (fun x => v x * f x) = tally S f := by
    rw [tally_eq,weight]
    congr 1
    ext x
    by_cases h : x ⊆ S <;> simp [v,h]
  rw [← t]
  exact (Nat.eq_zero_or_pos _).imp_right ((c v S.card (parity_on F S)).minimum)

def both_zero (a b : F) := (1 - (a-b)*(a-b)) + (1-a-b)
def both_one (a b : F) := (1 - (a-b)*(a-b)) - (1-a-b)

theorem agree_charge (a b : F) (p : a = 0 ∨ a = 1) (q : b = 0 ∨ b = 1) :
    present (both_zero a b) + present (both_one a b) + present (a-b) = 1 ∧
    present a + present b + present (both_zero a b) = 1 + present (both_one a b) := by
  rcases p with rfl|rfl <;> rcases q with rfl|rfl <;> decide

theorem agree_cost (p : Cost f 2) (q : Cost g 2) (d : Cost (f-g) 1) :
    Cost (fun x => both_zero (f x) (g x)) 2 ∧ Cost (fun x => both_one (f x) (g x)) 2 := by
  have one := (Cost.constant (ι := ι) (1:F)).mono (by decide : 0 ≤ 2)
  have a := one.sub (d.mul d)
  have b := (one.sub p).sub q
  exact ⟨a.add b,a.sub b⟩

theorem agree_gap (big : 3 ≤ S.card) (p : Cost f 2) (q : Cost g 2) (d : Cost (f-g) 1)
    (u : ∀ x ⊆ S, f x = 0 ∨ f x = 1) (v : ∀ x ⊆ S, g x = 0 ∨ g x = 1) :
    ¬ (tally S f + tally S g + 1 = 2^S.card ∨ tally S f + tally S g = 2^S.card + 1) := by
  have e (x) (hx : x ∈ S.powerset) := agree_charge (f x) (g x)
    (u x (mem_powerset.mp hx)) (v x (mem_powerset.mp hx))
  have a := sum_congr (s₁ := S.powerset) rfl (fun x hx => (e x hx).1)
  have b := sum_congr (s₁ := S.powerset) rfl (fun x hx => (e x hx).2)
  simp only [sum_add_distrib,sum_const_nat (m := 1) (fun _ _ => rfl),card_powerset,mul_one] at a b
  have h := tally_min (agree_cost p q d).1 S
  have j := tally_min (agree_cost p q d).2 S
  have l := tally_min d S
  have pow : 2^S.card = 4 * 2^(S.card-2) := by
    rw [← show 2^2 = 4 by decide,← pow_add, Nat.add_sub_of_le (by omega : 2 ≤ S.card)]
  have pow' : 2^(S.card-1) = 2 * 2^(S.card-2) := by
    rw [← pow_succ',show S.card-2+1 = S.card-1 by omega]
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ S.card-2)
  unfold tally at *
  simp only [Pi.sub_apply] at l
  dsimp only at h j
  rcases h with t|t <;> rcases j with r|r <;> rcases l with o|o <;> omega

theorem projected_balance (h : Vanishes f (S.card-2)) (big : 4 ≤ S.card)
    (u : ∀ x ⊆ S, projected f S x = 0 ∨ projected f S x = 1) :
    ¬ (tally S (projected f S) + 1 = 2^(S.card-1) ∨
      tally S (projected f S) = 2^(S.card-1) + 1) := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
  let Y := S.erase i
  have n : i ∉ Y := notMem_erase i _
  have ins : insert i Y = S := insert_erase hi
  have sz : Y.card = S.card - 1 := card_erase_of_mem hi
  let a := projected f S
  let b := projected f Y
  have ca : Cost a 2 := (h.projected_cost S).mono (by omega)
  have cb : Cost b 1 := (h.projected_cost Y).mono (by omega)
  have d : Cost (a - (a-b)) 1 := by rw [sub_sub_cancel]; exact cb
  have e (x) (hx : x ⊆ Y) : (a-b) x = a (insert i x) := by
    have ni := notMem_mono hx n
    have s : x ⊆ S := hx.trans (erase_subset ..)
    have t : insert i x ⊆ S := insert_subset_iff.mpr ⟨hi,s⟩
    change projected f S x - projected f Y x = projected f S (insert i x)
    simp only [projected,inter_eq_left.mpr s,inter_eq_left.mpr hx,inter_eq_left.mpr t]
    change signed f S x - signed f (S.erase i) x = signed f S (insert i x)
    rw [signed_insert f ni]
  have z := agree_gap (S := Y) (by omega) ca (ca.sub (cb.mono (by decide : 1 ≤ 2))) d
    (fun x hx => u x (hx.trans (erase_subset ..))) (by
      intro x hx
      have t := u (insert i x) (insert_subset_iff.mpr ⟨hi,hx.trans (erase_subset ..)⟩)
      change (a-b) x = 0 ∨ (a-b) x = 1
      rwa [e x hx])
  have sum : tally S a = tally Y a + tally Y (a-b) := by
    unfold tally
    rw [← ins,sum_powerset_insert n]
    congr 1
    apply sum_congr rfl
    intro x hx
    rw [e x (mem_powerset.mp hx)]
  change ¬ (tally S a + 1 = _ ∨ tally S a = _)
  rw [sum,← sz]
  exact z

theorem one_exception (h : Cost f 2) (big : 5 ≤ S.card) (z : Finset ι)
    (all : ∀ x ⊆ S, x ≠ z → f x = 0 ∨ f x = 1) :
    ∀ x ⊆ S, f x = 0 ∨ f x = 1 := by
  let g (x) := f x * f x - f x
  have c : Cost g 4 := (h.mul h).sub (h.mono (by decide : 2 ≤ 4))
  have sub : (S.powerset.filter fun x => g x ≠ 0) ⊆ {z} := by
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    rw [mem_singleton]
    by_contra n
    rcases all x (mem_powerset.mp a) n with t|t <;> exact b (by simp [g,t])
  have w := tally_min c S
  rw [tally_eq] at w
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ S.card-4)
  have s := card_le_card sub
  rw [card_singleton] at s
  intro x hx
  have e : g x = 0 := by
    by_contra n
    have := card_pos.mpr (show (S.powerset.filter fun x => g x ≠ 0).Nonempty from
      ⟨x,mem_filter.mpr ⟨mem_powerset.mpr hx,n⟩⟩)
    omega
  exact (show ∀ t : F, t*t - t = 0 → t = 0 ∨ t = 1 by decide) _ e

end LocalMoments

end Mettapedia.Combinatorics.WitnessRigidity
