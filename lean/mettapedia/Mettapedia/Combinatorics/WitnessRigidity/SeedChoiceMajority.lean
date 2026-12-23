import Mettapedia.Combinatorics.WitnessRigidity.SeedChoiceFamily

/-!
# A strict majority of fast choices on every input
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.SeedChoice
open Finset ParityFace Disclosure Disclosure.Strategy
open scoped Classical
variable {I W J : Type*} {f : (I → Bool) → Bool} {p : W → Strategy I Bool}
variable [Fintype W] {a b : ℕ}
def budget (h : ℕ) := 2 * largest h / 2^h

theorem overrun (p : W → Strategy I Bool) (x : I → Bool) (r : ℕ) :
    (Fintype.card W - count (fun w => limit r (p w)) x) * (r+1) ≤ total p x := by
  let fast := fun w => works (fun a => limit r (p a)) x w
  have he : Fintype.card W - count (fun w => limit r (p w)) x =
      (univ.filter (fun w => ¬fast w)).card := by
    have hh := card_filter_add_card_filter_not (s := univ) fast
    rw [card_univ] at hh
    change Fintype.card W - (univ.filter fast).card = _
    omega
  rw [he]
  have h (a : W) (ha : a ∈ univ.filter (fun w => ¬fast w)) : r+1 ≤ paid (p a) x := by
    have hn := (mem_filter.mp ha).2
    exact Nat.lt_of_not_ge (fun hh => hn ((check p r x a).2.mpr hh))
  have hh := sum_le_sum h
  rw [sum_const,smul_eq_mul] at hh
  exact hh.trans (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)

theorem majority (h : ℕ) (hw : Fintype.card W = 2^h)
    (hp : Profile f p (totals h).1 (totals h).2) (x : I → Bool) :
    2^h < 2 * count (fun a => limit (budget h) (p a)) x := by
  have hh := (overrun p x (budget h)).trans (uniform hp x)
  rw [hw] at hh
  have hu : 2 * largest h < (budget h + 1) * 2^h :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  have hc := (Nat.mul_le_mul_left 2 hh).trans_lt hu
  rw [← mul_assoc,mul_comm (budget h + 1)] at hc
  have he := Nat.lt_of_mul_lt_mul_right hc
  omega

theorem dense (h : ℕ) (hw : Fintype.card W = 2^h)
    (hp : Profile f p (totals h).1 (totals h).2) :
    Dense (fun a => limit (budget h) (p a)) (2^h / 2 + 1) := by
  intro x
  have hh := majority h hw hp x
  omega

end Mettapedia.Combinatorics.WitnessRigidity.SeedChoice
