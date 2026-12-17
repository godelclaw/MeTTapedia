import Mettapedia.Combinatorics.WitnessRigidity.ParityCancel
import Mettapedia.Combinatorics.WitnessRigidity.AccessLocal

/-!
# Polynomial closure of agreement sets

If every nontrivial product of targets cancels sufficiently cheap
tests, then multiplying by the simultaneous agreement indicator
preserves low moments up to a common factor. Only the predictions
need a degree bound. On a cube the resulting agreement set determines
all polynomials up to half the available slack.
-/

open Finset Module
open scoped BigOperators
namespace Mettapedia.Combinatorics.WitnessRigidity.Concentration

open Observation

variable {X I B L : Type*} [Fintype X] {V : Set (X → F)} {d e r : ℕ}

theorem preserved {p q : I → X → F} {S : Finset I}
    (low : ∀ i ∈ S, q i ∈ power V r)
    (cancel : ∀ T ⊆ S, T.Nonempty → ∀ g ∈ power V (e + #T*r),
      ∑ x, g x * ∏ i ∈ T, p i x = 0)
    {f : X → F} (deg : f ∈ power V e) :
    ∑ x, f x * ∏ i ∈ S, (1 + q i x * p i x) = ∑ x, f x := by
  classical
  simp_rw [prod_one_add,mul_sum,prod_mul_distrib]
  rw [sum_comm,sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
  · simp
  intro T ht ne
  simp_rw [← mul_assoc]
  have h := product T q (fun _ => r) (fun i hi => low i (mem_powerset.mp ht hi))
  rw [sum_const,smul_eq_mul] at h
  exact cancel T (mem_powerset.mp ht) (nonempty_iff_ne_empty.mpr ne) _ (multiply deg h)

variable [Fintype B] [Fintype L] [DecidableEq B] [DecidableEq L]
  {g : B → (B → L → Bool) → F} {S : Finset B}

def agrees (S : Finset B) (g : B → (B → L → Bool) → F) (x : B → L → Bool) :=
  ∀ b ∈ S, signedParity (x b) = g b x

omit [Fintype B] [DecidableEq B] [DecidableEq L] in
theorem parity_unit (x : L → Bool) : signedParity x * signedParity x = 1 := by
  unfold signedParity
  rw [← prod_mul_distrib]
  simp

theorem parity_preserved (size : e+r < Fintype.card L) (low : ∀ b ∈ S, g b ∈ power (raw B L) r)
    {f : (B → L → Bool) → F} (deg : f ∈ power (raw B L) e) :
    ∑ x, f x * ∏ b ∈ S, (1 + g b x * signedParity (x b)) = ∑ x, f x := by
  refine preserved (q := g) (f := f) (S := S) (e := e) (V := raw B L) (r := r)
    (p := fun b x => signedParity (x b)) low ?_ deg
  intro T _ h f hf
  apply parity_cancels _ hf
  have pos := card_pos.mpr h
  have lt := Nat.mul_lt_mul_of_pos_left size pos
  rw [Nat.mul_add] at lt
  exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ pos) _) lt

theorem agreement_complete (size : d+d+r < Fintype.card L)
    (low : ∀ b ∈ S, g b ∈ power (raw B L) r)
    (signs : ∀ b ∈ S, ∀ x, g b x * g b x = 1) :
    Access.Complete (raw B L) d {x | agrees S g x} := by
  classical
  intro x f hf hz
  have eq : f = 0 := by
    refine detect hf fun u hu => ?_
    rw [← parity_preserved size low (multiply hf hu)]
    apply sum_eq_zero
    intro y _
    by_cases h : agrees S g y
    · simp [hz y h]
    unfold agrees at h
    push Not at h
    obtain ⟨b,hb,ne⟩ := h
    have e : 1 + g b y * signedParity (y b) = 0 :=
      (by decide : ∀ a c : F, a*a = 1 → c*c = 1 → c ≠ a → 1 + a*c = 0)
        _ _ (signs b hb y) (parity_unit _) ne
    rw [prod_eq_zero hb e,mul_zero]
  rw [eq]; rfl

omit [Fintype X] in
theorem agreement_transfers (size : d+d+r < Fintype.card L)
    (low : ∀ b ∈ S, g b ∈ power (raw B L) r)
    (signs : ∀ b ∈ S, ∀ x, g b x * g b x = 1)
    {u : (B → L → Bool) → X} (locality : Access.Local (raw B L) d u) (x : B → L → Bool) :
    ∃ y, agrees S g y ∧ u y = u x :=
  (agreement_complete size low signs).realize locality le_rfl x

end Mettapedia.Combinatorics.WitnessRigidity.Concentration
