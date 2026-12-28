import Mettapedia.Combinatorics.WitnessRigidity.PrivatePairs
import Mettapedia.Combinatorics.WitnessRigidity.PrivateEvent

/-!
# An alphabet bound for paired free coordinates
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrivateFaces
open Finset CrossRead RereadGap
open scoped Classical

noncomputable section

variable {A : Type*} [Fintype A] {H : Finset (Finset A)} {S : Finset A}
variable {r : A → A} {p : A → Bool} {t : ℕ}

omit [Fintype A] in
theorem pair_even (hr : Function.Involutive r) (hp : ∀ i, p i ≠ p (r i))
    (hs : ∀ i ∈ S, r i ∈ S) : S.card = 2 * (heads p S).card :=
  (congrArg card (paired_heads hr hp hs)).symm.trans
    (paired_count hr hp (fun _ hi => (mem_filter.mp hi).2))

theorem pair_alphabet {L : Type*} [Fintype L] [Nonempty L] (b : A → L)
    (hr : Function.Involutive r) (hp : ∀ i, p i ≠ p (r i))
    {n E k : ℕ} (he : 0 < E) (hn : Fintype.card A ≤ 100 * n)
    (hs : ∀ S ∈ H, ∀ i ∈ S, r i ∈ S) (hg : ∀ S ∈ H, n/E < S.card)
    (hq : 800*E ≤ Fintype.card L ^ 2) (hk : k ≤ 2^(n/E/2)) :
    k * (basis H b).card < Fintype.card L ^ Fintype.card A := by
  let u := n/E/2 + 1
  have hh (S) (h : S ∈ H) : 2*u ≤ S.card := by
    have := pair_even hr hp (hs S h)
    have := hg S h
    unfold u
    omega
  apply event_threshold b (fun S h => pair_subset hr hp (hs S h) (hh S h))
    (fun _ h => pair_size hr hp h)
  have he' : (heads p univ).card ≤ 2*(50*E)*u := by
    have hh' : Fintype.card A = 2 * (heads p univ).card := by
      simpa only [card_univ] using pair_even hr hp (S := univ) (fun _ _ => mem_univ _)
    have hu : n < (2*u)*E := (Nat.div_lt_iff_lt_mul he).mp (by unfold u; omega)
    rw [show 2*(50*E)*u = 50*((2*u)*E) by ring]
    omega
  have hw : (heads p univ).card.choose u ≤ (8*(50*E))^u := by
    rw [← Fintype.card_coe]
    apply choose_cost (by positivity)
    rwa [Fintype.card_coe]
  have hl : k < 2^u := hk.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  calc
    _ ≤ k * (8*(50*E))^u := Nat.mul_le_mul_left _ ((pair_count _ _ _).trans hw)
    _ < 2^u * (8*(50*E))^u := Nat.mul_lt_mul_of_pos_right hl (by positivity)
    _ = (800*E)^u := by rw [← mul_pow];ring
    _ ≤ _ := (Nat.pow_le_pow_left hq u).trans_eq (pow_mul _ _ _).symm

end

end Mettapedia.Combinatorics.WitnessRigidity.PrivateFaces
