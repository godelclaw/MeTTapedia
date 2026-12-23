import Mettapedia.Combinatorics.WitnessRigidity.ParityFaceSavings
import Mettapedia.Combinatorics.WitnessRigidity.ParityFaceParameters

/-!
# Universal average and worst-case costs on the uniform cube
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ParityFace
open Finset LocalCertificate.Cylinder
open scoped Classical
variable {I : Type*} {p f : (I → Bool) → Bool}
variable [Fintype I] [DecidableEq I] {d : ℕ}
variable {Q : (I → Bool) → Finset I} {s : Finset I} {k : ℕ}

def saved (Q : (I → Bool) → Finset I) := ∑ x, (Q x).card

theorem saved_bound (hp : Alternates p) (h : Extremal p f d) (hc : Faced f d)
    (hq : Record f Q) :
    saved Q ≤ 2 * ((errors p f).card * d) := by
  have he : ∑ x ∈ errors p f, (Q x).card ≤ (errors p f).card * d := by
    simpa using sum_le_sum (s := errors p f) (fun x _ => hq.bound hp h hc x)
  rw [saved,savings hp hq card card_empty,two_mul]
  exact Nat.add_le_add he he

theorem saved_eq (hp : Alternates p) (h : Extremal p f d) (hc : Faced f d)
    (hq : Record f Q) :
    saved Q = 2 * ((errors p f).card * d) ↔
      ∀ x ∈ errors p f, (Q x).card = d := by
  rw [saved,savings hp hq card card_empty,← two_mul,
    Nat.mul_right_inj (by decide : 2 ≠ 0)]
  have he := sum_eq_sum_iff_of_le (s := errors p f) (fun x _ => hq.bound hp h hc x)
  simpa only [sum_const,smul_eq_mul] using he

theorem full (hp : Alternates p) (h : Extremal p f d) (hc : Faced f d)
    (hd : d < Fintype.card I) (hq : Record f Q) :
    ∃ x, Q x = ∅ := by
  by_contra! hh
  have he := equal_savings hp hq (fun t => if t = ∅ then 0 else (1 : ℕ)) (by simp)
  have heq : (hits p f).card = (errors p f).card := by
    simpa only [ite_eq_right (hh _).ne_empty,sum_const,smul_eq_mul,mul_one] using he
  have ht := total (p := p) (f := f)
  rw [heq] at ht
  have hn : 0 < (errors p f).card := by
    have hh : 0 < 2 ^ Fintype.card I := by positivity
    omega
  have hv := (equality hp hc.many).mpr h
  rw [← ht,add_mul,mul_add,Nat.add_right_cancel_iff] at hv
  exact hd.ne (Nat.eq_of_mul_eq_mul_left hn hv)

theorem depth {O : Type*} {R : (I → Bool) → O → Prop}
    (hp : Alternates p) (h : Extremal p f d) (hc : Faced f d)
    (hd : d < Fintype.card I) (hr : Transfers R (Value f))
    {t : QueryTree I Bool O k} (ht : Solves R t) : Fintype.card I ≤ k := by
  obtain ⟨x,hx⟩ := full hp h hc hd (record_of_tree hr ht)
  have he := card_compl_add_card (t.trace x)
  change (t.trace x)ᶜ = ∅ at hx
  rw [hx,card_empty,zero_add] at he
  exact he.symm.trans_le (t.trace_bound x)

end Mettapedia.Combinatorics.WitnessRigidity.ParityFace
