import Mettapedia.Combinatorics.WitnessRigidity.WitnessCutPromise

/-!
# Linear obstruction for small isolating filters with a gap
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
open Finset CrossRead ProbeProjection Isolation SkipLaw SkipEdge SkipTrace SkipSparse SkipLoad PrefixFormula PrefixFormula.Form ProbeProjection.Rows FiniteCoupling RereadGap
open scoped Classical

noncomputable section

variable {I Y K : Type*} {U B Z : Finset I} {x z : Bits I} {a b : Scheme Y I}
variable {r t s n : ℕ}

variable {p q : Panel I Y} {y : Finset I → Bits I} {w : Bits Y}

variable {C : Type*} [Fintype I] {G : I → I → Prop} {side : I → Bool}
variable {paint : I × I → C} {R : Bits I → Bits Y → Prop}
variable {F : K → Finset (Bits Y)} {d : Bits Y} {yes : K → Prop} {k : K}


theorem cuts_budget [Nonempty I] {w : ℕ}
    (h : Fintype.card I ≤ expense * (sharedBits a s r + cuts a s * w)) :
    50*s+1 ≤ expense * (r + w) := by
  have hc : cuts a s * (50*s+1) ≤ Fintype.card I :=
    (Nat.div_mul_le_self _ _).trans (card_le_univ _)
  have he : Fintype.card I ≤ cuts a s * (expense * (r + w)) := by
    refine le_trans h ?_
    rw [mul_left_comm, mul_add (cuts a s)]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (min_le_right _ _) _)
  have hp : 0 < cuts a s := Nat.pos_of_mul_pos_right (Fintype.card_pos.trans_le he)
  exact Nat.le_of_mul_le_mul_left (hc.trans he) hp

theorem linear_promise [Nonempty I] (hg : Balanced G side paint s) (hs : 0 < s)
    (ht : Tracks R a ∅) (hn : Narrow r a ∅)
    (hd : Separates (fun x => Success (R x) F) yes (Legal G) (Allowed G))
    (ha : ∀ x, R x d) (hu : ∀ x, Legal G x → Alone (R x) d) (hk : d ∈ F k) :
    50*s+1 ≤ expense * (r + ((F k).card-1)) :=
  cuts_budget (promise_column hg hs ht hn hd ha hu hk)

/-- Only small successful columns need to cover the positive side.
The decoder may be completely arbitrary in the promise gap. -/
theorem subfamily [Fintype K] {l : ℕ} (hg : Balanced G side paint s) (hs : 0 < s)
    (ht : Tracks R a ∅) (hn : Narrow r a ∅)
    (hd : ∀ x z k, Legal G x → Success (R x) F k → Success (R z) F k → Allowed G z)
    (hv : ∀ x, Legal G x → ∃ k, Success (R x) F k)
    (hf : ∀ k, (F k).card ≤ n) (hl : Fintype.card K ≤ 2^l) :
    Fintype.card I ≤ expense * (sharedBits a s r + (l + cuts a s * n)) := by
  apply sufficient_cost (F := F) hg hs ht hn
  · intro x hx
    obtain ⟨k,hk⟩ := hv x hx
    exact ⟨k,fun z he => hd x z k hx hk ((success_congr he).mp hk)⟩
  refine le_trans (sum_le_sum (fun k (_ : k ∈ univ) =>
    Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left (cuts a s) (hf k)))) ?_
  rw [sum_const,card_univ,smul_eq_mul,pow_add]
  exact Nat.mul_le_mul_right _ hl

theorem subfamily_linear [Fintype K] [Nonempty I] {l : ℕ}
    (hg : Balanced G side paint s) (hs : 0 < s)
    (ht : Tracks R a ∅) (hn : Narrow r a ∅)
    (hd : ∀ x z k, Legal G x → Success (R x) F k → Success (R z) F k → Allowed G z)
    (hv : ∀ x, Legal G x → ∃ k, Success (R x) F k)
    (hf : ∀ k, (F k).card ≤ n) (hl : Fintype.card K ≤ 2^l)
    (hb : expense*l < Fintype.card I) :
    50*s+1 ≤ expense * (r + (l+n)) := by
  have he := subfamily hg hs ht hn hd hv hf hl
  have hx : 0 < cuts a s := by
    by_contra! h
    simp [sharedBits,Nat.eq_zero_of_le_zero h] at he
    omega
  apply cuts_budget (a := a)
  refine he.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left ?_ _))
  rw [mul_add]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hx) _

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
