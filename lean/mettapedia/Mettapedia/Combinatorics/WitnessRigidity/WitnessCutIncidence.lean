import Mettapedia.Combinatorics.WitnessRigidity.WitnessCutPromiseBound

/-!
# Incidence bounds for overlapping families of sufficient observations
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


variable {S T : Finset (Bits Y)} {l h m : ℕ} {A : Bits I → Prop}

theorem mem_seeds {u : Word I} :
    u ∈ seeds G side A ↔ A (draw G side u) := by simp [seeds]

theorem sufficient_mass (hg : Balanced G side paint s) (hs : 0 < s)
    (ht : Tracks R a ∅) (hn : Narrow r a ∅) (hl : expense*n < Fintype.card I)
    (ha : ∀ x, Legal G x → A x → Sufficient R (Allowed G) S x) :
    2^n * (seeds G side A).card ≤
    2^(sharedBits a s r + cuts a s * S.card) * Fintype.card (Word I) := by
  obtain ⟨p,hp,hu⟩ := divide (t := 50*s) (by omega) hn
    (U := scope a) ⟨Subset.rfl,subset_union_left⟩
  let f := Panel.messages hp hu hs ht
  let U := fun _ : Unit => S
  have he := f.mass (F := U) hg hl id
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (he.trans ?_)
  · intro u hu
    exact mem_seeds.mpr ⟨f.issue U () (draw G side u),
      Messages.issued (ha _ (legal_draw hg.sym hg.across _) (mem_filter.mp hu).2)⟩
  apply Nat.mul_le_mul_right
  simp [U,Ticket,Fintype.card_sigma,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add hp.fees.1 (Nat.mul_le_mul_right _ hp.fees.2))

/-- Each observation set may earn a different amount on the same input.
Overlaps count with their full multiplicity. -/
theorem incidence [Fintype K] (hg : Balanced G side paint s) (hs : 0 < s)
    (ht : Tracks R a ∅) (hn : Narrow r a ∅) (hl : expense*n < Fintype.card I)
    (E : K → Bits I → Prop) (b : K → ℕ)
    (ha : ∀ k x, Legal G x → E k x → Sufficient R (Allowed G) (F k) x) :
    2^n * (∑ u : Word I, ∑ k, if E k (draw G side u) then b k else 0) ≤
    (∑ k, b k * 2^(cuts a s * (F k).card)) *
      (2^sharedBits a s r * Fintype.card (Word I)) := by
  rw [sum_comm,mul_sum,sum_mul]
  refine sum_le_sum fun k _ => ?_
  rw [← sum_filter,sum_const,smul_eq_mul]
  have he := sufficient_mass hg hs ht hn hl (ha k)
  rw [pow_add] at he
  calc
    _ = b k * (2^n * (seeds G side (E k)).card) := by unfold seeds;ring
    _ ≤ _ := (Nat.mul_le_mul_left _ he).trans_eq (by ring)

theorem density [Fintype K] (hg : Balanced G side paint s) (hs : 0 < s)
    (ht : Tracks R a ∅) (hn : Narrow r a ∅) (hl : expense*n < Fintype.card I)
    (E : K → Bits I → Prop) (b : K → ℕ)
    (ha : ∀ k x, Legal G x → E k x → Sufficient R (Allowed G) (F k) x)
    (hc : 0 < m)
    (hb : ∑ k, b k * 2^(cuts a s * (F k).card) ≤ m * 2^l)
    (hv : ∀ x, Legal G x → A x → m ≤ ∑ k, if E k x then b k else 0) :
    2^n * (seeds G side A).card ≤
    2^(sharedBits a s r + l) * Fintype.card (Word I) := by
  have he : (seeds G side A).card * m ≤
      ∑ u : Word I, ∑ k, if E k (draw G side u) then b k else 0 := by
    rw [← smul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset (subset_univ (seeds G side A)))
    exact sum_le_sum fun u hu => hv _ (legal_draw hg.sym hg.across _) (mem_filter.mp hu).2
  apply Nat.le_of_mul_le_mul_left _ hc
  rw [pow_add]
  calc
    _ = 2^n * ((seeds G side A).card * m) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ he).trans (incidence hg hs ht hn hl E b ha)
    _ ≤ _ := (Nat.mul_le_mul_right _ hb).trans_eq (by ring)

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
