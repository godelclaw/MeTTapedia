import Mettapedia.Combinatorics.WitnessRigidity.WitnessCutTickets

/-!
# A promise bound with explicit costs for sharing and branching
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


def cuts (a : Scheme Y I) (s : ℕ) := (scope a).card / (50*s+1)

def sharedBits (a : Scheme Y I) (s r : ℕ) :=
  min (Replication.reused a.uses).card (cuts a s * r)

omit [Fintype I] in
theorem Correct.fees (h : Correct p a ∅ (scope a) r (50*s)) :
    p.common.card ≤ sharedBits a s r ∧ p.tests.card ≤ cuts a s := by
  have hc : p.count ≤ cuts a s :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 50*s+1)).mpr
      (h.cost.trans (card_le_card h.inside))
  have hh : p.common ⊆ Replication.reused a.uses := by simpa [WitnessCut.copies] using h.copies
  exact ⟨le_min (card_le_card hh) (h.inputs.trans (Nat.mul_le_mul_right _ hc)),
    h.outputs.trans hc⟩

theorem sufficient_cost [Fintype K] (hg : Balanced G side paint s) (hs : 0 < s)
    (ht : Tracks R a ∅) (hn : Narrow r a ∅)
    (hc : ∀ x, Legal G x → ∃ k, Sufficient R (Allowed G) (F k) x)
    (hl : ∑ k, 2^(cuts a s * (F k).card) ≤ 2^n) :
    Fintype.card I ≤ expense * (sharedBits a s r + n) := by
  obtain ⟨p,hp,hu⟩ := divide (t := 50*s) (by omega) hn
    (U := scope a) ⟨Subset.rfl,subset_union_left⟩
  apply (Panel.messages hp hu hs ht).budget hg hc
  rw [pow_add]
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
  refine Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hp.fees.1) ?_
  refine le_trans (sum_le_sum ?_) hl
  intro k _
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hp.fees.2)

theorem promise_many [Fintype K] (hg : Balanced G side paint s) (hs : 0 < s)
    (ht : Tracks R a ∅) (hn : Narrow r a ∅)
    (hd : Separates (fun x => Success (R x) F) yes (Legal G) (Allowed G))
    (hv : ∀ x, Legal G x → ∃ k, Success (R x) F k)
    (hl : ∑ k : ↥(univ.filter yes), 2^(cuts a s * (F k.val).card) ≤ 2^n) :
    Fintype.card I ≤ expense * (sharedBits a s r + n) := by
  apply sufficient_cost (F := fun k : ↥(univ.filter yes) => F k.val) hg hs ht hn _ hl
  intro x hx
  obtain ⟨k,hk⟩ := hv x hx
  have hy := (hd _ _ hk).1 hx
  exact ⟨⟨k,mem_filter.mpr ⟨mem_univ _,hy⟩⟩,fun z he =>
    (hd z k ((success_congr he).mp hk)).2 hy⟩

theorem promise_column (hg : Balanced G side paint s) (hs : 0 < s)
    (ht : Tracks R a ∅) (hn : Narrow r a ∅)
    (hd : Separates (fun x => Success (R x) F) yes (Legal G) (Allowed G))
    (ha : ∀ x, R x d) (hu : ∀ x, Legal G x → Alone (R x) d) (hk : d ∈ F k) :
    Fintype.card I ≤ expense * (sharedBits a s r + cuts a s * ((F k).card-1)) := by
  apply sufficient_cost (F := fun _ : Unit => (F k).erase d) hg hs ht hn
  · intro x hx
    refine ⟨(),?_⟩
    intro z he
    have hh := (alone_success (hu x hx) F k).mpr hk
    refine (hd z k ?_).2 ((hd x k hh).1 hx)
    apply (success_congr (P := R x) (Q := R z) (F := F) (k := k) ?_).mp hh
    intro w hw
    by_cases h : w = d
    · subst w
      exact iff_of_true (ha _) (ha _)
    exact he w (mem_erase.mpr ⟨h,hw⟩)
  simp [card_erase_of_mem hk]

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
