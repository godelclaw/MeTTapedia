import Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingCost

/-!
# Small certificates and covers at the three-eighths conflict allowance
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
open Finset Real Concentration ReadProduct CrossRead SkipLaw SkipTrace SkipSparse SkipLoad
open scoped Classical BigOperators

noncomputable section

variable {I J C : Type*} [Fintype I] {G : I → I → Prop} {side : I → Bool}
variable {s n l : ℕ} {S T : Finset I} {i j : I} {paint : I × I → C}

variable [Fintype J] {owner : I → J}
variable {E : Finset (Word I)}

def Stable (G : I → I → Prop) (s : ℕ) (A : Bits I → Prop) (owner : I → J) :=
  (∀ j, (ConflictHybrid.part owner univ j).card ≤ 100*s) ∧
  ∀ y : J → Bits I, (∀ j, Legal G (y j)) → (∀ j, A (y j)) →
    Allowed G (ConflictHybrid.assemble owner y)

def seeds (G : I → I → Prop) (side : I → Bool) (A : Bits I → Prop) :=
  univ.filter (fun x : Word I => A (draw G side x))

structure Balanced (G : I → I → Prop) (side : I → Bool)
    (paint : I × I → C) (s : ℕ) : Prop extends Host G side paint s where
  full : PercentRead.Rich G
  sides : 2*(right side).card = Fintype.card I

theorem Stable.small {A : Bits I → Prop} (hg : Balanced G side paint s)
    (h : Stable G s A owner) (hl : expense * l < Fintype.card I) :
    2^l * (seeds G side A).card < Fintype.card (Word I) := by
  by_contra! hbig
  have he : (seeds G side A).Nonempty := by
    apply card_pos.mp
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,mul_zero] at hbig
    exact Fintype.card_pos.not_ge hbig
  refine hl.not_ge (record_cost hg.toHost hg.full hg.sides h.1 he hbig ?_)
  intro v hv
  exact h.2 _ (fun j => legal_draw hg.sym hg.across _) (fun j => (mem_filter.mp (hv j)).2)

variable {L : Type*} [Fintype L] {A : L → Bits I → Prop}

theorem union_bound (hg : Balanced G side paint s) (hl : expense * l < Fintype.card I)
    (hc : ∀ q, ∃ owner : I → J, Stable G s (A q) owner) :
    2^l * (seeds G side (fun x => ∃ q, A q x)).card ≤
      Fintype.card L * Fintype.card (Word I) := by
  have he : seeds G side (fun x => ∃ q, A q x) =
      univ.biUnion (fun q => seeds G side (A q)) := by ext x;simp [seeds]
  rw [he]
  refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
  rw [mul_sum]
  have hh (q) (_ : q ∈ univ) :
      2^l * (seeds G side (A q)).card ≤ Fintype.card (Word I) := by
    obtain ⟨_,h⟩ := hc q
    exact (h.small hg hl).le
  exact (sum_le_sum hh).trans_eq (by simp)

theorem cover (hg : Balanced G side paint s)
    (ha : ∀ x, Legal G x → ∃ q, A q x)
    (hc : ∀ q, ∃ owner : I → J, Stable G s (A q) owner)
    (hl : Fintype.card L ≤ 2^l) : Fintype.card I ≤ expense * l := by
  by_contra! hh
  choose f hf using fun x => ha (draw G side x) (legal_draw hg.sym hg.across x)
  obtain ⟨E,⟨u,hu⟩,he,hg'⟩ := cell f
  obtain ⟨_,hr⟩ := hc (f u)
  have ht : E ⊆ seeds G side (A (f u)) := by
    intro x hx
    rw [he _ hu _ hx]
    exact mem_filter.mpr ⟨mem_univ _,hf x⟩
  exact (hr.small hg hh).not_ge (hg'.trans (Nat.mul_le_mul hl (card_le_card ht)))

end

end Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
