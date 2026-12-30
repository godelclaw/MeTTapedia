import Mettapedia.Combinatorics.WitnessRigidity.NibbleDeviation

/-!
# Counting each live edge that touches a test once
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Nibble
open Finset PromiseDepth Concentration Real
open scoped Classical

noncomputable section

variable {V E X Y : Type} {H : E → Finset V} {v u : V} {e f : E}
variable {S L U : Finset V} {A B R : Finset E} {k t j n l : ℕ}
variable {D δ ρ h a b x y ε p z η : ℝ} {μ : X → ℝ} {F : X → Finset V}


variable [Fintype E]

def exposed (H : E → Finset V) (L S : Finset V) := S.biUnion (liveAt H L)

theorem exposed_mem : e ∈ exposed H L S ↔ H e ⊆ L ∧ ∃ v ∈ S, v ∈ H e := by
  simp only [exposed,mem_biUnion,liveAt,mem_filter,star_mem]
  grind

theorem Regular.repeats (g : Regular H k D δ) (L : Finset V) (hv : v ∉ S) :
    ((liveAt H L v ∩ exposed H L S).card : ℝ) ≤ S.card*(δ*D) := by
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (g.extra hv)
  intro e he
  obtain ⟨hl,hh⟩ := mem_inter.mp he
  exact mem_inter.mpr ⟨(mem_filter.mp hl).1,touch_mem.mpr (exposed_mem.mp hh).2⟩

theorem Regular.exposure (g : Regular H k D δ) (h : ℝ) (L : Finset V) (hs : S ⊆ L) :
    |((exposed H L S).card : ℝ) - S.card * (D*h^(k-1))| ≤
      (∑ v ∈ S, |deviation k D h H v L|) + (S.card:ℝ)^2*(δ*D) := by
  induction S using Finset.induction_on with
  | empty => simp [exposed]
  | @insert v S hv ih =>
    obtain ⟨hl,hs⟩ := insert_subset_iff.mp hs
    have hh := ih hs
    have ht := g.repeats L hv
    have he : exposed H L (insert v S) = liveAt H L v ∪ exposed H L S := by
      simp [exposed]
    have hc := congrArg (fun n : ℕ => (n:ℝ))
      (card_union_add_card_inter (liveAt H L v) (exposed H L S))
    push_cast at hc
    rw [he,card_insert_of_notMem hv,sum_insert hv]
    push_cast
    rw [live_deviation H hl]
    have hd := le_abs_self ((liveAt H L v).card - D*h^(k-1))
    have hf := neg_le_abs ((liveAt H L v).card - D*h^(k-1))
    have hm := mul_nonneg g.nn g.pos.le
    have hr := mul_nonneg (by positivity : 0 ≤ (S.card:ℝ)) hm
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2,
      Nat.cast_nonneg (α := ℝ) (liveAt H L v ∩ exposed H L S).card]

end

end Mettapedia.Combinatorics.WitnessRigidity.Nibble
