import Mettapedia.Combinatorics.WitnessRigidity.HybridCover

/-!
# One input law for all small-block covers allowing a linear conflict gap
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ConflictHybrid
open Finset CrossRead Real Concentration ReadProduct SkipLaw SkipTrace SkipSparse SkipLoad
open scoped Classical BigOperators

noncomputable section

variable {I X J : Type*} [Fintype I] {G : I → I → Prop} {side : I → Bool}
variable {i j : I} {S : Finset I} {F : Finset (I × I)} {s n r l : ℕ}

variable {E : Finset (Stream I)}

variable {C : Type*} {paint : I × I → C} {owner : I → J} [Fintype J]

variable {A : Bits I → Prop}

def preimage (G : I → I → Prop) (side : I → Bool) (A : Bits I → Prop) :=
  univ.filter (fun x : Stream I => A (sample G side x))

theorem Recombines.small (hg : Host G side paint s)
    (h : Recombines G s A owner) (hl : 2040000000 * l < Fintype.card I) :
    2^l * (preimage G side A).card < Fintype.card (Stream I) := by
  by_contra! hbig
  have he : (preimage G side A).Nonempty := by
    apply card_pos.mp
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,mul_zero] at hbig
    exact Fintype.card_pos.not_ge hbig
  apply hl.not_ge
  refine record_cost hg he hbig h.1 ?_
  intro v
  apply h.2
  · exact fun _ => sample_legal hg.sym hg.across _
  exact fun j => (mem_filter.mp (v j).property).2

theorem union_bound {L : Type*} [Fintype L] {A : L → Bits I → Prop}
    (hg : Host G side paint s) (hl : 2040000000 * l < Fintype.card I)
    (hr : ∀ q, ∃ owner : I → J, Recombines G s (A q) owner) :
    2^l * (preimage G side (fun x => ∃ q, A q x)).card ≤
      Fintype.card L * Fintype.card (Stream I) := by
  have he : preimage G side (fun x => ∃ q, A q x) =
      univ.biUnion (fun q => preimage G side (A q)) := by
    ext x; simp [preimage]
  rw [he]
  refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
  rw [mul_sum]
  have hc (q) (_ : q ∈ univ) :
      2^l * (preimage G side (A q)).card ≤ Fintype.card (Stream I) := by
    obtain ⟨_,h⟩ := hr q
    exact (h.small hg hl).le
  exact (sum_le_sum hc).trans_eq (by simp)

end

end Mettapedia.Combinatorics.WitnessRigidity.ConflictHybrid
