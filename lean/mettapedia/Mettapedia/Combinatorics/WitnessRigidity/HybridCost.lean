import Mettapedia.Combinatorics.WitnessRigidity.GapCompletion
import Mettapedia.Combinatorics.WitnessRigidity.HybridCrossing

/-!
# Records allowing arbitrary recombination of small blocks must carry linear information
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ConflictHybrid
open Finset CrossRead Real Concentration ReadProduct SkipLaw SkipTrace SkipSparse SkipLoad
open scoped Classical BigOperators

noncomputable section

variable {I X J : Type*} [Fintype I] {G : I → I → Prop} {side : I → Bool}
variable {i j : I} {S : Finset I} {F : Finset (I × I)} {s n r l : ℕ}

variable {E : Finset (Stream I)}

variable {C : Type*} {paint : I × I → C} {owner : I → J} [Fintype J]

def Near (G : I → I → Prop) (x : Bits I) :=
  20 * (RereadGap.conflicts G x).card ≤ 7 * Fintype.card I

theorem conflicts_le (hs : ∀ i j, G i j → G j i) (ha : Across G side)
    (hf : F ⊆ forward G side) (x : Bits I) :
    2 * conflicts F x x ≤ ((RereadGap.conflicts G x).card : ℝ) := by
  let T := univ.filter (fun i => x i = true)
  have he : RereadGap.conflicts G x = between G T T := by
    ext p
    simp [RereadGap.conflicts,T]
  have hl : conflicts F x x ≤ ((inside G side T).card : ℝ) := by
    let A := univ.filter (fun p : ↥F => clash p.val x x)
    have hi : A.card ≤ (inside G side T).card := by
      apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
      intro p hp
      obtain ⟨hl,hr⟩ := (mem_filter.mp hp).2
      exact mem_filter.mpr ⟨hf p.property,by simp [T,hl,hr]⟩
    have hu : conflicts F x x = (A.card : ℝ) := by
      simp only [conflicts,hit,A,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rw [hu]
    exact_mod_cast hi
  rw [he]
  refine (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  exact_mod_cast internal hs ha T

theorem Near.cost {x : Bits I} (h : Near G x) (hs : ∀ i j, G i j → G j i)
    (ha : Across G side) (hf : F ⊆ forward G side) :
    conflicts F x x ≤ 175/1000 * (Fintype.card I : ℝ) := by
  have hh : 20 * ((RereadGap.conflicts G x).card : ℝ) ≤ 7 * Fintype.card I := by
    unfold Near at h;exact_mod_cast h
  linarith only [hh,conflicts_le hs ha hf x]

theorem record_cost (hg : Host G side paint s)
    (he : E.Nonempty) (hl : Fintype.card (Stream I) ≤ 2^l * E.card)
    (hu : ∀ j, (part owner univ j).card ≤ 10101*s)
    (hh : ∀ u : J → ↥E, Near G (assemble owner (fun j => sample G side (u j).val))) :
    Fintype.card I ≤ 2040000000 * l := by
  apply sparse_record hg.sym hg.degree crossing_sub (crossing_many hg hu) he hl
  exact (crossing_sep G side owner).paired_le he
    (fun u => (hh u).cost hg.sym hg.across crossing_sub)

end

end Mettapedia.Combinatorics.WitnessRigidity.ConflictHybrid
