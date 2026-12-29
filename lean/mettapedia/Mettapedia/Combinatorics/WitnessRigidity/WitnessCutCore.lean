import Mettapedia.Combinatorics.WitnessRigidity.WitnessCutMatching
import Mettapedia.Combinatorics.WitnessRigidity.SkipLoadSurplus

/-!
# A dense core with expansion for every locally sparse subset
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
open Finset CrossRead ProbeProjection Isolation SkipLaw SkipEdge SkipTrace SkipSparse SkipLoad
open scoped Classical

noncomputable section

variable {I X J K Y T : Type*} {U : Finset I} {A P : Bits I → Prop}
variable {f : X → Bits I} {w : ℕ} {R : Bits I → Y → Prop} {F : K → Finset Y}

variable {G : I → I → Prop} {H : Finset (I × I)}
variable {d : Y} {k : K} {yes : K → Prop}

variable {C : Type*} {paint : I × I → C} {side : I → Bool} {s : ℕ} [Fintype I]

/-- Every small part of the core sends many edges out of that part.
The count uses only edges with both endpoints in the core. -/
def Expands (G : I → I → Prop) (s c : ℕ) (T : Finset I) :=
  s < T.card ∧ ∀ A ⊆ T, A.card ≤ s → c * A.card ≤ countTo G A (T \ A)

theorem split_core (hs : ∀ i j, G i j → G j i) {A T : Finset I} (ha : A ⊆ T) :
    countTo G T T = countTo G A A + 2 * countTo G A (T \ A) +
      countTo G (T \ A) (T \ A) := by
  have hd : Disjoint A (T \ A) := disjoint_left.mpr fun _ h hh => (mem_sdiff.mp hh).2 h
  have he : T = A ∪ (T \ A) := (union_sdiff_of_subset ha).symm
  conv_lhs => rw [he,left_add _ hd,right_add hs hd,right_add hs hd,SkipSparse.reverse hs (T \ A) A]
  omega

theorem core {c l : ℕ} (hs : ∀ i j, G i j → G j i)
    (hd : (l+2*c) * Fintype.card I < (arcs G).card)
    (hl : ∀ A : Finset I, A.card ≤ s → countTo G A A ≤ l*A.card) :
    ∃ T, Expands G s c T := by
  let score (T : Finset I) := countTo G T T - (l+2*c)*T.card
  obtain ⟨T,_,ht⟩ := exists_max_image univ score univ_nonempty
  have hp : (l+2*c)*T.card < countTo G T T := by
    have hu := ht univ (mem_univ _)
    have he : between G univ univ = arcs G := by ext;simp
    have hh : countTo G univ univ = (arcs G).card := congrArg Finset.card he
    unfold score at hu
    rw [hh,card_univ] at hu
    omega
  refine ⟨T,?_,?_⟩
  · by_contra! hh
    exact hp.not_ge ((hl T hh).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
  intro A ha hl'
  have hu := ht (T \ A) (mem_univ _)
  have he := split_core hs ha
  have hc := hl A hl'
  have hm := Nat.mul_le_mul_left (l+2*c) (card_le_card ha)
  unfold score at hu
  rw [card_sdiff_of_subset ha,Nat.mul_sub] at hu
  rw [add_mul _ _ A.card,mul_assoc] at hu hm
  omega

theorem host_core [Nonempty I] (hg : Host G side paint s) :
    ∃ T, Expands G (10101*s) 48 T := by
  apply core (l := 3) hg.sym
  · have := hg.dense
    have hp : 0 < Fintype.card I := Fintype.card_pos
    omega
  intro A ha
  have := hg.localBound A ha
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCut
