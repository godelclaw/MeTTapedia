import Mettapedia.Combinatorics.WitnessRigidity.IndicatorWidth

/-!
# An exponential cut inside a width-six example at second weight

Triplicate each label and check five of them. A cut separating the
first occurrence of each label from the others separates every
witness from every other one. In a grouped order six states suffice
and no order can improve the maximum width.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Triplicate

variable {J K : Type*} [Fintype J] [DecidableEq J] [Field K]
  {H : Finset J} {r : ℕ}

def triple (J : Type*) : CopyMap (J × Fin 3) J := ⟨Prod.fst,fun _ => false⟩

def words (H : Finset J) := (slice univ H 1).image (triple J).out

def test (H : Finset J) := truth F (words H)

def first (J : Type*) [Fintype J] : Finset (J × Fin 3) := univ.filter fun p => p.2 = 0

theorem copies (j : J) : ((triple J).copies j).card = 3 := by
  have he : (triple J).copies j = (univ : Finset (Fin 3)).image (Prod.mk j) := by
    ext ⟨i,u⟩
    simp [CopyMap.copies,triple,eq_comm]
  rw [he,card_image_of_injective,card_univ,Fintype.card_fin]
  exact fun _ _ h => (Prod.mk.inj h).2

omit [DecidableEq J] in
theorem covers : (triple J).Covers univ := fun j _ => ⟨(j,0),rfl⟩

theorem repeats (H : Finset J) : repeated (triple J) H = H := by
  ext j
  simp [mem_repeated,copies]

theorem indicator (H : Finset J) : Indicator (test H) := by
  intro x
  unfold test truth
  split <;> simp

theorem encoded (H : Finset J) : Encodes (test H) (triple J) univ (slice univ H 1) := by
  refine ⟨fun j _ => ?_,fun _ _ => subset_univ _,fun x => ?_⟩
  · rw [copies]; decide
  · simp [test,truth,words]

theorem second (h : H.card = 5) :
    DegreeLE (test H) (2*Fintype.card J+2) ∧
      4 * weight (test H) = 5 * 2^(Fintype.card J-2) := by
  have := card_le_univ H
  have hU : (univ : Finset J).card = Fintype.card J - 2 + 2 := by rw [card_univ]; omega
  exact ⟨(encoded H).slice_degree (indicator H) hU
    (by rw [Fintype.card_prod,Fintype.card_fin]; omega),
    (encoded H).second_weight hU (subset_univ _) (.inr h)⟩

theorem best (h : H.card = 5) :
    LinearWidth (truth K (words H)) r ↔ 6 ≤ r := by
  rw [words,covers.width_iff (subset_univ _) (by omega),repeats,h]
  rfl

theorem split :
    FactorsAcross (Fin r) (first J) (first J)ᶜ (truth K (words H)) ↔ weight (test H) ≤ r := by
  let T := (first J).image (triple J).label
  let S := (first J)ᶜ.image (triple J).label
  have ht : univ ⊆ T := fun j _ => mem_image.mpr ⟨(j,0),by simp [first],rfl⟩
  have hs : univ ⊆ S := fun j _ => mem_image.mpr ⟨(j,1),by simp [first],rfl⟩
  have b := covers.blocks (U := first J) (V := (first J)ᶜ)
    disjoint_compl_right (by simp) (checks H) 1
  have hw : width univ T S (checks H) 1 = weight (test H) := by
    rw [width_full ht hs,(encoded H).card,slice_eq_fibre]
    rfl
  have hb := b.iff (K := K) (J := Fin r)
  rw [Fintype.card_fin] at hb
  rw [words,slice_eq_fibre,← hw]
  exact hb

theorem split_bias {p q : J × Fin 3 → K} (hne : ∀ i, p i ≠ q i) :
    FactorsAcross (Fin r) (first J) (first J)ᶜ
      (fun x => partition (words H) (bernoulli (Channel.chooseBias p q x))) ↔
      weight (test H) ≤ r :=
  (FactorsAcross.iff_bias _ p q hne disjoint_compl_right (by simp)).trans split

end Triplicate

end Mettapedia.Combinatorics.WitnessRigidity
