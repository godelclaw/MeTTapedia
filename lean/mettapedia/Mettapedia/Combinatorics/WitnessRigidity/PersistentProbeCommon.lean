import Mettapedia.Combinatorics.WitnessRigidity.PersistentProbeTruncate

/-!
# Intersection losses in a minimal family
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PersistentProbe
open Finset
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {H G W : Finset (Finset I)} {C : Finset I → Finset I} {D N : ℕ}


def common (S : Finset I) (G : Finset (Finset I)) :=
  S.filter fun i => ∀ Z ∈ G, i ∈ Z

def missing (S : Finset I) (G : Finset (Finset I)) (Z : Finset I) :=
  common S (G.erase Z) \ Z

def near (S : Finset I) (G : Finset (Finset I)) :=
  common S G ∪ G.biUnion (missing S G)

theorem mem_common : i ∈ common S G ↔ i ∈ S ∧ ∀ Z ∈ G, i ∈ Z := mem_filter

theorem mem_missing : i ∈ missing S G Z ↔
    i ∈ S ∧ i ∉ Z ∧ ∀ Y ∈ G, Y ≠ Z → i ∈ Y := by
  simp only [missing,mem_sdiff,mem_common,mem_erase]
  grind

theorem missing_card (hz : Z ∈ G) :
    (common S (G.erase Z)).card = (common S G).card + (missing S G Z).card := by
  have he : common S (G.erase Z) ∩ Z = common S G := by
    ext
    simp only [mem_inter,mem_common,mem_erase]
    grind
  rw [← he,missing,card_inter_add_card_sdiff]

theorem near_card (S : Finset I) (G : Finset (Finset I)) :
    (near S G).card = (common S G).card + ∑ Z ∈ G, (missing S G Z).card := by
  have hd : Disjoint (common S G) (G.biUnion (missing S G)) := by
    refine disjoint_left.mpr fun i hi hu => ?_
    obtain ⟨Z,hz,hh⟩ := mem_biUnion.mp hu
    exact (mem_missing.mp hh).2.1 ((mem_common.mp hi).2 Z hz)
  rw [near,card_union_of_disjoint hd,card_biUnion]
  intro X hx Y hy hxy
  refine disjoint_left.mpr fun i hi hj => ?_
  exact (mem_missing.mp hi).2.1 ((mem_missing.mp hj).2.2 X hx hxy)

theorem near_sdiff (hz : Z ∈ G) : near S G \ Z = missing S G Z := by
  ext i
  constructor
  · intro hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    rcases mem_union.mp hi with hh|hh
    · exact (hn ((mem_common.mp hh).2 _ hz)).elim
    obtain ⟨X,hx,hx'⟩ := mem_biUnion.mp hh
    by_cases he : Z = X
    · exact he.symm ▸ hx'
    exact (hn ((mem_missing.mp hx').2.2 _ hz he)).elim
  intro hi
  exact mem_sdiff.mpr ⟨mem_union_right _ (mem_biUnion.mpr ⟨_,hz,hi⟩),(mem_missing.mp hi).2.1⟩

theorem union_omit (G : Finset (Finset I)) (R : Finset I) :
    (vertices G).card + G.card * R.card ≤
      R.card + (∑ Z ∈ G, (R \ Z).card) + ∑ Z ∈ G, Z.card := by
  have hs : vertices G ⊆ R ∪ G.biUnion (fun Z => Z \ R) := by
    intro i hi
    by_cases hr : i ∈ R
    · exact mem_union_left _ hr
    obtain ⟨Z,hz,hh⟩ := mem_vertices.mp hi
    exact mem_union_right _ (mem_biUnion.mpr ⟨Z,hz,mem_sdiff.mpr ⟨hh,hr⟩⟩)
  have hc := (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    (card_biUnion_le : (G.biUnion (fun Z => Z \ R)).card ≤ _) _))
  have he : ∑ Z ∈ G, ((Z \ R).card + R.card) = ∑ Z ∈ G, ((R \ Z).card + Z.card) := by
    apply sum_congr rfl
    intro Z _
    have h₁ := card_inter_add_card_sdiff Z R
    have h₂ := card_inter_add_card_sdiff R Z
    rw [inter_comm] at h₂
    omega
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul] at he
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.PersistentProbe
