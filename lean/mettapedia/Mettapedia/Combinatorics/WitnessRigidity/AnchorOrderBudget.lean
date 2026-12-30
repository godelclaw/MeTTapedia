import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderAverage

/-!
# Every directed pair costs at least a cube root on average
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Pairing

variable {I H P K U V W X Y : Type*} {n a b : ℕ}

variable {c : H × P → H × P → ℝ} {bin : H → H → P → K}
  {i j u : H} {p q : P}

def Identifies (bin : H → H → P → K) :=
  ∀ i j u v p q, i ≠ j → u ≠ v → bin i j p = bin u v q → i = u ∧ j = v

variable [Fintype H] [Fintype P] [Fintype K]

theorem Identifies.total (hi : Identifies bin) :
    (∑ i, ∑ j ∈ univ.erase i, (bins bin i j).card) ≤ Fintype.card K := by
  let s (i : H) := (univ.erase i).biUnion (bins bin i)
  have he (i) : (s i).card = ∑ j ∈ univ.erase i, (bins bin i j).card := by
    apply card_biUnion
    intro j hj v hv hn
    apply disjoint_left.mpr
    intro k hk hk'
    obtain ⟨p,_,rfl⟩ := mem_image.mp hk
    obtain ⟨q,_,hq⟩ := mem_image.mp hk'
    exact hn (hi i j i v p q (mem_erase.mp hj).1.symm (mem_erase.mp hv).1.symm hq.symm).2
  have hd : (↑(univ : Finset H) : Set H).PairwiseDisjoint s := by
    intro i _ u _ hn
    apply disjoint_left.mpr
    intro k hk hk'
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp hk
    obtain ⟨v,hv,h'⟩ := mem_biUnion.mp hk'
    obtain ⟨p,_,rfl⟩ := mem_image.mp h
    obtain ⟨q,_,hq⟩ := mem_image.mp h'
    exact hn (hi i j u v p q (mem_erase.mp hj).1.symm (mem_erase.mp hv).1.symm hq.symm).1
  simpa only [card_biUnion (s := univ) (t := s) hd,he] using card_le_univ (univ.biUnion s)

theorem Safe.budget (h : Safe c bin) (hc : Oriented c) (hi : Identifies bin)
    (hh : 3 ≤ Fintype.card H) {r : ℝ} (hr : 0 ≤ r) (hm : r^3 ≤ Fintype.card P) :
    (Fintype.card H : ℝ) * ((Fintype.card H - 1 : ℕ) : ℝ) * r ≤ Fintype.card K := by
  let a (i j) : ℝ := (bins bin i j).card
  have ht (i j u : H) (h1 : i ≠ j) (h2 : j ≠ u) (h3 : u ≠ i) :
      0 ≤ a i j - r + (a j u - r) + (a u i - r) := by
    have hu : r^3 ≤ a i j * (a j u * a u i) :=
      hm.trans (by unfold a; exact_mod_cast h.three hc h1 h2 h3)
    have ha := three_terms hr (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hu
    linarith
  have he := triangles hh (fun i j => a i j - r) ht
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),
    card_univ,← mul_assoc] at he
  refine (sub_nonneg.mp he).trans ?_
  unfold a
  exact_mod_cast hi.total

end Pairing
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
