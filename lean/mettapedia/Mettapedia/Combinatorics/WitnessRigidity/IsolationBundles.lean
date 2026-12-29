import Mettapedia.Combinatorics.WitnessRigidity.IsolationParity

/-!
# Disjoint sets invisible to a restricted parity observation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Isolation
open Finset CrossRead LabelCover
open scoped Classical

noncomputable section

variable {K Y : Type*} {F : K → Finset Y} {a b u q : ℕ} {S T : Finset Y}

variable {P A B : Finset (Finset Y)} {C : Finset K}

structure Bundles (F : K → Finset Y) (C : Finset K) (P : Finset (Finset Y)) (b : ℕ) : Prop where
  size : ∀ S ∈ P, 0 < S.card ∧ S.card ≤ b
  disjoint : ∀ S ∈ P, ∀ T ∈ P, S ≠ T → Disjoint S T
  invisible : ∀ S ∈ P, ∀ j ∈ C, Even (S ∩ F j).card

def points (P : Finset (Finset Y)) := P.biUnion id

theorem Bundles.card (h : Bundles F C P b) (ha : A ⊆ P) :
    (points A).card ≤ A.card * b := by
  exact (card_biUnion_le.trans
    (sum_le_sum (s := A) (fun s hs => (h.size s (ha hs)).2))).trans_eq (by simp)

theorem Bundles.recover (h : Bundles F C P b) (ha : A ⊆ P) :
    P.filter (fun S => S ⊆ points A) = A := by
  ext S
  rw [mem_filter]
  constructor
  · rintro ⟨hs,he⟩
    obtain ⟨x,hx⟩ := card_pos.mp (h.size _ hs).1
    obtain ⟨T,ht,hy⟩ := mem_biUnion.mp (he hx)
    by_contra hn
    exact disjoint_left.mp (h.disjoint S hs T (ha ht) (by rintro rfl;contradiction)) hx hy
  intro hs
  exact ⟨ha hs,fun _ hx => mem_biUnion.mpr ⟨S,hs,hx⟩⟩

theorem Bundles.zero (h : Bundles F C P b) (ha : A ⊆ P) {j : K} (hj : j ∈ C) :
    parity (points A) F j = 0 := by
  have he : points A ∩ F j = A.biUnion (fun S => S ∩ F j) := by
    ext x; simp [points,mem_biUnion];aesop
  have hd : (A : Set (Finset Y)).PairwiseDisjoint (fun S => S ∩ F j) := by
    intro S hs T ht hn
    exact (h.disjoint _ (ha hs) _ (ha ht) hn).mono inter_subset_left inter_subset_left
  have hh : Even (points A ∩ F j).card := by
    rw [he,card_biUnion hd]
    exact Finset.sum_induction _ Even (fun _ _ => Even.add) ⟨0,rfl⟩ (fun S hs => h.invisible S (ha hs) j hj)
  exact Fin.ext (Nat.even_iff.mp hh)

end

end Mettapedia.Combinatorics.WitnessRigidity.Isolation
