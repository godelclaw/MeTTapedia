import Mettapedia.Combinatorics.WitnessRigidity.ObserverDensityBasis
import Mettapedia.Combinatorics.WitnessRigidity.ObserverDensityPairs

/-!
# Least menu size and exponential growth for a fixed binary observer
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ObserverDensity
open Finset DecisionObserver
open scoped Classical

variable {I E A : Type*} [Fintype I] [Fintype E] [Fintype A] [Nonempty A]

noncomputable section

variable {r : E → A → I} {w : E → ℝ} {p ε : I → ℝ} {s : Finset I}

def sets (r : E → A → I) (w : E → ℝ) :=
  univ.filter (Linked r w)

def sizes (r : E → A → I) (w : E → ℝ) : Set ℕ :=
  {n | ∃ F : Finset (I → ℝ), (∀ p ∈ F, ∀ i, 0 ≤ p i) ∧ Complete r w F ∧ F.card = n}

theorem OnRay.active_eq (h : OnRay s p) : active p = s := by
  obtain ⟨u,hu,rfl⟩ := h
  ext i
  by_cases hi : i ∈ s <;> simp [active,cut,hi,hu]

theorem minimum (ha : Avoid r w) (hw : ∀ e, 0 ≤ w e) :
    IsLeast (sizes r w) (sets r w).card := by
  constructor
  · let f (s : Finset I) := cut s (fun _ => 1)
    have hF : ∀ p ∈ (sets r w).image f, ∀ i, 0 ≤ p i := by
      intro p hp i
      obtain ⟨t,_,rfl⟩ := mem_image.mp hp
      unfold f cut
      split <;> simp
    refine ⟨_,hF,governs ha hw hF ?_,card_image_of_injective _ ?_⟩
    · intro s hs
      exact ⟨f s,mem_image_of_mem f (by simp [sets,hs]),1,one_pos,rfl⟩
    intro s t he
    have hh (u) : OnRay u (f u) := ⟨1,one_pos,rfl⟩
    rw [← (hh s).active_eq,he,(hh t).active_eq]
  rintro _ ⟨F,hF,h,rfl⟩
  apply le_trans _ (card_image_le (s := F) (f := active))
  apply card_le_card
  intro s hs
  obtain ⟨p,hp,he⟩ := (basis ha hw hF).mp h s (mem_filter.mp hs).2
  exact mem_image.mpr ⟨p,hp,he.active_eq⟩

omit [Fintype I] in
theorem pairs_linked (s : Finset I) : Linked ends unitWeight s ↔ 1 < s.card := by
  refine ⟨fun h => h.1,fun hs => ⟨hs,?_⟩⟩
  intro t ht hn
  obtain ⟨i,hi⟩ := hn
  obtain ⟨j,hj,hjt⟩ := exists_of_ssubset ht
  have he : i ≠ j := by rintro rfl; contradiction
  refine ⟨(i,j),by simp [unitWeight,he],?_,⟨true,hi⟩,⟨false,hjt⟩⟩
  intro a
  cases a
  · exact hj
  exact ht.1 hi

theorem pairs_size (I : Type*) [Fintype I] :
    (sets (ends (I := I)) unitWeight).card = 2 ^ Fintype.card I - Fintype.card I - 1 := by
  let T := univ.filter fun s : Finset I => ¬ Linked ends unitWeight s
  have hh : T = powersetCard 0 univ ∪ powersetCard 1 univ := by
    ext s
    simp only [T,mem_filter,mem_univ,true_and,pairs_linked,mem_union,mem_powersetCard,
      subset_univ]
    omega
  have hd : Disjoint (powersetCard 0 (univ : Finset I)) (powersetCard 1 univ) := by
    apply disjoint_left.mpr
    intro t ht hu
    exact Nat.zero_ne_one ((mem_powersetCard.mp ht).2.symm.trans (mem_powersetCard.mp hu).2)
  have he : (sets (ends (I := I)) unitWeight).card + T.card = (univ : Finset (Finset I)).card :=
    card_filter_add_card_filter_not _
  rw [hh,card_union_of_disjoint hd,card_powersetCard,card_powersetCard,
    Nat.choose_zero_right,Nat.choose_one_right,card_univ,card_univ,Fintype.card_finset] at he
  omega

theorem exponential (I : Type*) [Fintype I] :
    IsLeast (sizes (ends (I := I)) unitWeight)
      (2 ^ Fintype.card I - Fintype.card I - 1) := by
  rw [← pairs_size]
  exact minimum pairs_avoid pairs_nn

end

end Mettapedia.Combinatorics.WitnessRigidity.ObserverDensity
