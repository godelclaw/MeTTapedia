import Mettapedia.Combinatorics.WitnessRigidity.UniformTransportOrbit

/-!
# Subtracting the largest common multiple of a pair of matchings

At least one support shrinks. The remaining marginal laws agree even
though individual entries of the two matchings can be different.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.UniformTransport
open Finset JointTest TreeTransport
open scoped Classical


variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π ρ : X × Y → ℝ} {t : ℝ}

theorem sub_joint {u : X → ℝ} {v : Y → ℝ} {σ : X × Y → ℝ}
    (h : Joint p q π) (k : Joint u v σ) (hn : ∀ z, t * σ z ≤ π z) :
    Joint (p - t • u) (q - t • v) (π - t • σ) := by
  refine ⟨fun z => sub_nonneg.mpr (hn z),?_,?_⟩
  · intro x
    simp [sum_sub_distrib,h.row,k.row,← mul_sum]
  intro y
  simp [sum_sub_distrib,h.col,k.col,← mul_sum]

theorem smaller {A : Type*} [Fintype A] {f : A → ℝ} {s : Finset A} (ht : 0 < t) :
    live (f - t • mark s) ⊆ live f := by
  intro z hz
  have hn := mul_nonneg ht.le (mark_nn s z)
  exact mem_filter.mpr ⟨mem_univ _,hn.trans_lt (sub_pos.mp (mem_filter.mp hz).2)⟩

theorem shrink {A : Type*} [Fintype A] {f : A → ℝ} {s : Finset A} (ht : 0 < t)
    {z : A} (hz : z ∈ s) (he : f z = t) :
    (live (f - t • mark s)).card < (live f).card := by
  apply card_lt_card
  refine ⟨smaller ht,?_⟩
  intro h
  have hz' := h (show z ∈ live f from mem_filter.mpr ⟨mem_univ _,he.symm ▸ ht⟩)
  simp [live,mark,hz,he] at hz'

theorem extract (h : Joint p q π) (k : Joint p q ρ) (hs : (live p).Nonempty) :
    ∃ (B : Block X Y) (t : ℝ), 0 < t ∧ Within B.a π ∧ Within B.b ρ ∧
      Joint (p - t • mark (rows B.a)) (q - t • mark (cols B.a)) (π - t • mark B.a) ∧
      Joint (p - t • mark (rows B.a)) (q - t • mark (cols B.a)) (ρ - t • mark B.b) ∧
      (live (π - t • mark B.a)).card + (live (ρ - t • mark B.b)).card <
        (live π).card + (live ρ).card := by
  obtain ⟨B,h₁,h₂⟩ := inside h k hs
  let S := B.a.image π ∪ B.b.image ρ
  have hn : S.Nonempty := (B.live.image π).mono subset_union_left
  let t := S.min' hn
  have hm : t ∈ S := S.min'_mem hn
  have ht : 0 < t := by
    rcases mem_union.mp hm with ha|hb
    · obtain ⟨z,hz,he⟩ := mem_image.mp ha
      exact he ▸ h₁ z hz
    obtain ⟨z,hz,he⟩ := mem_image.mp hb
    exact he ▸ h₂ z hz
  refine ⟨B,t,ht,h₁,h₂,sub_joint h B.left.joint ?_,sub_joint k B.other ?_,?_⟩
  · intro z
    by_cases hz : z ∈ B.a
    · simpa [mark,hz] using (show t ≤ π z from
        S.min'_le _ (mem_union_left _ (mem_image_of_mem π hz)))
    simp [mark,hz,h.nn z]
  · intro z
    by_cases hz : z ∈ B.b
    · simpa [mark,hz] using (show t ≤ ρ z from
        S.min'_le _ (mem_union_right _ (mem_image_of_mem ρ hz)))
    simp [mark,hz,k.nn z]
  rcases mem_union.mp hm with ha|hb
  · obtain ⟨z,hz,he⟩ := mem_image.mp ha
    exact Nat.add_lt_add_of_lt_of_le (shrink ht hz he) (card_le_card (smaller ht))
  obtain ⟨z,hz,he⟩ := mem_image.mp hb
  exact Nat.add_lt_add_of_le_of_lt (card_le_card (smaller ht)) (shrink ht hz he)


end Mettapedia.Combinatorics.WitnessRigidity.UniformTransport
