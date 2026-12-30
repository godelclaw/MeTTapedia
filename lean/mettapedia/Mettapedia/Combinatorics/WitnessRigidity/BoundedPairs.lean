import Mettapedia.Combinatorics.WitnessRigidity.BoundedTree

/-!
# Bounding the number of degree-two points in any subfamily
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BoundedSelection
open Finset CrossRead Isolation LabelCover
open scoped Classical

noncomputable section

variable {K Y : Type*} [Fintype K] {F : K → Finset Y}
variable {U W : Finset K} {S T : Finset Y} {a D t n : ℕ} {i j k z : K} {x y : Y}


theorem next_mem (hj : j ∈ U) (hn : i ≠ j) (he : incident F y = {i,j}) :
    j ∈ next F U i := mem_filter.mpr ⟨hj,hn,y,he⟩

variable [Fintype Y]

def pairPoints (F : K → Finset Y) (U : Finset K) :=
  univ.filter fun y => (incident F y).card = 2 ∧ incident F y ⊆ U

theorem pair_delete (i : K) (U : Finset K) (hf : Function.Injective (incident F)) :
    (pairPoints F U).card ≤ (pairPoints F (U.erase i)).card + (next F U i).card := by
  let T := pairPoints F U \ pairPoints F (U.erase i)
  have he (y) (hy : y ∈ T) : ∃ j ∈ next F U i, incident F y = {i,j} := by
    obtain ⟨hl,hr⟩ := mem_sdiff.mp hy
    obtain ⟨_,hc,hu⟩ := mem_filter.mp hl
    have hh : i ∈ incident F y := by
      by_contra hn
      exact hr (mem_filter.mpr ⟨mem_univ _,hc,fun j hj =>
        mem_erase.mpr ⟨fun h => hn (h ▸ hj),hu hj⟩⟩)
    obtain ⟨v,w,hvw,h⟩ := card_eq_two.mp hc
    rw [h] at hh
    rcases mem_insert.mp hh with rfl|hw
    · exact ⟨w,next_mem (hu (by rw [h];simp)) hvw h,h⟩
    obtain rfl := mem_singleton.mp hw
    rw [pair_comm] at h
    exact ⟨v,next_mem (hu (by rw [h];simp)) hvw.symm h,h⟩
  have : Nonempty K := ⟨i⟩
  choose! f hmem heq using he
  have hc : T.card ≤ (next F U i).card := by
    apply card_le_card_of_injOn f (fun y hy => hmem y hy)
    intro x hx y hy h
    exact hf ((heq x hx).trans (by rw [h,heq y hy]))
  have hs : pairPoints F (U.erase i) ⊆ pairPoints F U := by
    intro y hy
    obtain ⟨h,hc,hu⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨h,hc,hu.trans (erase_subset _ _)⟩
  unfold T at hc
  rw [card_sdiff_of_subset hs] at hc
  omega

theorem few_pairs (hf : IsolatesSmall F a) (ha : 2*t ≤ a) (ht : 0 < t)
    (hk : Fintype.card K < (D+1)^t) (U : Finset K) :
    (pairPoints F U).card ≤ (D+t)*U.card := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with h|h
    · have h₀ : pairPoints F U = ∅ := by
        apply eq_empty_of_forall_notMem
        intro y hy
        obtain ⟨_,hc,hu⟩ := mem_filter.mp hy
        have := card_le_card hu
        rw [h,card_empty] at this
        omega
      simp [h₀]
    have hl : ∃ i ∈ U, (next F U i).card < D+t := by
      by_contra! hh
      obtain ⟨i,hi⟩ := h
      have hb := breadth hf ha hh hi (W := ∅) (n := t) (by simp) (by simp)
      exact hk.not_ge (hb.trans (card_le_univ _))
    obtain ⟨i,hi,hl⟩ := hl
    have hh := pair_delete i U (hf.separates (by omega))
    have hc := ih (U.erase i) (erase_ssubset hi)
    have hpos := card_pos.mpr h
    have he : D+t ≤ (D+t)*U.card := Nat.le_mul_of_pos_right _ hpos
    rw [card_erase_of_mem hi,Nat.mul_sub,mul_one] at hc
    omega

end

end Mettapedia.Combinatorics.WitnessRigidity.BoundedSelection
