import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderExtract

/-!
# A single cycle decomposition works for all cost tables
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

open Filter Topology SpokeFit PatternRate

variable {X Y K : Type*} {R : X → X → Prop} {c : X → X → ℝ} {a b n m : ℕ}


variable {I : Type*} {S T : Finset I} {x y : I → X}

theorem Balanced.decompose (h : Balanced S x y) (hr : ∀ i ∈ S, R (x i) (y i)) :
    ∃ L : List (Cycle R), (L = [] ↔ ∀ i ∈ S, x i = y i) ∧
      ∀ p : X → X → ℝ, Normal p →
        ∑ i ∈ S, p (x i) (y i) = (L.map (fun C => C.weight p)).sum := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h0|hn
    · exact ⟨[],by simp [h0],by simp [h0]⟩
    by_cases hm : ∀ i ∈ S, y i ≠ x i
    · obtain ⟨C,T,ht,he,hb,hp⟩ := h.take hn hm hr
      obtain ⟨L,_,hl⟩ := ih _ (sdiff_ssubset ht he) (h.rest ht hb)
        (fun i hi => hr i (mem_sdiff.mp hi).1)
      refine ⟨C::L,⟨by simp,fun eq => ?_⟩,fun p hc => ?_⟩
      · obtain ⟨i,hi⟩ := hn
        exact (hm i hi (eq i hi).symm).elim
      rw [← sum_sdiff ht,hp,hl _ hc,add_comm]
      simp
    push Not at hm
    obtain ⟨i,hi,he⟩ := hm
    have ht := singleton_subset_iff.mpr hi
    have hb : Balanced {i} x y := by intro a; simp only [card_filter,sum_singleton,he]
    obtain ⟨L,hl,hp⟩ := ih _ (sdiff_ssubset ht (singleton_nonempty i)) (h.rest ht hb)
      (fun j hj => hr j (mem_sdiff.mp hj).1)
    refine ⟨L,?_,fun p hc => ?_⟩
    · rw [hl]
      refine ⟨?_,fun hr j hj => hr j (mem_sdiff.mp hj).1⟩
      intro hh j hj
      by_cases hji : j = i
      · exact hji ▸ he.symm
      exact hh j (mem_sdiff.mpr ⟨hj,by simpa using hji⟩)
    rw [← sum_sdiff ht,hp _ hc]
    simp [he,hc _]

theorem Cycle.list_pos (hc : ∀ C : Cycle R, 0 < C.weight c)
    {L : List (Cycle R)} (hl : L ≠ []) : 0 < (L.map (fun C => C.weight c)).sum := by
  induction L with
  | nil => contradiction
  | cons C L ih =>
    rw [List.map_cons,List.sum_cons]
    rcases eq_or_ne L [] with h|h
    · simpa [h] using hc C
    exact add_pos (hc C) (ih h)

theorem Cycle.list_nonpos (hc : ∀ C : Cycle R, C.weight c ≤ 0)
    (L : List (Cycle R)) : (L.map (fun C => C.weight c)).sum ≤ 0 := by
  induction L with
  | nil => simp
  | cons C L ih =>
    rw [List.map_cons,List.sum_cons]
    exact add_nonpos (hc C) ih

theorem Balanced.positive [Fintype I] (hc : Normal c) (hp : ∀ C : Cycle R, 0 < C.weight c)
    (h : Balanced univ x y) (hr : Power I R x y) (hn : x ≠ y) : 0 < bill c x y := by
  obtain ⟨L,hl,he⟩ := h.decompose (fun i _ => hr i)
  rw [bill,he _ hc]
  exact Cycle.list_pos hp (fun h => hn (funext fun i => hl.mp h i (mem_univ i)))

theorem Balanced.nonpositive [Fintype I] (hc : Normal c) (hp : ∀ C : Cycle R, C.weight c ≤ 0)
    (h : Balanced univ x y) (hr : Power I R x y) : bill c x y ≤ 0 := by
  obtain ⟨L,_,he⟩ := h.decompose (fun i _ => hr i)
  rw [bill,he _ hc]
  exact Cycle.list_nonpos hp _
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
