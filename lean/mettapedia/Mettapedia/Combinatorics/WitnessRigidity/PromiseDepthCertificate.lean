import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthZeroPins

/-!
# Distinct live terms covering a small accepted word
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
open Finset CrossRead CrossMass Concentration Real
open scoped Classical

noncomputable section

variable {I W K : Type*} [Fintype I] [Fintype W] [Fintype K]
variable {s : Pins I} {T : W → Pins I} {C : K → Finset W}
variable {α η ε a b c r m k : ℝ}

variable [DecidableEq I]

omit [Fintype W] in
theorem certificate (hg : Computes T C ε η) (hs : ∀ i, s i ≠ some true)
    (hz : (zeros s:ℝ) ≤ η*Fintype.card I) :
    ∃ S : Finset W, S.card ≤ Fintype.card K ∧ (∀ y ∈ S, Live s (T y)) ∧
      ε*Fintype.card I < ∑ y ∈ S, (width s (T y):ℝ) := by
  have he := hg.high (upper s) (by rwa [misses_upper])
  unfold accepts DNF at he
  choose f hf ht using he
  let S := univ.image f
  let V := S.biUnion fun y => positive s (T y)
  let x : Bits I := fun i => decide (i ∈ V)
  have ha : accepts T C x := by
    intro k
    refine ⟨f k,hf k,?_⟩
    intro i b hi
    have hu := ht k i b hi
    cases b
    · have h : i ∉ V := by
        intro hv
        obtain ⟨y,_,hy⟩ := mem_biUnion.mp hv
        exact (show (none : Option Bool) ≠ some false by decide)
          ((mem_positive.mp hy).1.symm.trans (upper_zero.mp hu))
      simp [x,h]
    have h : s i = none := by
      cases h : s i with
      | none => rfl
      | some b =>
        cases b
        · exact (Bool.false_ne_true ((upper_zero.mpr h).symm.trans hu)).elim
        exact (hs i h).elim
    have hv : i ∈ V := mem_biUnion.mpr
      ⟨f k,mem_image.mpr ⟨k,mem_univ _,rfl⟩,mem_positive.mpr ⟨h,hi⟩⟩
    simp [x,hv]
  have hw : ε*Fintype.card I < (weight x:ℝ) := lt_of_not_ge (fun h => hg.low _ h ha)
  refine ⟨S,card_image_le.trans (card_univ.le),?_,hw.trans_le ?_⟩
  · intro y hy
    obtain ⟨k,_,rfl⟩ := mem_image.mp hy
    exact ⟨_,upper_fits s,ht k⟩
  rw [show weight x = V.card by simp [weight,x]]
  exact_mod_cast (show V.card ≤ ∑ y ∈ S, width s (T y) from card_biUnion_le)

end

end Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
