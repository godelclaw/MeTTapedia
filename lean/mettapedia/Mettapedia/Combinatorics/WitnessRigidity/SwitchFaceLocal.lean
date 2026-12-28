import Mettapedia.Combinatorics.WitnessRigidity.SwitchFaceTriple

/-!
# The triple test is complete for separate selectors on finite chains
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SwitchFace
open Finset InversionBatches SharedNot
open scoped Classical

variable {X W L M R J : Type*}

noncomputable section

variable [Preorder X] [OrderBot X] [OrderTop X] {H : X → W → Prop} {S : Finset W}
    {w : W} {n : ℕ}
variable {Z : Type*} [Fintype Z] [LinearOrder Z] {f : Z → X}

theorem EndsCover.chain (h : EndsCover H) (hc : ∀ w, Between (fun x => H x w))
    (hf : Monotone f) :
    Nonempty (Schedule (fun z w => H (f z) w) 2) := by
  obtain ⟨a₀,_,_⟩ := h ⊥
  let D z := firstRegion H (f z)
  have hl : ∃ a, ∀ z, D z → H (f z) a := by
    let U := univ.filter D
    by_cases hu : U.Nonempty
    · obtain ⟨w,hw,hh⟩ := (mem_filter.mp (U.max'_mem hu)).2
      exact ⟨w,fun z hz => hc w bot_le (hf (U.le_max' z
        (mem_filter.mpr ⟨mem_univ _,hz⟩))) hw hh⟩
    exact ⟨a₀,fun z hz => (hu ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩⟩).elim⟩
  have hr : ∃ b, ∀ z, ¬ D z → H (f z) b := by
    let V := univ.filter fun z => ¬ D z
    by_cases hv : V.Nonempty
    · obtain ⟨w,hw,hh⟩ := h (f (V.min' hv))
      have ht := hh.resolve_left (fun hl => (mem_filter.mp (V.min'_mem hv)).2 ⟨w,hl,hw⟩)
      exact ⟨w,fun z hz => hc w (hf (V.min'_le z
        (mem_filter.mpr ⟨mem_univ _,hz⟩))) le_top hw ht⟩
    exact ⟨a₀,fun z hz => (hv ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩⟩).elim⟩
  obtain ⟨a,ha⟩ := hl
  obtain ⟨b,hb⟩ := hr
  let d := Status.down (P := D) (fun _ _ hle => earlier hc (hf hle))
  refine ⟨fun z => if D z then a else b,d.level,?_,fun z => Nat.lt_succ_of_le (d.bound z),
    d.rise,?_⟩
  · intro z
    split
    · exact ha z (by assumption)
    · exact hb z (by assumption)
  · intro x y le he
    simp only [d.agree le he]

theorem local_iff (hc : ∀ w, Between (fun x => H x w)) :
    TripleTest H ↔ EndsCover H :=
  ⟨TripleTest.covers,fun h _ => h.chain hc⟩

theorem local_bound [Fintype W] (hc : ∀ w, Between (fun x => H x w)) (h : TripleTest H) :
    Nonempty (Schedule H (Fintype.card W)) := by
  let U := univ.filter fun w => H ⊥ w ∨ H ⊤ w
  have hh : Covers H U := by
    intro x
    obtain ⟨w,hw,he⟩ := h.covers x
    exact ⟨w,mem_filter.mpr ⟨mem_univ _,he⟩,hw⟩
  obtain ⟨s⟩ := cover_ends hc hh (fun _ hw => (mem_filter.mp hw).2)
  exact ⟨s.weaken (card_le_univ _)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SwitchFace
