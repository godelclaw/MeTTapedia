import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthLong

/-!
# Controlling cost under extension of a partial assignment
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
open Finset CrossRead CrossMass Concentration Real
open scoped Classical

noncomputable section

variable {I W K : Type*} {s q t : Pins I} {x : Bits I} {i : I} {b : Bool}

variable [Fintype I] [DecidableEq I]

variable {p : ℝ} {C : Finset W} {T : W → Pins I} {w d l : ℕ}

theorem fresh_self (s : Pins I) : fresh s s = ∅ := by
  ext i
  simp

theorem Refines.zero_bound (h : Refines q s) : zeros q ≤ zeros s + (fresh s q).card := by
  have he : level q (some false) ⊆ level s (some false) ∪ fresh s q := by
    intro i hi
    have hu := mem_level.mp hi
    cases hs : s i with
    | none => simp [hu,hs]
    | some b =>
      have : b = false := Option.some.inj ((h i b hs).symm.trans hu)
      simp [hu,hs,this]
  exact (card_le_card he).trans (card_union_le ..)

theorem Refines.one_bound (h : Refines q s) : ones q ≤ ones s + (fresh s q).card := by
  have he : level q (some true) ⊆ level s (some true) ∪ fresh s q := by
    intro i hi
    have hu := mem_level.mp hi
    cases hs : s i with
    | none => simp [hu,hs]
    | some b =>
      have : b = true := Option.some.inj ((h i b hs).symm.trans hu)
      simp [hu,hs,this]
  exact (card_le_card he).trans (card_union_le ..)

omit [DecidableEq I] in
theorem Refines.holes_le (h : Refines q s) : holes q ≤ holes s :=
  card_le_card fun _ hi => mem_level.mpr (h.free (mem_level.mp hi))

theorem fresh_join (s q t : Pins I) :
    (fresh s (join q t)).card ≤ (fresh s q).card + (fresh s t).card := by
  have he : fresh s (join q t) ⊆ fresh s q ∪ fresh s t := by
    intro i hi
    obtain ⟨hs,hq⟩ := mem_fresh.mp hi
    by_cases hn : q i = none
    · simp [join,hn] at hq
      exact mem_union_right _ (mem_fresh.mpr ⟨hs,hq⟩)
    exact mem_union_left _ (mem_fresh.mpr ⟨hs,hn⟩)
  exact (card_le_card he).trans (card_union_le ..)

def viable (T : W → Pins I) (C : K → Finset W) (w l : ℕ) (s : Pins I) (k : K) :=
  (∃ x, Fits s x ∧ ¬DNF T (C k) x) ∧ l < (long T (C k) w s).card

variable {B : K → Finset W} {k : K}

theorem viable.restrict (h : viable T B w l q k) (hq : Refines q s) : viable T B w l s k := by
  obtain ⟨⟨x,hx,he⟩,hl⟩ := h
  exact ⟨⟨x,hx.restrict hq,he⟩,hl.trans_le (card_le_card (long_sub hq))⟩

theorem viable.excludes {y : W} (h : viable T B w l q k)
    (hy : y ∈ B k) (hq : Refines q (T y)) : False := by
  obtain ⟨x,hx,he⟩ := h.1
  exact he ⟨y,hy,hx.restrict hq⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
