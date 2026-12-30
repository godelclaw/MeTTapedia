import Mettapedia.Combinatorics.WitnessRigidity.ArrayCapTwo

/-!
# The incidence threshold suffices at capacity three for any budget of at least two
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCap
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable [Fintype I]


theorem three (hv : Recognizes V 3) (hn : 2 ≤ Fintype.card I)
    (hr : 2 ≤ r) (ht : (sources V).card ≤ r*3) : Fits V 3 r := by
  by_cases hh : Nested V
  · have hb := nested_small hv hh
    obtain ⟨f,hf,hc⟩ := spread (I := ↥(sources V)) univ
      (show (univ : Finset (↥(sources V))).card ≤ r by simpa using hb.trans hr)
      (by decide : 0 < 3) (by simpa)
    obtain ⟨T,hT,h⟩ := nested_misses hv hh
    exact two hv hn hr f (fun _ _ hd he => hd.1 (hf (mem_univ _) (mem_univ _) he)) hc
      (fun i hi j hj => ⟨_,hT,h _ hi,h _ hj⟩)
  rcases le_or_gt (sources V).card 3 with hl|hl
  · exact one_block hv hn hr hl hh
  obtain ⟨f,_,hc⟩ := spread (I := ↥(sources V)) ∅ (r := r)
    (by simp) (by decide : 0 < 3) (by simpa)
  exact two hv hn hr f
    (fun i j hd => (hh ⟨_,_,project_deficit.mp hd,j.property⟩).elim) hc
    (fun _ hi _ hj => many_misses hv hl hi hj)

theorem charge (h : Fits V u r) : (sources V).card ≤ r*u := by
  obtain ⟨B,hs,hb,hw,hh⟩ := h
  have hc := (difference (V := V) hb).obligatory
    (fun T ht => hw T (mem_sdiff.mp ht).1)
    (S := sources V) (fun _ hi => mem_sources.mp hi)
  rw [card_sdiff_of_subset hs] at hc
  exact hc.trans (Nat.mul_le_mul_right _ hh)

theorem three_iff (hv : Recognizes V 3) (hn : 2 ≤ Fintype.card I) (hr : 2 ≤ r) :
    Fits V 3 r ↔ (sources V).card ≤ r*3 :=
  ⟨charge,three hv hn hr⟩

theorem three_upper (hr : 2 ≤ r) (hm : m < (r*3+1).choose 2) : AllFit m 3 r := by
  intro I _ V hn he hv
  apply three hv hn hr
  have hh := count (k := 2) hv
  rw [he] at hh
  rw [Nat.choose_two_right] at hm
  by_contra! h
  have h : r*3+1 ≤ (sources V).card := h
  have := Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCap
