import Mettapedia.Combinatorics.WitnessRigidity.PercentSpent

/-!
# Exact totals over the matching classes and the two arm colors
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipEdge SkipSparse SkipLoad
open scoped Classical

noncomputable section

variable {I B : Type*} [Fintype I] [Fintype B] {G : I → I → Prop} {k : ℕ}
variable {A K T S : Finset I} {D : B → Finset I} {i j : I} {p : I × I}
variable {d : B → Block I} {x : Bits I} {side : I → Bool} {a c : B} {t : Bool}

variable {C : Type*} [Fintype C] {paint : I × I → C}

omit [Fintype B] in
theorem test_total (G : I → I → Prop) (paint : I × I → C) (d : B → Block I)
    (x : Bits I) (a c : B) :
    (∑ j, (tests G (palette G paint j) d a c x).card) =
      (tests G (arcs G) d a c x).card := by
  simp only [tests,cuts,filter_filter]
  exact painted G paint _

omit [Fintype B] [Fintype C] in
theorem tests_across (hg : Sparse G k) (d : B → Block I) (x : Bits I) (hn : a ≠ c) :
    2 * acrossCount G d x a c ≤ (tests G (arcs G) d a c x).card := by
  have he := split_count G d x hn
  rw [SkipSparse.reverse hg.sym (pool G d x c) (pool G d x a)] at he
  let L := cuts G (arcs G) d a c x
  let Q := fun p : I × I => (x p.1 || x p.2) = true
  have hh : tests G (arcs G) d a c x = L.filter (fun p => ¬ Q p) := by
    ext p
    simp [tests,L,Q]
  have hl : (lit G (arcs G) d a c x).card +
      (tests G (arcs G) d a c x).card = L.card := by
    rw [hh]
    exact card_filter_add_card_filter_not ..
  unfold L at hl
  rw [acrossCount,ite_eq_right hn]
  omega

omit [Fintype I] [Fintype B] [Fintype C] in
theorem active_total (x : Bits I) (side : I → Bool) (S : Finset I) :
    (∑ t, onSide side t x S) = (activeGroup x S).card := by
  have hh (t) : onSide side t x S = ((activeGroup x S).filter fun i => side i = t).card := by
    simp [onSide,activeGroup,filter_filter]
  simp_rw [hh]
  exact (card_eq_sum_card_fiberwise (f := side) (t := univ) (fun _ _ => mem_univ _)).symm

omit [Fintype I] [Fintype B] [Fintype C] in
theorem idle_total (G : I → I → Prop) (x : Bits I) (side : I → Bool) (S : Finset I) :
    (∑ t, idle G side t x S) = (liveGroup G x S).card := by
  simp only [idle,liveGroup,← filter_filter]
  exact (card_eq_sum_card_fiberwise (f := side) (t := univ) (fun _ _ => mem_univ _)).symm

omit [Fintype I] [Fintype B] [Fintype C] in
theorem hot_total (G : I → I → Prop) (x : Bits I) (side : I → Bool) (S : Finset I) :
    (∑ t, (hot G side t x S).card) = (forked G x S).card := by
  have hh (t) : hot G side t x S = (forked G x S).filter fun i => (!side i) = t := by
    ext i
    cases hi : side i <;> cases t <;> simp [hot,forked,hi]
  simp_rw [hh]
  exact (card_eq_sum_card_fiberwise (f := fun i => !side i)
    (t := univ) (fun _ _ => mem_univ _)).symm

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
