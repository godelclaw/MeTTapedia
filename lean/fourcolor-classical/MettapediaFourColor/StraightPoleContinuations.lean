import MettapediaFourColor.StraightPoleLinkedFour

/-!
# Orient a pentagon between two continuing paths
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary

def Continues (G : SimpleGraph W) [G.LocallyFinite] (x : W) :=
  G.degree x = 5 ∧ 2 ≤ (atFives G x).card

omit [Fintype W] in
theorem Continues.step (next : Continues G x) (p : W) :
    ∃ t, G.Adj x t ∧ G.degree t = 5 ∧ t ≠ p := by
  obtain ⟨t,mt,off⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({p} : Finset W).card < (atFives G x).card by rw [Finset.card_singleton]; exact next.2)
  exact ⟨t,(mem_atFives.mp mt).1,(mem_atFives.mp mt).2,fun e => off (by simp [e])⟩

include geo in
theorem orient_continuations (dp : G.degree p = 5) (px : G.Adj p x) (py : G.Adj p y)
    (cx : Continues G x) (cy : Continues G y) (ne : x ≠ y) (off : ¬ G.Adj x y) :
    ∃ d : G.Dart, d.fst = p ∧ Continues G (places R d (0 : Index 0)) ∧
      Continues G (places R d (3 : Index 0)) := by
  let d : G.Dart := ⟨(p,x),px⟩
  have num : G.degree d.fst = 0+5 := dp
  obtain ⟨i,ei⟩ := WheelNeighborhood.covers R d geo.cyclic num py
  change petal R d i = y at ei
  have start : petal R d (0 : Index 0) = x := rfl
  have choice : i = 2 ∨ i = 3 := by
    have ih : i ≠ 0 := by rintro rfl; exact ne (start.symm.trans ei)
    have no : ¬ (i = 0+1 ∨ 0 = i+1) := by
      intro step
      apply off
      rw [← ei,← start]
      exact (petal_edge_iff R d geo.cyclic num geo.triangular geo.triangle_facial _ _).mpr step
    fin_cases i <;> first | exact .inl rfl | exact .inr rfl |
      exact False.elim (ih rfl) | exact False.elim (no (by decide))
  rcases choice with rfl|rfl
  · exact ⟨d,rfl,cx,show Continues G (petal R d (2 : Index 0)) by rwa [ei]⟩
  refine ⟨WheelNeighborhood.around R d (3 : Index 0).val,
    WheelNeighborhood.around_fst R d _,?_,?_⟩
  · rw [places,petal_turn geo d num 3,neg_zero,add_zero,ei]
    exact cy
  rw [places,petal_turn geo d num 3,add_neg_cancel,start]
  exact cx

include geo in
theorem no_third (prune : Pruned G) (d : G.Dart) (num : G.degree d.fst = 0+5)
    (low : ¬ SeesEight G d.fst)
    (a : Continues G (places R d (0 : Index 0)))
    (b : Continues G (places R d (3 : Index 0))) (i : Index 0)
    (l : i ≠ 0) (r : i ≠ 3) : G.degree (places R d i) ≠ 5 := by
  intro hi
  let z := places R d (n := 0)
  have inj : Function.Injective z := fun _ _ e =>
    neg_injective (petal_injective R d geo.cyclic num e)
  have inside (j : Index 0) (h : G.degree (z j) = 5) : z j ∈ atFives G d.fst :=
    mem_atFives.mpr ⟨petal_adjacent _ _ _,h⟩
  let tri : Finset W := {z i,z 0,z 3}
  have sub : tri ⊆ atFives G d.fst := Finset.insert_subset (inside i hi)
    (Finset.insert_subset (inside _ a.1) (Finset.singleton_subset_iff.mpr (inside _ b.1)))
  have count : tri.card = 3 := by simp [tri,inj.eq_iff,l,r]
  obtain ⟨three,alt⟩ := prune _ num (count.symm.le.trans (Finset.card_le_card sub))
  obtain ⟨t,mt,leaf⟩ := alt.resolve_left low
  rw [← Finset.eq_of_subset_of_card_le sub (three.trans count.symm).le] at mt
  simp only [tri, Finset.mem_insert, Finset.mem_singleton] at mt
  have one : (atFives G t).card = 1 := by rw [leaf, Finset.card_singleton]
  rcases mt with rfl|rfl|rfl
  · have nbr : G.Adj (z i) (z 0) ∨ G.Adj (z i) (z 3) := by
      fin_cases i
      · exact False.elim (l rfl)
      · exact .inl (places_adj geo d num 0).symm
      · exact .inr (places_adj geo d num 2)
      · exact False.elim (r rfl)
      · exact .inl (places_adj geo d num 4)
    have none (j : Index 0) (dj : G.degree (z j) = 5) (adj : G.Adj (z i) (z j)) : False := by
      have m := mem_atFives.mpr ⟨adj,dj⟩
      rw [leaf,Finset.mem_singleton] at m
      exact (petal_adjacent R d (-j)).ne m.symm
    exact nbr.elim (none _ a.1) (none _ b.1)
  · exact Nat.not_succ_le_self 1 (a.2.trans_eq one)
  exact Nat.not_succ_le_self 1 (b.2.trans_eq one)

end
end FourColor.Augment.Local.Straight.Surround
