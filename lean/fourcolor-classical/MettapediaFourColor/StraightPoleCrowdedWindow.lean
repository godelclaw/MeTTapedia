import MettapediaFourColor.StraightPoleDispersed

/-!
# Geometric supply from crowded links without fixing the other degrees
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

variable {c d u : W}

open Port.Wheel Parallel.Ternary.Window Fin.NatCast
variable {n : ℕ}

include geo in
theorem two_runs_window (d : G.Dart) (hub : G.degree d.fst = 8) (j : Index 3)
    (low : ∀ i : Index 3, i ≠ 0 → i ≠ 4 → G.degree (petal R d (-(j+i))) = 5) :
    HasWindow R := by
  apply rotate_window geo d hub twoRuns twoRuns_works j
  intro i
  fin_cases i <;> first | exact .inl rfl | exact .inr (low _ (by decide) (by decide))

include geo in
theorem short_window (d : G.Dart) (hub : G.degree d.fst = 6) (j : Index 1)
    (low : ∀ i : Index 1, 1 ≤ i.val → i.val ≤ 3 → G.degree (petal R d (-(j+i))) = 5) :
    HasWindow R := by
  apply rotate_window geo d hub shortFan shortFan_works j
  intro i
  fin_cases i <;> first | exact .inl rfl | exact .inr (low _ (by decide) (by decide))

include geo in
theorem four_window (d : G.Dart) (hub : G.degree d.fst = 7) (j : Index 2)
    (low : ∀ i : Index 2, 1 ≤ i.val → i.val ≤ 4 → G.degree (petal R d (-(j+i))) = 5) :
    HasWindow R := by
  apply rotate_window geo d hub fourFan fourFan_works j
  intro i
  fin_cases i <;> first | exact .inl rfl | exact .inr (low _ (by decide) (by decide))

include geo in
theorem crowded_window (size : 6 ≤ G.degree v) (small : G.degree v ≤ 8)
    (crowded : ∀ i j, G.Adj v i → G.Adj v j → i ≠ j → G.degree i = 5 ∨ G.degree j = 5) :
    HasWindow R := by
  obtain ⟨x,e,rest⟩ : ∃ x, G.Adj v x ∧ ∀ i, G.Adj v i → i ≠ x → G.degree i = 5 := by
    by_cases h : ∃ x, G.Adj v x ∧ G.degree x ≠ 5
    · obtain ⟨x,e,bad⟩ := h
      exact ⟨x,e,fun i a n => (crowded _ _ a e n).resolve_right bad⟩
    obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := v)).mp (by omega)
    exact ⟨x,e,fun i a _ => Classical.byContradiction (fun n => h ⟨i,a,n⟩)⟩
  let d : G.Dart := ⟨(v,x),e⟩
  have read {m : ℕ} (width : G.degree v = m+5) (i : Index m) (ne : i ≠ 0) :
      G.degree (petal R d (-(0+i))) = 5 := by
    rw [zero_add]
    apply rest _ (petal_adjacent R d _)
    intro eq
    have same := petal_injective R d geo.cyclic (n := m) width
      (show petal R d (-i) = petal R d 0 from eq)
    exact ne (by simpa using same)
  rcases (show G.degree v = 6 ∨ G.degree v = 7 ∨ G.degree v = 8 by omega) with a|a|a
  · exact short_window geo d a 0 fun i hi _ => read a i (by rintro rfl; exact Nat.not_succ_le_zero _ hi)
  · exact four_window geo d a 0 fun i hi _ => read a i (by rintro rfl; exact Nat.not_succ_le_zero _ hi)
  exact two_runs_window geo d a 0 fun i ne _ => read a i ne

end
end FourColor.Augment.Local.Straight.Surround
