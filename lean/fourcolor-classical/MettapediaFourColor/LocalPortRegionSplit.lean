import MettapediaFourColor.LocalPortRegionExit

/-!
# Splitting a successful change into disjoint sides

The sum of two side labels records exactly the combined change
of matching. After taking a smaller side the difference is legal
because its endpoint is still the specified perfect matching.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry K)
  {F H M C : SimpleGraph V} {p : Face D → Ink} {i j k l x y : V}
variable {A B : Face D → F2}

theorem compose (D : Data K) (M : SimpleGraph V) (A B : Face D → F2) :
    move D (move D M A) B = move D M (A+B) := by
  ext i j
  simp only [move,exchange,sup_adj,sdiff_adj]
  by_cases e : K.Adj i j
  · let d : K.Dart := ⟨(i,j),e⟩
    have read (z : Face D → F2) :
        (free D z).Adj i j ↔ z (left D d) ≠ z (outer D d) := free_at d
    have bit : ∀ a b c d : F2, (a+c ≠ b+d) ↔
        (a ≠ b ∧ ¬ c ≠ d) ∨ (c ≠ d ∧ ¬ a ≠ b) := by decide +kernel
    simp only [read, Pi.add_apply, bit]
    tauto
  have off (z : Face D → F2) : ¬ (free D z).Adj i j := fun t => e t.1
  simp [off]

theorem remove (sub : side A ⊆ side B) :
    side (A+B) = side B \ side A := by
  ext u
  have imp (h : A u = 1) : B u = 1 :=
    (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))).2
  simp only [side,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,true_and,Pi.add_apply]
  exact (show ∀ x y : F2, (x = 1 → y = 1) → (x+y = 1 ↔ y = 1 ∧ ¬ x = 1)
    by decide +kernel) _ _ imp

theorem side_sum : side (A+B) ⊆ side A ∪ side B := by
  intro u
  simp only [side,Finset.mem_filter,Finset.mem_univ,true_and,Pi.add_apply,Finset.mem_union]
  exact (show ∀ x y : F2, x+y = 1 → x = 1 ∨ y = 1 by decide +kernel) _ _

theorem twice (A : Face D → F2) : A+A = 0 := by
  funext u
  exact (show ∀ x : F2, x+x = 0 by decide +kernel) (A u)

theorem stay : move D M 0 = M := by
  ext i j
  have off : ¬ (free D 0).Adj i j := by
    intro q
    exact (free_at (D := D) ⟨(i,j),q.1⟩).mp q rfl
  simp [move,exchange,off]

include sphere g in
theorem legal_move (m : Local.Full K M) : Legal D M B ↔ Local.Full K (move D M B) := by
  rw [legal_iff sphere g m]
  refine ⟨fun l => l.full m, fun h => ?_⟩
  have eq : exchange M (move D M B) = free D B := by
    ext i j
    simp only [move,exchange,sup_adj,sdiff_adj]
    tauto
  rw [← eq]
  exact difference m h

include sphere g in
theorem split_move (m : Local.Full K M) (l : Legal D M B)
    (a : Legal D M A) (sub : side A ⊆ side B) :
    Legal D (move D M A) (A+B) ∧ side (A+B) = side B \ side A ∧
    move D (move D M A) (A+B) = move D M B := by
  have eq : move D (move D M A) (A+B) = move D M B := by
    rw [compose,← add_assoc,twice,zero_add]
  rw [legal_move sphere g ((legal_move sphere g m).mp a),eq]
  exact ⟨(legal_move sphere g m).mp l, remove sub,rfl⟩


end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
