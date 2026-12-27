import MettapediaFourColor.StraightPoleLoadBound

/-!
# A forest needs four distinct large vertices with a gap
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

open Port.Height.Flood

open Classical in
def gaps (G : SimpleGraph W) [Fintype W] [G.LocallyFinite] :=
  (LargeFaces G).filter (Unpaid G)

variable [Fintype W]

theorem few_gaps (few : (gaps G).card ≤ 3) : (∑ v ∈ LargeFaces G, loadAt G v) < 12 := by
  classical
  have low (v : W) : loadAt G v ≤ if Unpaid G v then 3 else 0 := by
    unfold loadAt
    split
    next t =>
      have h := t.1
      unfold capacity
      omega
    exact le_rfl
  have b := Finset.sum_le_sum (s := LargeFaces G) fun v _ => low v
  rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul] at b
  have e : (LargeFaces G).filter (Unpaid G) = gaps G := by
    ext x
    simp [gaps]
  rw [e] at b
  omega

theorem gaps_empty (avoid : ∀ v, G.degree v ≤ 7 ∨ 16 ≤ G.degree v) : gaps G = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v m
  have t := (Finset.mem_filter.mp m).2
  have h := avoid v
  have l := t.1
  have r := t.2.1
  omega

theorem holes_empty (geo : WheelGeometricDomain.Data R) (cov : Covered G)
    (short : NoShort G) : holes G = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p m
  obtain ⟨i,t⟩ := Finset.mem_filter.mp m
  exact t (touching geo cov short (Finset.mem_filter.mp i).2)

end
end FourColor.Augment.Local.Straight.Surround
