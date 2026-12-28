import MettapediaFourColor.StraightPoleReceiveFlanks

/-!
# At most two crowded senders at any heptagon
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

open GeometricWheelIndependentHats (seam)
open Fin.NatCast

open Port.Dual

include geo in
theorem two_senders (h : Guards R) (none : ¬OppositeWings G)
    (db : G.degree b = 7) {s : Finset W} (sends : ∀ a ∈ s, G.Adj b a ∧ Crowded G a) :
    s.card ≤ 2 := by
  classical
  rcases s.eq_empty_or_nonempty with empty|⟨a,ma⟩
  · simp [empty]
  obtain ⟨ab,c⟩ := sends a ma
  obtain ⟨d,rfl,rfl⟩ := present_end geo ab db
  have hub : G.degree d.fst = 2 + 5 := db
  let P := fun i : Index 2 => places R d i
  have hit := receive_flanks geo h none d hub
  obtain ⟨l,r,left,right⟩ := hit 1 c
  have only (i : Index 2) (m : Crowded G (P i)) : i = 1 ∨ i = 3 ∨ i = 6 := by
    obtain ⟨prev,next,_,_⟩ := hit i m
    have big := m.1
    fin_cases i
    · exact False.elim ((by decide : (7 : ℕ) ≠ 5) (big.symm.trans l))
    · exact .inl rfl
    · exact False.elim ((by decide : (7 : ℕ) ≠ 5) (big.symm.trans r))
    · exact .inr (.inl rfl)
    · exact False.elim (right prev)
    · exact False.elim (left next)
    exact .inr (.inr rfl)
  let j : Index 2 := if Crowded G (P 3) then 3 else 6
  have sub : s ⊆ {P 1, P j} := by
    intro x m
    obtain ⟨bx,xc⟩ := sends x m
    obtain ⟨i,ei⟩ := WheelNeighborhood.covers R d geo.cyclic hub bx
    have eq : P (-i) = x := by
      change petal R d (- -i) = x
      rw [neg_neg]
      exact ei
    simp only [Finset.mem_insert,Finset.mem_singleton]
    have ci : Crowded G (P (-i)) := eq.symm ▸ xc
    rw [← eq]
    rcases only _ ci with e|e|e
    · exact .inl (congrArg P e)
    · have yes : Crowded G (P 3) := e ▸ ci
      right
      rw [e,show j = 3 from ite_eq_left yes]
    have skip : ¬Crowded G (P 3) := by
      intro clash
      have six : Crowded G (P 6) := e ▸ ci
      exact (hit 6 six).2.2.1 (hit 3 clash).2.1
    right
    rw [e,show j = 6 from ite_eq_right skip]
  exact (Finset.card_le_card sub).trans (Finset.card_le_two)

end
end FourColor.Augment.Local.Straight.Surround
