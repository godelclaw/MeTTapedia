import MettapediaFourColor.StraightPoleEndBudget

/-!
# An independent selection meets each low pentagon component at most once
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

namespace EndCount
open scoped Classical
variable {s I : Finset W}

omit [Fintype W] in
theorem reach (rule : Closes G)
    (connected : (G.induce (s : Set W)).Preconnected)
    (five : ∀ x ∈ s, G.degree x = 5) (quiet : ∀ x ∈ s, ¬ SeesEight G x)
    (ps : p ∈ s) (cp : Continues G p) (qs : q ∈ s) (cq : Continues G q) :
    p = q ∨ G.Adj p q := by
  let region := s.filter fun x => x = p ∨ G.Adj p x ∨
    (¬ Continues G x ∧ ∃ u ∈ s, G.Adj p u ∧ G.Adj u x)
  have covers : s ⊆ region := by
    refine contained_of_closed connected region ps
      (Finset.mem_filter.mpr ⟨ps,.inl rfl⟩) ?_
    intro x xs xm y ys xy
    refine Finset.mem_filter.mpr ⟨ys,?_⟩
    by_cases back : y = p
    · exact .inl back
    right
    rcases (Finset.mem_filter.mp xm).2 with rfl|e|⟨inactive,u,us,pu,ux⟩
    · exact .inl xy
    · by_cases cy : Continues G y
      · exact .inl (rule _ (five x xs) (quiet x xs) _ _ e.symm xy cp cy (Ne.symm back))
      exact .inr ⟨cy,x,xs,e,xy⟩
    have same : y = u := by
      by_contra diff
      exact inactive ⟨five x xs,Finset.one_lt_card_iff.mpr ⟨y,u,
        mem_atFives.mpr ⟨xy,five y ys⟩,mem_atFives.mpr ⟨ux.symm,five u us⟩,diff⟩⟩
    exact .inl (same.symm ▸ pu)
  rcases (Finset.mem_filter.mp (covers qs)).2 with e|e|⟨off,_⟩
  · exact .inl e.symm
  · exact .inr e
  exact False.elim (off cq)

theorem one_per_cluster (rule : Closes G) (sub : I ⊆ low G)
    (sep : Separate G I) (connected : (G.induce (s : Set W)).Preconnected)
    (five : ∀ x ∈ s, G.degree x = 5) (quiet : ∀ x ∈ s, ¬ SeesEight G x) :
    (s ∩ I).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p ps q qs
  obtain ⟨sp,ip⟩ := Finset.mem_inter.mp ps
  obtain ⟨sq,iq⟩ := Finset.mem_inter.mp qs
  exact (reach rule connected five quiet sp (mem_low.mp (sub ip)).1
    sq (mem_low.mp (sub iq)).1).resolve_right (sep p ip q iq)


end EndCount

end
end FourColor.Augment.Local.Straight.Surround
