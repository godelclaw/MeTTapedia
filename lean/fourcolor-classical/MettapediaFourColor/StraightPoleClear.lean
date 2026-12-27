import MettapediaFourColor.StraightPoleCharge

/-!
# Isolated large pairs preclude a crowded exterior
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

theorem not_crowded (pairs : PairedOnly G) : ¬CrowdedHigh G := by
  rintro ⟨X,⟨a,m⟩,t⟩
  obtain ⟨deg,_,b,c,bc,p,q⟩ := t a m
  have side {v} (h : CloseTo G X a v) : PartnerOf G a v := by
    refine ⟨h.2.1.symm,(t v h.1).1,?_⟩
    rcases h.2.2 with edge|⟨u,i,j⟩
    · exact ⟨.cons edge .nil,by simp⟩
    exact ⟨.cons i (.cons j .nil),by simp⟩
  exact pairs a deg ⟨b,c,side p,side q,bc⟩

end
end FourColor.Augment.Local.Straight.Surround
