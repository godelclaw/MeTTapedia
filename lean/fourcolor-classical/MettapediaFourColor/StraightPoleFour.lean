import MettapediaFourColor.StraightPoleBudget

/-!
# Four steps suffice to rule out an uncovered pentagon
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

theorem Separated.free (h : Separated G 4) : NoTriangle G :=
  fun v a => (h v a).weaken (by decide : 3 ≤ 4)

theorem FanDistance.via {v a b p : W} (h : FanDistance G v 4)
    (u : PartnerOf G v a) (w : PartnerOf G v b)
    (f : G.Walk p a) (g : G.Walk p b) (l : f.length ≤ 2) (m : g.length ≤ 2) : a = b :=
  h a b u w ⟨f.reverse.append g,by rw [Walk.length_append,Walk.length_reverse]; omega⟩

theorem Separated.clear (h : Separated G 4) : ¬CrowdedHigh G := by
  rintro ⟨Y,⟨a,m⟩,t⟩
  obtain ⟨d,_,b,c,bc,p,q⟩ := t a m
  have side {v} (s : CloseTo G Y a v) : ∃ f : G.Walk a v, f.length ≤ 2 := by
    rcases s.2.2 with edge|⟨u,i,j⟩
    · exact ⟨.cons edge .nil,by simp⟩
    exact ⟨.cons i (.cons j .nil),by simp⟩
  obtain ⟨f,l⟩ := side p
  obtain ⟨g,n⟩ := side q
  exact bc ((h a d).via ⟨p.2.1.symm,(t b p.1).1,f,by omega⟩
    ⟨q.2.1.symm,(t c q.1).1,g,by omega⟩ f g l n)

theorem Separated.touch [Finite W] (h : Separated G 4)
    (geo : WheelGeometricDomain.Data R) (cov : Covered G)
    (five : G.degree x = 5) : Touch G x := by
  classical
  by_contra bare
  obtain ⟨z,t,skip,link⟩ := ring geo cov five bare
  have c := ring_branch z (fun i => (t i).1) skip (by
    intro i ne
    obtain ⟨a,b,l,m,n⟩ := link i
    exact ⟨ne,(t _).1,.cons l (.cons m (.cons n .nil)),by simp⟩)
  obtain ⟨v,m⟩ := c.1
  obtain ⟨d,a,b,u,w,ne,i,j⟩ := c.2 v m
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp i
  obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp j
  obtain ⟨y,e,f⟩ := (t k).2.2.2
  obtain ⟨z,g,r⟩ := (t l).2.2.2
  exact ne ((h v d).via u w (.cons e (.cons f .nil)) (.cons g (.cons r .nil))
    (by simp) (by simp))

end
end FourColor.Augment.Local.Straight.Surround
