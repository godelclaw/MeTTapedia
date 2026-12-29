import MettapediaFourColor.LocalPortTollStarsSeen
import MettapediaFourColor.LocalPortTollCrown
import MettapediaFourColor.StraightRelayGap
import MettapediaFourColor.StraightPoleSolo

/-!
# Two separated fives on a low arc of a seven
-/
namespace FourColor.Augment.Local.Straight.Surround.Toll
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Dual.Moment Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

open Port.Wheel.Parallel Plate
variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

theorem small {d : ℕ} (h : min d 7 ≠ 7) : d ≤ 6 := by omega

theorem seven {r : Fin 7 → W} (geo : WheelGeometricDomain.Data R)
    (closed : ¬Supplies R) (dx : G.degree x = 7) (a : RimAt R x r)
    (p : G.degree (r 0) = 5) (m : G.degree (r 1) = 6) (n : G.degree (r 2) ≤ 6)
    (run : (G.degree (r 3) = 6 ∧ G.degree (r 4) = 5) ∨
      (G.degree (r 3) ≤ 6 ∧ (G.degree (r 2) = 6 ∨ G.degree (r 3) = 6) ∧
        G.degree (r 4) = 6 ∧ G.degree (r 5) = 5)) : False := by
  have two := geo.minimum_degree (r 2)
  have three := geo.minimum_degree (r 3)
  apply closed
  rcases run with ⟨l,q⟩|⟨j,side,l,q⟩
  · rcases (by omega : G.degree (r 2) = 5 ∨ G.degree (r 2) = 6) with b|b
    · exact Direct.front ⟨_,InnerFive.repair,InnerFive.supply geo a dx p m b l q⟩
    exact Direct.front ⟨_,InnerSix.repair,InnerSix.supply geo a dx p m b l q⟩
  by_cases b : G.degree (r 2) = 5
  · exact Direct.front ⟨_,FarFive.repair,FarFive.supply geo a dx p m b (by omega) l q⟩
  have m' : G.degree (r 2) = 6 := by omega
  by_cases f : G.degree (r 3) = 5
  · exact Direct.back ⟨_,FarFive.repair,
      FarFive.supply (reflect_geo geo) (rev a 5) dx q l f m' m p⟩
  exact Direct.front ⟨_,FarSix.repair,FarSix.supply geo a dx p m m' (by omega) l q⟩

def NoDiamond (R : Data G) : Prop :=
  ∀ ⦃v⦄ ⦃l : Fin 6 → W⦄, RimAt R v l →
    G.degree (l 0) = 5 → G.degree (l 1) = 6 → G.degree (l 2) = 5 → False

omit [Finite W] in
theorem six [Fintype W] {r : Fin 6 → W} (geo : WheelGeometricDomain.Data R)
    (rules : StripRules R) (diamond : NoDiamond R) (dx : G.degree x = 6) (a : RimAt R x r)
    (p : G.degree (r 0) = 5) (m : G.degree (r 1) = 6)
    (run : G.degree (r 2) = 5 ∨ (G.degree (r 2) = 6 ∧
      (G.degree (r 3) = 5 ∨ (G.degree (r 3) = 6 ∧ G.degree (r 4) = 5)))) : False := by
  rcases run with t|⟨n,(t|⟨l,q⟩)⟩
  · exact diamond a p m t
  · exact rules.across dx a 5 p m n t
  have only (z) (e : G.Adj x z) (high : 7 ≤ G.degree z) : z = r 5 := by
    obtain ⟨i,rfl⟩ := a.covers e
    fin_cases i
    · exact False.elim ((by decide : ¬7 ≤ 5) (p ▸ high))
    · exact False.elim ((by decide : ¬7 ≤ 6) (m ▸ high))
    · exact False.elim ((by decide : ¬7 ≤ 6) (n ▸ high))
    · exact False.elim ((by decide : ¬7 ≤ 6) (l ▸ high))
    · exact False.elim ((by decide : ¬7 ≤ 5) (q ▸ high))
    exact rfl
  obtain ⟨z,e,h⟩ := rules.cov p (a.spoke 0).symm dx.le
  have f : 7 ≤ G.degree (r 5) := only z e h ▸ h
  obtain ⟨u,v,ne,xu,hu,xv,hv⟩ := rules.guard f (a.edge geo.triangular 5) (a.spoke 5).symm
    (a.edge geo.triangular 4).symm (a.spoke 0) (a.spoke 4)
    (a.dist.ne (by decide)) p dx.le q
  exact ne ((only _ xu hu).trans (only _ xv hv).symm)

end

end FourColor.Augment.Local.Straight.Surround.Toll
