import MettapediaFourColor.StraightPoleStripStart

/-!
# An exterior rule for two opposite pentagons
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

open Port.Dual.Moment ExceptionalCoreCollision Fin.NatCast

structure LastRules (R : Data G) : Prop where
  cov : Covered G
  stop : NoCap G
  alone : ApartBare G
  shut : NoStair R
  bad : ∀ v, 7 ≤ G.degree v → ¬Touch G v → ¬FitsRim R v
  balance : (Fives G).card + 6 * (LargeFaces G).card = (Directions G).card + 12
  across : ∀ {w} {l : Fin 6 → W}, G.degree w = 6 → RimAt R w l →
    ∀ j, G.degree (l (1+j)) = 5 → G.degree (l (2+j)) = 6 →
      G.degree (l (3+j)) = 6 → G.degree (l (4+j)) = 5 → False

variable (h : LastRules R)
include geo h

/-- At a hexagon touching a bare and a non-bare pentagon, the
two flanks at the non-bare pentagon must both be large. -/
theorem joint_flanks (hp : BareFive G p) (dq : G.degree q = 5)
    (tq : Touch G q) (zp : G.Adj z p) (zq : G.Adj z q) : JointAt G q ∧ JointAt G z := by
  have dz := bare_hex geo h.cov hp.1 hp.2 zp.symm
  obtain ⟨l,row,zero⟩ := RimAt.around geo dz zp
  have ne : p ≠ q := by rintro rfl; exact hp.2 tq
  have sep : ¬G.Adj p q := by
    intro e
    have := bare_hex geo h.cov hp.1 hp.2 e
    omega
  have lq : l 3 = q := by
    obtain ⟨j,rfl⟩ := row.covers zq
    have z₁ : G.Adj p (l 1) := zero ▸ (row.edge geo.triangular 0 : G.Adj (l 0) (l 1))
    have z₅ : G.Adj p (l 5) := zero ▸ (row.edge geo.triangular 5 : G.Adj (l 5) (l 0)).symm
    fin_cases j
    · exact (ne zero.symm).elim
    · exact (sep z₁).elim
    · exact (h.stop hp dq ne zp.symm z₁ (row.spoke 1) zq (row.edge geo.triangular 1)).elim
    · rfl
    · exact (h.stop hp dq ne zp.symm z₅ (row.spoke 5) zq (row.edge geo.triangular 4).symm).elim
    exact (sep z₅).elim
  subst p q
  have a1 : G.degree (l 1) = 6 := bare_hex geo h.cov hp.1 hp.2 (row.edge geo.triangular 0)
  have a5 : G.degree (l 5) = 6 := bare_hex geo h.cov hp.1 hp.2 (row.edge geo.triangular 5).symm
  have a2 : 7 ≤ G.degree (l 2) := by
    have := geo.minimum_degree (l 2)
    have u : G.degree (l 2) ≠ 5 := fun d =>
      h.stop hp d (row.dist.ne (by decide)) zp.symm (row.edge geo.triangular 0)
        (row.spoke 1) (row.spoke 2) (row.edge geo.triangular 1)
    have v : G.degree (l 2) ≠ 6 := fun d => h.across dz row 5 hp.1 a1 d dq
    omega
  have a4 : 7 ≤ G.degree (l 4) := by
    have := geo.minimum_degree (l 4)
    have u : G.degree (l 4) ≠ 5 := fun d =>
      h.stop hp d (row.dist.ne (by decide)) zp.symm (row.edge geo.triangular 5).symm
        (row.spoke 5) (row.spoke 4) (row.edge geo.triangular 4).symm
    have v : G.degree (l 4) ≠ 6 := fun d => h.across dz row 2 dq d a5 hp.1
    omega
  refine ⟨?_,⟨l 2,l 4,row.dist.ne (by decide),row.spoke 2,a2,row.spoke 4,a4⟩⟩
  exact ⟨l 2,l 4,row.dist.ne (by decide),(row.edge geo.triangular 2).symm,a2,
    row.edge geo.triangular 3,a4⟩

theorem bare_forces_joint (hp : BareFive G p) (dq : G.degree q = 5)
    (tq : Touch G q) (zp : G.Adj z p) (zq : G.Adj z q) : JointAt G q :=
  (joint_flanks geo h hp dq tq zp zq).1

end
end FourColor.Augment.Local.Straight.Surround
