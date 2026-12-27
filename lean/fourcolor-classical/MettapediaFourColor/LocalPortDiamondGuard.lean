import MettapediaFourColor.LocalPortDiamondSpine

/-!
# A terminal pentagon forces the cyclic order of its two large neighbours
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Diamond

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {x y h t : W} {b : Fin 8 → W} {p q : W → Ink}
variable [G.LocallyFinite] {S : W → Prop} {P : (W → Ink) → Prop}
  {r : Fin 6 → W}

def Coupled (G : SimpleGraph W) [G.LocallyFinite] (y : W) :=
  G.degree y = 5 ∧ ∃ v, G.Adj y v ∧ G.degree v = 5

def Guard (R : Data G) (y h t : W) :=
  ∃ z : Fin 5 → W, RimAt R y z ∧ ((z 0 = h ∧ z 1 = t) ∨ (z 0 = t ∧ z 1 = h)) ∧
    7 ≤ G.degree (z 2) ∧ G.degree (z 3) = 5 ∧ 7 ≤ G.degree (z 4)

theorem Guard.flip (g : Guard R y h t) : Guard R y t h := by
  obtain ⟨z,row,m,k⟩ := g
  exact ⟨z,row,m.symm,k⟩

def NoFifth (G : SimpleGraph W) [G.LocallyFinite] (y t : W) :=
  ∀ v, G.Adj y v → G.Adj t v → G.degree v ≠ 5

variable [Finite W] (geo : WheelGeometricDomain.Data R)
include geo

theorem Seam.guard_order (w : Seam G S x y h t) (f : Corner R y t h)
    (coupled : Coupled G y) (free : ∀ ⦃v⦄, G.Adj y v → G.degree v ≤ 6 → S v)
    (stop : ¬Exposed G S y) (left : NoFifth G y h) (right : NoFifth G y t) :
    Guard R y h t := by
  obtain ⟨z,row,a,b⟩ := RimAt.start geo w.degrees.2.1 f
  have hc : G.Adj h (z 4) := a ▸ (row.edge geo.triangular 4).symm
  have tc : G.Adj t (z 2) := b ▸ row.edge geo.triangular 1
  have u := right _ (row.spoke 2) tc
  have q := left _ (row.spoke 4) hc
  have mid : G.degree (z 3) = 5 := by
    obtain ⟨k,adj,deg⟩ := coupled.2
    obtain ⟨i,rfl⟩ := row.covers adj
    fin_cases i
    · change G.degree (z 0) = 5 at deg
      rw [a,w.degrees.2.2.1] at deg
      contradiction
    · change G.degree (z 1) = 5 at deg
      rw [b,w.degrees.2.2.2] at deg
      contradiction
    · exact (u deg).elim
    · exact deg
    exact (q deg).elim
  have large (lo : G.degree (z 2) ≤ 6 ∨ G.degree (z 4) ≤ 6) : False := by
    apply stop
    refine ⟨free,coupled.2,?_⟩
    have d0 : G.degree (z 0) = 6 := a.symm ▸ w.degrees.2.2.1
    have d1 : G.degree (z 1) = 6 := b.symm ▸ w.degrees.2.2.2
    have only (i : Fin 5) (d : ¬G.degree (z i) ≤ 6) :
        i = 2 ∨ i = 4 := by
      fin_cases i
      · exact (d d0.le).elim
      · exact (d d1.le).elim
      · exact .inl rfl
      · exact (d (mid.le.trans (by decide : 5 ≤ 6))).elim
      exact .inr rfl
    intro m n ma na ne
    obtain ⟨i,rfl⟩ := row.covers ma
    obtain ⟨j,rfl⟩ := row.covers na
    by_contra no
    obtain ⟨mi,mj⟩ := not_or.mp no
    rcases only i mi with rfl|rfl <;> rcases only j mj with rfl|rfl
    · exact ne rfl
    · exact lo.elim mi mj
    · exact lo.elim mj mi
    exact ne rfl
  obtain ⟨v,k⟩ := not_or.mp large
  exact ⟨z,row,.inl ⟨a,b⟩,Nat.lt_of_not_ge v,mid,Nat.lt_of_not_ge k⟩

theorem Seam.guard (w : Seam G S x y h t)
    (coupled : Coupled G y) (free : ∀ ⦃v⦄, G.Adj y v → G.degree v ≤ 6 → S v)
    (stop : ¬Exposed G S y) (left : NoFifth G y h) (right : NoFifth G y t) :
    Guard R y h t := by
  rcases geo.triangle_facial y t h w.last.2.symm w.middle.symm w.last.1 with f|f
  · exact w.guard_order geo f coupled free stop left right
  exact (w.flip.guard_order geo f coupled free stop right left).flip

end Diamond

end
end FourColor.Augment.Local.Port.Dual.Moment
