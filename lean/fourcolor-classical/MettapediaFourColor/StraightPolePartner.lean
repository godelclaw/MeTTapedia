import MettapediaFourColor.StraightPoleTandem

/-!
# Bare pentagons sharing a neighbour determine a side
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


open Port.Dual.Moment

/-- Two distinct bare pentagons sharing a neighbour. -/
def Partner (G : SimpleGraph W) [G.LocallyFinite] (p q : W) :=
  BareFive G p ∧ BareFive G q ∧ p ≠ q ∧ ∃ x, G.Adj p x ∧ G.Adj q x

omit [Fintype W] in
theorem Partner.symm (e : Partner G p q) : Partner G q p := by
  obtain ⟨hp,hq,n,x,a,b⟩ := e
  exact ⟨hq,hp,n.symm,x,b,a⟩

include geo
theorem partner_side (cov : Covered G) (e : Partner G p q)
    {s : Fin 5 → W} (row : RimAt R p s) : ∃ i, G.Adj (s i) q ∧ G.Adj (s (i+1)) q := by
  obtain ⟨hp,hq,n,x,px,qx⟩ := e
  obtain ⟨a,xa,ha⟩ := sees cov hp.1 hp.2 px
  obtain ⟨y,_,py,xy,yq,_⟩ := paired_tips geo cov hp px hq n qx.symm xa ha.1
  rcases geo.triangle_facial p x y px xy py.symm with c|c
  · obtain ⟨i,rfl,rfl⟩ := row.account c
    exact ⟨i,yq,qx.symm⟩
  obtain ⟨i,rfl,rfl⟩ := row.account c
  exact ⟨i,qx.symm,yq⟩

theorem partner_apart (cov : Covered G) (e : Partner G p q)
    (f : Partner G p r) (diff : q ≠ r) (px : G.Adj p x)
    (xq : G.Adj x q) (xr : G.Adj x r) : False := by
  obtain ⟨a,xa,ha⟩ := sees cov e.1.1 e.1.2 px
  have two := near_two geo cov (bare_hex geo cov e.1.1 e.1.2 px) xa ha.1
  exact two.not_gt (Finset.two_lt_card_iff.mpr ⟨p,q,r,
    near_iff.mpr ⟨e.1,px.symm⟩,near_iff.mpr ⟨e.2.1,xq⟩,near_iff.mpr ⟨f.2.1,xr⟩,
    e.2.2.1,f.2.2.1,diff⟩)

theorem partner_places (cov : Covered G) (e : Partner G p q)
    (f : Partner G p r) (diff : q ≠ r) {s : Fin 5 → W} (row : RimAt R p s) :
    ∃ i j : Fin 5, j = i + 2 ∧ TwinSide G p (s i) (s (i+1)) ∧
      TwinSide G p (s j) (s (j+1)) := by
  obtain ⟨i,h,k⟩ := partner_side geo cov e row
  obtain ⟨j,l,m⟩ := partner_side geo cov f row
  have a : TwinSide G p (s i) (s (i+1)) := ⟨q,e.2.1,e.2.2.1,h,k⟩
  have b : TwinSide G p (s j) (s (j+1)) := ⟨r,f.2.1,f.2.2.1,l,m⟩
  have apart : ∀ i j : Fin 5, i = j ∨ i = j+1 ∨ j = i+1 ∨ j = i+2 ∨ i = j+2 := by decide
  rcases apart i j with u|u|u|u|u
  · exact (partner_apart geo cov e f diff (row.spoke j) (u ▸ h) l).elim
  · exact (partner_apart geo cov e f diff (row.spoke _) (u ▸ h) m).elim
  · exact (partner_apart geo cov e f diff (row.spoke _) k (u ▸ l)).elim
  · exact ⟨i,j,u,a,b⟩
  exact ⟨j,i,u,b,a⟩

end
end FourColor.Augment.Local.Straight.Surround
