import MettapediaFourColor.LocalPortDiamondWing

/-!
# Finding a cap from the five neighbours of a tip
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

/-- A diamond specified by ordinary adjacency. -/
structure Seam (G : SimpleGraph W) [G.LocallyFinite] (S : W → Prop)
    (x y h t : W) : Prop where
  free : S x ∧ S y ∧ S h ∧ S t
  degrees : G.degree x = 5 ∧ G.degree y = 5 ∧ G.degree h = 6 ∧ G.degree t = 6
  middle : G.Adj h t
  first : G.Adj h x ∧ G.Adj t x
  last : G.Adj h y ∧ G.Adj t y
  diff : x ≠ y

/-- Only one neighbour may have degree at least seven. -/
structure Exposed (G : SimpleGraph W) [G.LocallyFinite] (S : W → Prop) (y : W) : Prop where
  free : ∀ ⦃v⦄, G.Adj y v → G.degree v ≤ 6 → S v
  contact : ∃ v, G.Adj y v ∧ G.degree v = 5
  limit : ∀ ⦃a b⦄, G.Adj y a → G.Adj y b → a ≠ b → G.degree a ≤ 6 ∨ G.degree b ≤ 6

theorem Seam.flip (w : Seam G S x y h t) : Seam G S x y t h :=
  ⟨⟨w.free.1,w.free.2.1,w.free.2.2.symm⟩,
   ⟨w.degrees.1,w.degrees.2.1,w.degrees.2.2.symm⟩,
   w.middle.symm,w.first.symm,w.last.symm,w.diff⟩

theorem Seam.reverse (w : Seam G S x y h t) : Seam G S y x h t :=
  ⟨⟨w.free.2.1,w.free.1,w.free.2.2⟩,
   ⟨w.degrees.2.1,w.degrees.1,w.degrees.2.2⟩,w.middle,w.last,w.first,w.diff.symm⟩

theorem Seam.extend {s : W} (w : Seam G S x y h t) (cap : Cap G S s y)
    (hs : G.Adj h s) (ys : G.Adj y s) : Wing G S x y h t s :=
  ⟨w.free,w.degrees,w.middle,w.first,w.last,w.diff,cap,hs.symm,ys⟩

variable [Finite W] (geo : WheelGeometricDomain.Data R)
include geo

/-- Read h,t,c,d,s round y. A five at c or s already gives a
cap at t or h. Otherwise d must be five, with at least one of
c and s a six. No restriction is needed at the other tip x. -/
theorem Seam.find (w : Seam G S x y h t) (v : Exposed G S y) (f : Corner R y t h) :
    ∃ s, Wing G S x y h t s ∨ Wing G S x y t h s := by
  obtain ⟨z,row,a,b⟩ := RimAt.start geo w.degrees.2.1 f
  have hc : G.Adj h (z 4) := a ▸ (row.edge geo.triangular 4).symm
  have tc : G.Adj t (z 2) := b ▸ row.edge geo.triangular 1
  have sf (i) := v.free (row.spoke i)
  by_cases u : G.degree (z 2) = 5
  · exact ⟨t,.inl (w.extend ⟨w.free.2.2.2,w.degrees.2.2.2,
      z 2,sf _ (u.le.trans (by decide)),u,tc,row.spoke _⟩ w.middle w.last.2.symm)⟩
  by_cases q : G.degree (z 4) = 5
  · exact ⟨h,.inr (w.flip.extend ⟨w.free.2.2.1,w.degrees.2.2.1,
      z 4,sf _ (q.le.trans (by decide)),q,hc,row.spoke _⟩ w.middle.symm w.last.1.symm)⟩
  have mid : G.degree (z 3) = 5 := by
    obtain ⟨k,adj,deg⟩ := v.contact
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
  rcases v.limit (row.spoke 2) (row.spoke 4) (fun e => by have := row.dist e; contradiction)
    with small|small
  · have low := geo.minimum_degree (z 2)
    exact ⟨z 2,.inr (w.flip.extend ⟨sf _ small,by omega,
      z 3,sf _ (mid.le.trans (by decide)),mid,
      row.edge geo.triangular 2,row.spoke _⟩ tc (row.spoke _))⟩
  have low := geo.minimum_degree (z 4)
  exact ⟨z 4,.inl (w.extend ⟨sf _ small,by omega,
      z 3,sf _ (mid.le.trans (by decide)),mid,
    (row.edge geo.triangular 3).symm,row.spoke _⟩ hc (row.spoke _))⟩

theorem Seam.wing (w : Seam G S x y h t) (v : Exposed G S y) :
    ∃ s, Wing G S x y h t s ∨ Wing G S x y t h s := by
  rcases geo.triangle_facial y t h w.last.2.symm w.middle.symm w.last.1 with f|f
  · exact w.find geo v f
  obtain ⟨s,u⟩ := w.flip.find geo v f
  exact ⟨s,u.symm⟩

end Diamond

end
end FourColor.Augment.Local.Port.Dual.Moment
