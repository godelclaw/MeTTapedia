import MettapediaFourColor.LocalPortBelt

/-!
# Comparing spokes one step apart on the alternating rim

Start at the spoke to a five x. The next neighbour in the
rotation is a six v, then a five u. The two exits at v have
the count of ou since they end at adjacent fives. The source
of the increase is a spoke opposite x at the outer six.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Triple
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Triangle.Frame (write writes restore)
variable {W : Type} {G : SimpleGraph W} {p q : W → Ink} {x y u v s : W}
  {z : Fin 7 → W} {P : (W → Ink) → Prop}
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Wheel
variable {R : Data G} {h : W} {J Y : Fin 7 → W}
  {S : W → Prop} {r : Fin 6 → W} {e a b : G.Dart}
variable [G.LocallyFinite]

variable {o : W}

namespace Belt
variable (f : Belt R o)
include f

theorem transfer [Finite W] (geo : WheelGeometricDomain.Data R)
    {x v u : W} (a : Corner R o x v) (b : Corner R o v u) (five : G.degree x = 5) :
    ∃ (h : W) (r : Fin 6 → W) (row : RimAt R h r),
      r 1 = x ∧ r 2 = v ∧
      Dispatch R (band R o) (dart a.1) (dart b.2.1) (dart b.2.1) (dart (row.spoke 4)) := by
  obtain ⟨h,r,t,pair,m,r1,r2,t3,l,n⟩ := f.read geo a b five
  refine ⟨h,r,pair.row,r1,r2,?_⟩
  have pre : Lead R (band R o) (dart a.1) (dart (pair.row.spoke 1)) := by
    have link : G.Adj h x := r1 ▸ pair.row.spoke 1
    have e : dart link = dart (pair.row.spoke 1) := by
      apply SimpleGraph.Dart.ext
      exact Prod.ext rfl r1.symm
    rw [← e]
    exact .trans (.flip _) ((Lead.five (.inl a.1) five a.1.symm link.symm).trans (.flip _))
  have post : Lead R (band R o) (dart (m.row.spoke 3)) (dart b.2.1) := by
    have link : G.Adj o (t 3) := t3.symm ▸ b.2.1
    have e : dart b.2.1 = dart link := by
      apply SimpleGraph.Dart.ext
      exact Prod.ext rfl t3.symm
    rw [e]
    exact .trans (.flip _)
      ((Lead.five l.free l.degree (m.row.spoke 3).symm link.symm).trans (.flip _))
  have adj : G.Adj (t 3) (t 4) := m.row.edge geo.triangular 3
  have both := same (R := R) n l adj.symm (m.row.spoke 4) (m.row.spoke 3)
  exact .via pre (.next pair m) post (both.trans post)

variable [Fintype W] [DecidableEq W] {k : ℕ} [NeZero k] {l : Fin k → W}

omit f in
private theorem round (g : Fin k → ℤ) (step : ∀ i, g (i + 1 + 1) ≤ g i) (j : Fin k) :
    g (j + 1 + 1) = g j := by
  by_contra ne
  have lt : (∑ i, g (i + 1 + 1)) < ∑ i, g i :=
    Finset.sum_lt_sum (fun i _ => step i) ⟨j,Finset.mem_univ _,lt_of_le_of_ne (step j) ne⟩
  have eq : (∑ i, g (i + 1 + 1)) = ∑ i, g i :=
    Fintype.sum_equiv ((Equiv.addRight (1 : Fin k)).trans (Equiv.addRight 1)) _ _
      (fun _ => rfl)
  exact lt.ne eq

theorem constant (d : Blocked R (band R o) P) (c : RimAt R o l)
    (j : Fin k) (five : G.degree (l (j + 1 + 1)) = 5) :
    count P G o (l (j + 1 + 1)) = count P G o (l j) := by
  let g (i : Fin k) := if G.degree (l i) = 5 then count P G o (l i) else 0
  have same_deg (i : Fin k) (a : G.degree (l (i + 1 + 1)) = 5) : G.degree (l i) = 5 := by
    rcases f (c.order (i+1)) with ⟨_,w,_⟩|⟨w,_⟩
    · rcases f (c.order i) with ⟨t,_⟩|⟨_,u,_⟩
      · omega
      exact u
    omega
  have step (i : Fin k) : g (i + 1 + 1) ≤ g i := by
    by_cases h : G.degree (l (i + 1 + 1)) = 5
    · obtain ⟨y,r,row,_,_,send⟩ :=
        f.transfer d.atlas.geo (c.order (i+1)) (c.order i) h
      have u := send.grow d
      change 4 * count P G o (l (i + 1 + 1)) + count P G y (r 4) ≤
        2 * (count P G o (l i) + count P G o (l i)) at u
      have a : 0 ≤ count P G y (r 4) := nonneg
      simp only [g,ite_eq_left h,ite_eq_left (same_deg i h)]
      omega
    simp only [g,ite_eq_right h]
    split
    · exact nonneg
    exact le_rfl
  simpa only [g,ite_eq_left five,ite_eq_left (same_deg j five)] using round g step j

end Belt
end
end FourColor.Augment.Local.Port.Dual.Moment.Triple
