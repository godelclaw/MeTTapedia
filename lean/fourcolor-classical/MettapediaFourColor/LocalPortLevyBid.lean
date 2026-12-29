import MettapediaFourColor.LocalPortLevyFlanks

/-! # The two requests made by a bend in the middle of a long run -/

namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Levy
open SimpleGraph Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
open FourColor.Augment.Local.Port.Height.Flood (Fives)
open Straight.Surround Straight.Surround.LeafPay Wheel.Parallel Wheel.Parallel.Plate
open Curvature.Seam (Heavy Tips)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {s t : Finset W} {h p q x y z u v a b c e f j : W}
  [G.LocallyFinite] (geo : WheelGeometricDomain.Data R)
  {d : ℕ} [NeZero d] {r : Fin d → W}

def Short (G : SimpleGraph W) [G.LocallyFinite] (s : Finset W) (y q : W) :=
  G.degree y = 6 ∨ G.degree y = 7 ∧ Inside G s y q

/-- Two refusals with a shared edge. A seven must have a further marked
spoke across the edge it shares with the end five. -/
def Elbow (R : Data G) (s : Finset W) :=
  ∃ (p : W) (r : Fin 5 → W), p ∈ s ∧ RimAt R p r ∧ r 1 ∈ s ∧ r 4 ∈ s ∧
    Short G s (r 2) (r 1) ∧ Short G s (r 3) (r 4)

def Deferred (G : SimpleGraph W) [G.LocallyFinite] (s : Finset W) (p y z q : W) :=
  G.degree y ≤ 9 ∧ Heavy G y z ∧ (8 ≤ G.degree y → Tips G y z) ∧
    (G.degree y = 9 → fee G s y p q = 1)

/-- If both requests are deferred, both go to nines and receive
one half-unit apiece. -/
theorem match_deferred (a : Deferred G s p y z q) (b : Deferred G s p z y x) :
    2 ≤ fee G s y p q + fee G s z p x := by
  obtain ⟨dy,⟨z8,tz⟩,ty',py⟩ := a
  obtain ⟨dz,⟨y8,ty⟩,tz',pz⟩ := b
  have ly : G.degree y ≠ 8 := fun d => ty z8 d (ty' y8)
  have lz : G.degree z ≠ 8 := fun d => tz y8 d (tz' z8)
  rw [py (by omega),pz (by omega)]

variable [Fintype W]
include geo

theorem underpaid (sub : s ⊆ Fives G) (closed : Ray.Closed G s)
    (mp : p ∈ s) (mq : q ∈ s) (ny : y ∉ s) (nz : z ∉ s)
    (py : G.Adj p y) (pz : G.Adj p z) (pq : G.Adj p q) (qy : G.Adj q y)
    (yz : G.Adj y z) (hq : G.Adj h q) (nyh : h ≠ y)
    (first : Inside G s h q) (bump : Bump G p z) (small : fee G s y p q < 2) :
    Short G s y q ∨ Deferred G s p y z q := by
  have lo := closed mp py ny
  have endp := end_at geo py.symm yz pz nz
  by_cases dy : G.degree y = 6
  · exact .inl (.inl dy)
  by_cases second : Inside G s y q
  · by_cases seven : G.degree y = 7
    · exact .inl (.inr ⟨seven,second⟩)
    have f := double_inside geo sub mq nyh hq qy.symm first second
    simp [fee,endp,second,f,seven] at small
  have e : fee G s y p q = bid G s y p := by simp [fee,endp,second]
  rw [e] at small
  have cheap : G.degree y ≤ 9 ∧ Discount G s y p := by
    by_contra v
    simp [bid,show ¬ G.degree y ≤ 6 by omega,v] at small
  obtain ⟨hi,v,nv,yv,pv,u⟩ := cheap
  have ne : z ≠ q := by rintro rfl; contradiction
  rcases EndCount.two_facets geo py pz yz pq qy.symm ne pv yv with rfl|rfl
  · obtain ⟨a,b⟩ := u.resolve_left (not_not.mpr bump)
    exact .inr ⟨hi,a,b,fun nine => by
      have off : Discount G s y p := ⟨_,nz,yz,pz,u⟩
      simp [e,bid,nine,off]⟩
  contradiction

theorem adjacent_bids (sub : s ⊆ Fives G) (closed : Ray.Closed G s) (safe : ¬ Elbow R s)
    {r : Fin 5 → W} (o : RimAt R p r) (mp : p ∈ s)
    (l : r 1 ∈ s) (u : r 4 ∈ s) (a : r 2 ∉ s) (b : r 3 ∉ s)
    (left : Inside G s (r 0) (r 1)) (right : Inside G s (r 0) (r 4)) :
    2 ≤ bill G s (r 2) p + bill G s (r 3) p := by
  have t := o.edge geo.triangular
  have k := one l (o.spoke 2).symm (t 1).symm (o.spoke 1)
  have v := one u (o.spoke 3).symm (t 3) (o.spoke 4)
  apply le_trans _ (Nat.add_le_add k v)
  by_contra! no
  have aa := underpaid geo sub closed mp l a b (o.spoke 2) (o.spoke 3) (o.spoke 1)
    (t 1) (t 2) (t 0) (o.dist.ne (by decide)) left
    ⟨r 4,o.spoke 4,t 3,(Finset.mem_filter.mp (sub u)).2⟩ (by omega)
  have bb := underpaid geo sub closed mp u b a (o.spoke 3) (o.spoke 2) (o.spoke 4)
    (t 3).symm (t 2).symm (t 4).symm (o.dist.ne (by decide)) right
    ⟨r 1,o.spoke 1,(t 1).symm,(Finset.mem_filter.mp (sub l)).2⟩ (by omega)
  rcases aa with x|x <;> rcases bb with y|y
  · exact safe ⟨_,_,mp,o,l,u,x,y⟩
  · have := y.2.1.1
    rcases x with f|⟨f,_⟩ <;> omega
  · have := x.2.1.1
    rcases y with f|⟨f,_⟩ <;> omega
  exact no.not_ge (match_deferred x y)

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Levy
