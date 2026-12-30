import MettapediaFourColor.HexTurnFlanks

/-!
# Where incompatible ends must meet
-/
namespace FourColor.HexTurn
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open FourColor.Augment.Local.Port.Wheel.Parallel
open FourColor.Augment.Local.Port.Dual.Moment
open FourColor.Augment.Local.Port.Dual
open Fin.NatCast
variable {V : Type} {G : SimpleGraph V} {R : Data G}
  {l r p q : V → F2} {x y u v : V} {z : Fin 5 → V} {c : F2}

def OverlapAt (l r : V → F2) (x : V) := Mark l r x ∧ r x = 1

/-- Only neighbours with different flanks count at an overlap. -/
def IncomingGap (R : Data G) (l r : V → F2) (x y : V) :=
  G.Adj x y ∧ Gap l r y ∧ ¬ EqualSides R r x y

def CollisionAt (R : Data G) [G.LocallyFinite] (l r : V → F2) (x : V) :=
  6 ≤ G.degree x ∧ OverlapAt l r x ∧ ∃ y u, y ≠ u ∧ IncomingGap R l r x y ∧
    IncomingGap R l r x u ∧
    (Odd (G.degree x) → ∃ v, v ≠ y ∧ v ≠ u ∧ IncomingGap R l r x v)

variable [G.LocallyFinite] [Finite V] (geo : WheelGeometricDomain.Data R)
  (h : Web G l r) (low : PentagonalGaps G l r)
include geo h

theorem Web.enters (dx : OverlapAt l r x) (m : DifferentFlanks R l r x y)
    (e : G.Adj x y) : IncomingGap R l r x y :=
  ⟨e,⟨m.1,common_bit (h.stripe geo dx.1 m.1 e)
    (fun p => one_ne_zero (dx.2.symm.trans p))⟩,m.2⟩

theorem Web.third (dx : OverlapAt l r x) (n : y ≠ u) (a : IncomingGap R l r x y)
    (b : IncomingGap R l r x u) (odd : Odd (G.degree x)) :
    ∃ v, v ≠ y ∧ v ≠ u ∧ IncomingGap R l r x v := by
  let _ : NeZero (G.degree x) := ⟨(lt_of_lt_of_le (by decide : 0 < 5) (geo.minimum_degree x)).ne'⟩
  obtain ⟨z,o,rfl⟩ := RimAt.around geo (k := G.degree x) rfl a.1
  obtain ⟨j,rfl⟩ := o.covers b.1
  obtain ⟨k,d,e,f⟩ := third_turn (f := fun i => DifferentFlanks R l r x (z i))
    (i := 0) (j := j) odd (h.turns geo.triangular dx.1 o)
    ⟨a.2.1.1,a.2.2⟩ ⟨b.2.1.1,b.2.2⟩ (fun t => n (congrArg z t))
  exact ⟨z k,o.dist.ne e,o.dist.ne f,h.enters geo dx d (o.spoke k)⟩

include low

theorem Web.collision (a : Arrow R l r y x) (b : Arrow R l r u x) (n : y ≠ u) :
    CollisionAt R l r x := by
  have large : G.degree x ≠ 5 := by
    intro five
    exact h.distinct_sides geo five a.2.1 a.1 b.1 a.2.2.1.symm b.2.2.1.symm n
      (a.2.2.2.symm.trans b.2.2.2)
  have nz : r x ≠ 0 := fun z => large (low a.2.1 z)
  have dx : OverlapAt l r x := ⟨a.2.1,common_bit (Ne.symm nz) zero_ne_one⟩
  have enter ⦃v⦄ (e : Arrow R l r v x) : IncomingGap R l r x v :=
    h.enters geo dx ⟨e.1,fun k => nz (e.2.2.2.mpr k)⟩ e.2.2.1.symm
  have minimum := geo.minimum_degree x
  exact ⟨by omega,dx,y,u,n,enter a,enter b,h.third geo dx n (enter a) (enter b)⟩

/-- If two gap ends can meet, their paths must converge at a large
overlap. An odd-degree overlap needs at least three incoming gaps. -/
theorem Web.single (safe : ∀ i, ¬ CollisionAt R l r i) : SingleEnd G l r := by
  intro i j d t path g u
  have seg : SectionOf G l r i (Downstream R l r i) :=
    downstream_section (fun _ _ => h.oriented geo)
      (fun _ _ z k e => h.source geo (low e.2.1 z) z k e)
      (fun _ _ _ a b => Classical.byContradiction fun n => safe _ (h.collision geo low a b n))
      d.1 d.2 t
  apply seg.unique _ g.2 u
  clear g u
  induction path with
  | refl => exact seg.start
  | tail _ e ih => exact seg.stays ih e.2.2 e.2.1

end
end FourColor.HexTurn
