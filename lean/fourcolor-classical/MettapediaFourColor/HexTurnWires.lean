import MettapediaFourColor.HexTurnJunction

/-!
# The changed sites and the two ends of a marked edge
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

def NoTriple (G : SimpleGraph V) (D : V → Prop) :=
  ∀ ⦃x y z⦄, D x → D y → D z → G.Adj x y → G.Adj y z → G.Adj z x → False

def Mark (l r : V → F2) (x : V) := l x ≠ r x

def Tip (G : SimpleGraph V) (l r : V → F2) (x : V) :=
  ∀ ⦃y z⦄, G.Adj x y → Mark l r y → G.Adj x z → Mark l r z → y = z

def EqualSides (R : Data G) (r : V → F2) (x y : V) :=
  ∃ u v, ExceptionalCoreOrientation.Corner R x y u ∧
    ExceptionalCoreOrientation.Corner R x v y ∧ r u = r v

theorem sides_at (a : RimAt R x z) (i : Fin 5) :
    EqualSides R r x (z i) ↔ r (z (i+4)) = r (z (i+1)) := by
  have b : ExceptionalCoreOrientation.Corner R x (z i) (z (i+4)) := by
    have e : i+4+1 = i := by omega
    simpa only [e] using a.order (i+4)
  refine ⟨?_,fun e => ⟨_,_,b,a.order i,e⟩⟩
  rintro ⟨u,v,c,d,h⟩
  rw [Plate.distinct_next R b c,corner_left_unique (a.order i) d,h]

variable [G.LocallyFinite]

theorem EqualSides.swap (tri : Triangular R) (a : EqualSides R r x y) :
    EqualSides R r y x := by
  obtain ⟨u,v,p,q,e⟩ := a
  exact ⟨v,u,Corner.rotate R tri (Corner.rotate R tri q),Corner.rotate R tri p,e.symm⟩

/-- Common hypotheses for branching changes. Degree bounds enter at
individual vertices, where only one of the two palettes needs them. -/
structure Web (G : SimpleGraph V) (l r : V → F2) : Prop where
  s : WeakField G l
  t : WeakField G r
  thin : NoTriple G (Mark l r)

structure Wires (G : SimpleGraph V) [G.LocallyFinite] (l r : V → F2) : Prop where
  s : WeakField G l
  t : WeakField G r
  deg : ∀ ⦃x⦄, Mark l r x → G.degree x = 5
  thin : NoTriple G (Mark l r)

theorem Wires.web (h : Wires G l r) : Web G l r := ⟨h.s,h.t,h.thin⟩

section
variable (geo : WheelGeometricDomain.Data R) (h : Web G l r)
include h

omit [G.LocallyFinite] in
theorem Web.fixed (dx : Mark l r x) (dy : Mark l r y) (a : G.Adj x y)
    (b : G.Adj y u) (d : G.Adj x u) : l u = r u :=
  Classical.byContradiction fun du => h.thin dx dy du a b d.symm

omit [G.LocallyFinite] in
theorem Web.opposite (dx : Mark l r x) (dy : Mark l r y) (a : G.Adj x y)
    (b : G.Adj y u) (d : G.Adj x u) : r x ≠ r y := by
  have fix := h.fixed dx dy a b d
  intro e
  have f : l x = l y := common_bit (Ne.symm dx) (e.symm ▸ Ne.symm dy)
  have v := h.s a b d.symm f
  rw [fix] at v
  exact dy (common_bit v.symm (h.t a b d.symm e).symm)

omit [G.LocallyFinite] in
theorem Web.edge (dx : Mark l r x)
    (a : G.Adj x u) (b : G.Adj u v) (d : G.Adj x v)
    (fu : l u = r u) (fv : l v = r v) : r u ≠ r v :=
  outside_edge h.t h.s (Ne.symm dx) a b d fu.symm fv.symm

include geo
theorem Web.far (dx : Mark l r x) (a : RimAt R x z) (dy : Mark l r (z 0)) :
    l (z 1) = r (z 1) ∧ l (z 4) = r (z 4) ∧
    (l (z 2) = r (z 2) ∨ l (z 3) = r (z 3)) := by
  have side := a.edge geo.triangular
  refine ⟨h.fixed dx dy (a.spoke 0) (side 0) (a.spoke 1),
    h.fixed dx dy (a.spoke 0) (side 4).symm (a.spoke 4),?_⟩
  exact or_iff_not_imp_left.mpr fun w => h.fixed dx w (a.spoke 2) (side 2) (a.spoke 3)

theorem Web.edges (dx : Mark l r x) (a : RimAt R x z) (i : Fin 5)
    (u : l (z i) = r (z i)) (v : l (z (i + 1)) = r (z (i + 1))) :
    r (z i) ≠ r (z (i+1)) :=
  h.edge dx (a.spoke _) (a.edge geo.triangular i) (a.spoke _) u v

theorem Web.stripe [Finite V] (dx : Mark l r x) (dy : Mark l r y)
    (e : G.Adj x y) : r x ≠ r y := by
  let _ : NeZero (G.degree x) := ⟨(lt_of_lt_of_le (by decide : 0 < 5) (geo.minimum_degree x)).ne'⟩
  obtain ⟨z,a,rfl⟩ := RimAt.around geo (k := G.degree x) rfl e
  exact h.opposite dx dy e (a.edge geo.triangular 0) (a.spoke _)

theorem Web.old_stripe [Finite V] (dx : Mark l r x) (dy : Mark l r y)
    (e : G.Adj x y) : l x ≠ l y := by
  intro b
  exact h.stripe geo dx dy e (common_bit dx (b.symm ▸ dy))

end

variable (geo : WheelGeometricDomain.Data R) (h : Wires G l r)
include h

theorem Wires.fixed (dx : Mark l r x) (dy : Mark l r y) (a : G.Adj x y)
    (b : G.Adj y u) (d : G.Adj x u) : l u = r u :=
  h.web.fixed dx dy a b d

theorem Wires.opposite (dx : Mark l r x) (dy : Mark l r y) (a : G.Adj x y)
    (b : G.Adj y u) (d : G.Adj x u) : r x ≠ r y :=
  h.web.opposite dx dy a b d

theorem Wires.edge (dx : Mark l r x)
    (a : G.Adj x u) (b : G.Adj u v) (d : G.Adj x v)
    (fu : l u = r u) (fv : l v = r v) : r u ≠ r v :=
  h.web.edge dx a b d fu fv

include geo
theorem Wires.far (dx : Mark l r x) (a : RimAt R x z) (dy : Mark l r (z 0)) :
    l (z 1) = r (z 1) ∧ l (z 4) = r (z 4) ∧
    (l (z 2) = r (z 2) ∨ l (z 3) = r (z 3)) :=
  h.web.far geo dx a dy

theorem Wires.edges (dx : Mark l r x) (a : RimAt R x z) (i : Fin 5)
    (u : l (z i) = r (z i)) (v : l (z (i + 1)) = r (z (i + 1))) :
    r (z i) ≠ r (z (i+1)) :=
  h.web.edges geo dx a i u v

theorem Wires.stripe [Finite V] (dx : Mark l r x) (dy : Mark l r y)
    (e : G.Adj x y) : r x ≠ r y :=
  h.web.stripe geo dx dy e

theorem Wires.old_stripe [Finite V] (dx : Mark l r x) (dy : Mark l r y)
    (e : G.Adj x y) : l x ≠ l y :=
  h.web.old_stripe geo dx dy e

end
end FourColor.HexTurn
