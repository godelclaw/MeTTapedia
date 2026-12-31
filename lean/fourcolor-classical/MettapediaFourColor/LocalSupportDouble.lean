import MettapediaFourColor.LocalSupportMixed

/-!
# Two return systems may overlap inside a component
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Support
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24InducedHexCorridorTypes GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

attribute [local instance] Classical.propDecidable
open Region.Cut
variable {V : Type} {G F H M : SimpleGraph V} {S : V → Prop} {i j : V}

variable {d u : Sym2 V → Ink}

def flip (u : Sym2 V → Ink) : Sym2 V → Ink := fun e => Prod.swap (u e)

theorem flip_boundary (s : Boundary G u 0) : Boundary G (flip u) 0 := by
  intro i j k l ij ik il jk jl kl
  have t := congrArg Prod.swap (s i j k l ij ik il jk jl kl)
  simpa [flip,Prod.swap_add] using t

/-- Both systems of even degree use every common edge. A gap edge
may be used by at most one. Inside a circuit, overlap is free. -/
structure Joint (G F H : SimpleGraph V) (d u : Sym2 V → Ink) : Prop where
  a : Crossing G F H d
  b : Crossing G F H u
  outside : ∀ ⦃i j⦄, (G \ (F ⊔ H)).Adj i j → d s(i, j) = 0 ∨ u s(i, j) = 0

def paint (F H : SimpleGraph V) (d u : Sym2 V → Ink) := duet F H + (d + flip u)

theorem Joint.at_mark (jnt : Joint G F H d u) (f : F.Adj i j) (h : H.Adj i j) :
    paint F H d u s(i, j) = (1, 1) := by
  simp only [paint,flip,Pi.add_apply,(duet_zero ..).mpr ⟨f,h⟩,
    jnt.a.onMark f h,jnt.b.onMark f h]
  decide

variable [Fintype V] [DecidableRel G.Adj]

theorem Joint.trial (g : Geometry G) (m : Local.Full G F) (n : Local.Full G H)
    (jnt : Joint G F H d u) : Trial G F H (paint F H d u) := by
  have b := (duet_conserved g m n).add (jnt.a.closed.add (flip_boundary jnt.b.closed))
  refine ⟨by simpa only [zero_add,paint] using b,?_,?_⟩
  · intro i j e
    obtain ⟨f,h⟩ := not_or.mp (show ¬(F.Adj i j ∨ H.Adj i j) from e.2)
    simp only [paint,flip,Pi.add_apply,duet_read,ite_eq_right f,ite_eq_right h]
    rcases jnt.outside e with z|z
    · rcases jnt.b.bit e.1 with k|k <;> rw [z,k] <;> decide
    rcases jnt.a.bit e.1 with k|k <;> rw [z,k] <;> decide
  intro i j f h
  rw [jnt.at_mark f h]
  decide

theorem Joint.finish (g : Geometry G) (m : Local.Full G F) (n : Local.Full G H)
    (jnt : Joint G F H d u) (ok : ¬∃ i, Saturated F H (paint F H d u) i) :
    TaitColorable G :=
  (((jnt.trial g m n).exact g m n).mpr ok).finish g

/-- Project any opening at an adjacent edge. The resulting even
subgraph passes through the prescribed mark. -/
theorem crossing_at {x y : V} (g : Geometry G)
    (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f) (p : Partner G F H x y) :
    ∃ d, Crossing G F H d := by
  obtain ⟨v,_,xv,_,ne,_,_⟩ := arms g p.edge
  obtain ⟨f,q⟩ := all x v xv
  have live : f s(x,y) ≠ 0 := by
    intro z
    have e := (q.zero _ _ p.edge).mp z
    simp [p.edge.ne.symm,ne] at e
  obtain ⟨c,nz,d⟩ := (show ∀ a : Ink, ∃ c : Ink, c ≠ 0 ∧ a ≠ c by decide +kernel) (f s(x,y))
  refine ⟨_,⟨project q.sum c (1, 0) nz,?_,?_⟩⟩
  · intro i j _
    unfold part Bit
    split <;> simp
  intro i j a b
  simp [part,(p.shared i j).mp ⟨a,b⟩,live,d]

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Support
