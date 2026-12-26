import MettapediaFourColor.LocalPortJunctionDecision
import MettapediaFourColor.LocalPortPhaseFlow

/-!
# Count the primal vertices touched by each connected piece

Take the union of the boundaries of one group of faces, keeping
isolated primal vertices. The complementary faces admit a bit
colouring precisely when each of these components has even order.
This criterion places no restriction on the lengths of the faces.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}
  {d : Fin 6 → G.Dart} {i j : Fin 6} (g : Geometry G)

open Layer.Bend LowFaces
open Phase.Region.Splice Phase.Region.Splice.Barrier
variable {v : Fin 8 ↪ V} (b : Joined G (around D) v)
  {x y z : Face D}

variable {r : V → F2} {W : Finset V}

variable {S A : Face D → Prop} {a c k : Face D → F2}

def traceEdges (D : Data G) (A : Face D → Prop) : SimpleGraph V where
  Adj i j := ∃ e : G.Adj i j, A (left D ⟨(i,j),e⟩) ∨ A (left D ⟨(j,i),e.symm⟩)
  symm := ⟨fun _ _ h => ⟨h.choose.symm,h.choose_spec.symm⟩⟩
  loopless := ⟨fun _ h => h.choose.ne rfl⟩

theorem sub (D : Data G) (A : Face D → Prop) : traceEdges D A ≤ G :=
  fun _ _ h => h.choose

theorem outside (m : G.Dart) :
    ¬ (traceEdges D A).Adj m.fst m.snd ↔ ¬A (left D m) ∧ ¬A (outer D m) := by
  constructor
  · intro no
    exact ⟨fun h => no ⟨m.adj,.inl h⟩,fun h => no ⟨m.adj,.inr h⟩⟩
  rintro ⟨p,q⟩ ⟨_,h⟩
  exact h.elim p q

def unitBit : Ink := (0,1)

omit [Fintype V] [DecidableEq V] in
theorem triangle_sum (G : SimpleGraph V) :
    Boundary G (fun _ => unitBit) (fun _ => unitBit) := by
  intro _ _ _ _ _ _ _ _ _ _
  exact (show unitBit + (unitBit + unitBit) = unitBit by decide +kernel)

include sphere g in
theorem primal :
    (∃ c, Bit (rest (dualGraph D) A) c) ↔
      Phase.Balanced (traceEdges D A) (fun _ => unitBit) := by
  rw [← Phase.completion g (sub D A) (triangle_sum G)]
  constructor
  · rintro ⟨c,ok⟩
    let p : Face D → Ink := fun i => (0,c i)
    refine ⟨_,Dual.conservation D sphere g p,?_⟩
    intro i j e no
    let l : G.Dart := ⟨(i,j),e⟩
    have d := ok ⟨link sphere l,(outside l).mp no⟩
    rw [show s(i,j) = l.edge from rfl,Dual.diff_at]
    exact (show ∀ x y : F2, x ≠ y → (0,x) + (0,y) = unitBit by decide +kernel) _ _ d
  rintro ⟨l,h,ag⟩
  obtain ⟨p,readout⟩ := FaceCut.integrate D sphere g h
  refine ⟨fun i => (p i).2,?_⟩
  rintro _ _ ⟨⟨_,m,_,rfl,rfl⟩,u,v⟩
  have eq := (readout m).trans (ag m.adj ((outside m).mpr ⟨u,v⟩))
  exact (show ∀ x y : Ink, x + y = unitBit → x.2 ≠ y.2 by decide +kernel) _ _ eq

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
