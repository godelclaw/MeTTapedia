import MettapediaFourColor.LocalPortJunctionSupply
import MettapediaFourColor.LocalPortPhasePairs

/-!
# A defective two-colour region has two odd components

Take both faces of the marked edge in the second part.
The edges outside the trace of the first part require opposite
bits except at the mark itself, where they require equal bits.
Changing this one requirement toggles the sums precisely at
the two endpoints of the mark.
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


variable {F H : SimpleGraph V} {i₀ j₀ u₀ v₀ : V}

def Near (F : SimpleGraph V) (x y : V) :=
  Phase.Balanced F ((fun _ => unitBit) + Phase.ends unitBit x y)

def brokenBit (D : Data G) (A : Face D → Prop) (m : G.Dart) (c : Face D → F2) :=
  ∀ n : G.Dart, ¬A (left D n) → ¬A (outer D n) →
    (c (left D n) = c (outer D n) ↔ n.edge = m.edge)

def target (m : G.Dart) : Sym2 V → Ink :=
  (fun _ => unitBit) + Local.pulse m.fst m.snd unitBit

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem painted_edge (m n : G.Dart) (i j : F2) :
    (0,i) + (0,j) = target m n.edge ↔ (i = j ↔ n.edge = m.edge) := by
  change _ ↔ (_ ↔ n.edge = s(m.fst,m.snd))
  unfold target Local.pulse
  simp only [Pi.add_apply]
  by_cases e : n.edge = s(m.fst,m.snd)
  · rw [ite_eq_left e,ink_twice,ink_zero]
    simp [e]
  rw [ite_eq_right e,add_zero]
  simp only [e,iff_false]
  exact (show ∀ x y : F2, (0,x) + (0,y) = unitBit ↔ x ≠ y by decide +kernel) _ _

include sphere g in
theorem near_iff :
    Near (traceEdges D A) m.fst m.snd ↔ ∃ c, brokenBit D A m c := by
  have b := (triangle_sum G).add (pulse_boundary g m.adj unitBit)
  change Boundary G (target m) ((fun _ => unitBit) + Phase.ends unitBit m.fst m.snd) at b
  rw [Near,← Phase.completion g (sub D A) b]
  constructor
  · rintro ⟨l,h,ag⟩
    obtain ⟨p,readout⟩ := FaceCut.integrate D sphere g h
    refine ⟨fun i => (p i).2,fun n u v => ?_⟩
    have eq := (readout n).trans (ag n.adj ((outside n).mpr ⟨u,v⟩))
    apply (painted_edge m n _ _).mp
    have proj := congrArg (fun z : Ink => ((0,z.2) : Ink)) eq
    have zero : (target m n.edge).1 = 0 := by
      simp only [target,Pi.add_apply,Local.pulse]
      split <;> simp [unitBit]
    refine proj.trans ?_
    change ((0,(target m n.edge).2) : Ink) = target m n.edge
    rw [← zero]
  rintro ⟨c,ok⟩
  let p : Face D → Ink := fun i => (0,c i)
  refine ⟨_,Dual.conservation D sphere g p,?_⟩
  intro i j e no
  let l : G.Dart := ⟨(i,j),e⟩
  obtain ⟨u,v⟩ := (outside l).mp no
  rw [show s(i,j) = l.edge from rfl,Dual.diff_at]
  exact (painted_edge m l _ _).mpr (ok l u v)

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
