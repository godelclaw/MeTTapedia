import MettapediaFourColor.LocalPortOddChain

/-!
# Changing the actual component through the first face

The two openings are removed simultaneously. Switch the component
through the left face of the old mark. All first-part faces keep
their precise colours. Every edge outside the openings remains
proper, including other edges between the same two faces.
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

def exchange (D : Data G) (m n : G.Dart) (p : Face D → Ink) :=
  Vertex.flip (gap D m n) p stepBit (left D m)

theorem exchange_step : Vertex.Step (gap D m n) p (exchange D m n p) :=
  ⟨stepBit,by decide +kernel,left D m,rfl⟩

theorem keeps_first (u : ¬ A (left D m)) :
    ∃ c', exchange D m n (paint A a c) = paint A a c' := by
  let e := exchange D m n (paint A a c)
  refine ⟨fun i => (e i).1,?_⟩
  funext i
  change e i = _
  have low : (e i).2 = (paint A a c i).2 := by
    unfold e exchange Vertex.flip
    split <;> simp [stepBit]
  by_cases h : A i
  · have off : ¬ (Vertex.chains (gap D m n) (paint A a c) stepBit).Reachable
        (left D m) i := by
      intro w
      rcases Vertex.two_colours w with eq|eq <;>
        simpa [paint,h,u,stepBit] using congrArg Prod.snd eq
    simp [e,exchange,Vertex.flip,off,paint,h]
  apply Prod.ext
  · simp [paint,h]
  simpa [paint,h] using low

include sphere in
theorem after (h : atMark D p m) (t : G.Dart) (e : t.edge ≠ m.edge)
    (k : t.edge ≠ n.edge) :
    exchange D m n p (left D t) ≠ exchange D m n p (outer D t) :=
  Vertex.flip_proper (gaps h n) ⟨(link sphere t).ne,t,e,k,rfl,rfl⟩

theorem same_edge (d : p (left D m) ≠ p (outer D m)) (e : n.edge = m.edge) :
    p (left D n) ≠ p (outer D n) := by
  rcases (dart_edge_eq_iff n m).mp e with rfl|rfl
  · exact d
  exact d.symm

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
