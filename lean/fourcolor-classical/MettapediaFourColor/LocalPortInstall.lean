import MettapediaFourColor.LocalPortCrown

/-!
# Installing a crown colouring on the sphere

The six inside faces are distinct. Exterior positions need not be
distinct. The chosen vertex moves are performed on the actual exterior,
so two positions naming the same face always receive one common value.
Only a ten-port opening and incidences are used in the description.
-/
namespace FourColor.Augment.Local.Port.Dual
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

namespace Crown

variable {S : V → Prop} {d : Fin 10 → G.Dart} {x : Fin 5 → Face D}

def Far (u : Face D) (x : Fin 5 → Face D) (t : Face D) :=
  t ≠ u ∧ ∀ i, t ≠ x i

def Joins (u : Face D) (x : Fin 5 → Face D) (z : Fin 10 → Face D) (v w : Face D) :=
  ∃ i, v = x i ∧ (w = u ∨ w = x (i+1) ∨ w = z (middle i - 1) ∨
    w = z (middle i) ∨ w = z (middle i + 1))

structure Frame (D : Data G) (S : V → Prop) (d : Fin 10 → G.Dart)
    (u : Face D) (x : Fin 5 → Face D) : Prop extends PortRing D S d where
  centre : ∀ i, x i ≠ u
  distinct : Function.Injective x
  internal : ∀ e : G.Dart, S e.fst → S e.snd →
    Joins u x (left D ∘ d) (left D e) (outer D e) ∨
    Joins u x (left D ∘ d) (outer D e) (left D e)
  external : ∀ e : G.Dart, ¬ (S e.fst ∧ S e.snd) → Far u x (left D e)

namespace Frame

variable (b : Frame D S d u x)

include b in
theorem install (ok : Vertex.Proper (Outside D S) q) (fill : Filled (q ∘ left D ∘ d))
    (two : ∀ e : G.Dart, left D e ≠ outer D e) :
    ∃ t : Face D → Ink, (∀ v, Far u x v → t v = q v) ∧
      ∀ e : G.Dart, t (left D e) ≠ t (outer D e) := by
  obtain ⟨c,r,h⟩ := fill
  let t (v : Face D) := if v = u then c else if a : ∃ i, x i = v then r a.choose else q v
  have front (i : Fin 5) : t (x i) = r i := by
    have a : ∃ j, x j = x i := ⟨i,rfl⟩
    simp only [t,ite_eq_right (b.centre i),dite_eq_left a,b.distinct a.choose_spec]
  have keep (v) (l : Far u x v) : t v = q v := by
    have a : ¬∃ i, x i = v := fun ⟨i,e⟩ => l.2 i e.symm
    simp only [t,ite_eq_right l.1,dite_eq_right a]
  have back (j) : t (left D (d j)) = q (left D (d j)) :=
    keep _ (b.external _ (fun k => b.tip j k.2))
  have use {v w} (e : Joins u x (left D ∘ d) v w) : t v ≠ t w := by
    obtain ⟨i,rfl,adj⟩ := e
    rw [front]
    obtain ⟨a,l,s,y,z⟩ := h i
    rcases adj with rfl|rfl|rfl|rfl|rfl
    · simpa only [t,ite_eq_left rfl] using a
    · rwa [front]
    · rw [Function.comp_apply,back]
      exact s
    · rw [Function.comp_apply,back]
      exact y
    rw [Function.comp_apply,back]
    exact z
  refine ⟨t,keep,fun e => ?_⟩
  by_cases a : S e.fst ∧ S e.snd
  · exact (b.internal e a.1 a.2).elim use (fun e => (use e).symm)
  rw [keep _ (b.external e a),keep _ (b.external e.symm (fun h => a h.symm))]
  exact ok ⟨two e,e,a,rfl,rfl⟩

include b sphere in
theorem reconstruct (g : Geometry G) (ok : Vertex.Proper (Outside D S) p)
    (reach : Reaches Filled (p ∘ left D ∘ d)) :
    ∃ q t : Face D → Ink, Vertex.Route (Outside D S) p q ∧ (∀ v, Far u x v → t v = q v) ∧
      ∀ e : G.Dart, t (left D e) ≠ t (outer D e) := by
  obtain ⟨q,r,c⟩ := reach (b.divides sphere g) p ok rfl
  obtain ⟨t,a,h⟩ := b.install (Vertex.route_proper ok r) c
    (BridgelessSphericalCubicMapData.orbitFacesTwoSided _ sphere)
  exact ⟨q,t,r,a,h⟩

include b sphere in
theorem colour (g : Geometry G) (ok : Vertex.Proper (Outside D S) p)
    (reach : Reaches Filled (p ∘ left D ∘ d)) : TaitColorable G := by
  obtain ⟨q,t,_,_,h⟩ := b.reconstruct sphere g ok reach
  apply (exists_taitEdgeColoring_iff_exists_nowhereZeroFlow_of_degree_eq_three
    (fun i => (degree_instance_independent i _ _).trans (g.cubic i))).mpr
  refine ⟨_,graph_boundary g (conservation D sphere g t),?_⟩
  rintro ⟨⟨i,j⟩,e⟩
  let a : G.Dart := ⟨(i,j),e⟩
  exact fun eq => h a ((ink_zero _ _).mp ((diff_at D t a).symm.trans eq))

end Frame
end Crown

end
end FourColor.Augment.Local.Port.Dual
