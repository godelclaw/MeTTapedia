import MettapediaFourColor.LocalPortOppositeDegree

/-!
# The complementary links form a matching

One selected face per cubic vertex leaves precisely one edge
between the other two faces. A common neighbour outside the
selection would require two matching edges at the same vertex.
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

namespace Opposite

def plain (D : Data G) (A : Face D → Prop) (l : G.Dart) :=
  ¬ A (left D l) ∧ ¬ A (outer D l)

theorem at_tip (t : Cover D A) (a : plain D A m) : A (tipAt D m) := by
  have b := t m
  unfold one uniqueOf at b
  unfold plain at a
  tauto

include sphere g in
theorem unique_end (t : Cover D A) (u : plain D A m) (v : plain D A n)
    (e : m.snd = n.snd) : m = n := by
  have r := around_rho D sphere g
  have b := m.adj.symm
  have c := r.three g b
  have d : G.Adj m.snd n.fst := e.symm ▸ n.adj.symm
  have a := at_tip t u
  rcases list_three g b (r.near b) (r.near (r.near b)) (r.away b).symm c.1.symm
    c.2.1.symm _ d with h|h|h
  · exact SimpleGraph.Dart.ext m n (Prod.ext h.symm e)
  · have eq : n = (advance D m).symm :=
      SimpleGraph.Dart.ext _ _ (Prod.ext (h.trans (Dual.ends m).2.symm)
        (e.symm.trans (Dual.ends m).1.symm))
    subst n
    exact (v.1 a).elim
  have eq : n = (spoke D m).symm :=
    SimpleGraph.Dart.ext _ _ (Prod.ext h e.symm)
  subst n
  exact (v.2 ((congrArg A (beside m)).mpr a)).elim

def middle (D : Data G) (A : Face D → Prop) : SimpleGraph V where
  Adj i j := ∃ e : G.Adj i j, plain D A ⟨(i,j),e⟩
  symm := by
    constructor
    rintro i j ⟨e,h⟩
    exact ⟨e.symm,h.symm⟩
  loopless := ⟨fun _ h => h.choose.ne rfl⟩

theorem middle_mirrors (t : Cover D A) : Mirrors D A (middle D A) := by
  intro l
  have e := t l
  unfold one uniqueOf at e
  constructor
  · intro eq
    exact ⟨l.adj,show plain D A l by unfold plain; tauto⟩
  rintro ⟨_,u⟩
  exact iff_of_false u.1 u.2

include sphere g in
theorem middle_full (t : Cover D A) : Local.Full G (middle D A) := by
  refine ⟨⟨fun _ _ h => h.choose,?_⟩,?_⟩
  · rintro i j k ⟨e,h⟩ ⟨d,w⟩
    have eq := unique_end (m := ⟨(j,i),e.symm⟩) (n := ⟨(k,i),d.symm⟩)
      sphere g t h.symm w.symm rfl
    exact congrArg (fun l : G.Dart => l.fst) eq
  intro i
  obtain ⟨j,_,_,e,_⟩ := Phase.three_at g i
  let l : G.Dart := ⟨(j,i),e.symm⟩
  have hit (n : G.Dart) (eq : n.fst = i) (b : plain D A n) :
      ∃ k, (middle D A).Adj i k := by
    rw [← eq]
    exact ⟨n.snd,n.adj,b⟩
  rcases t l with h|h|h
  · apply hit (spoke D l) rfl
    unfold plain
    rw [beside,behind sphere g]
    exact ⟨h.2.2,h.2.1⟩
  · apply hit (advance D l) (Dual.ends l).1
    unfold plain
    rw [advance_left]
    exact ⟨h.1,h.2.2⟩
  exact hit l.symm rfl ⟨h.2.1,h.1⟩

end Opposite


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
