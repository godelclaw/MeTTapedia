import MettapediaFourColor.LocalPortEnter

/-!
# A matching criterion at a pentagonal crown

It suffices for one matching to use the ten ports and to have
a partner sharing one internal edge. The choice of partner away
from the patch is arbitrary. The conclusion uses the supplied
matching pair to start the exterior exchanges.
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

namespace Crown.Frame
variable {S : V → Prop} {d : Fin 10 → G.Dart} {x : Fin 5 → Face D}
  {F H : SimpleGraph V} (b : Frame D S d u x)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem away {e : G.Dart} (a : S m.fst) (c : S m.snd)
    (out : ¬(S e.fst ∧ S e.snd)) : e.edge ≠ m.edge := by
  intro eq
  rcases (dart_edge_eq_iff _ _).mp eq with rfl|rfl
  · exact out ⟨a,c⟩
  exact out ⟨c,a⟩

include b in
theorem enter (a : S m.fst) (c : S m.snd)
    (o : Opened G m.fst m.snd f) (read : Reads D m.fst m.snd p f)
    {k : Ink} (eq : ∀ i, f (d i).edge = k) :
    Vertex.Proper (Outside D S) p ∧ Reaches Filled (p ∘ left D ∘ d) := by
  have off (i) : (d i).edge ≠ m.edge :=
    away a c (fun t => b.tip i t.2)
  have nz : k ≠ 0 := by
    intro z
    exact off 0 ((o.zero _ _ (d 0).adj).mp ((eq 0).trans z))
  refine ⟨?_,equal_cut nz ?_⟩
  · rintro _ _ ⟨ne,e,t,rfl,rfl⟩
    exact read.proper o ⟨ne,e,away a c t,rfl,rfl⟩
  intro i
  simp only [Function.comp_apply,← b.order i]
  exact (read.edge (d := d i) (off i)).trans (eq i)

include b sphere in
theorem partner (g : Geometry G) (a : S m.fst) (c : S m.snd)
    (pair : Partner G F H m.fst m.snd)
    (ports : ∀ i, F.Adj (d i).fst (d i).snd) : TaitColorable G := by
  have o := entry (pair.flow g).toSingle
  obtain ⟨p,h⟩ := integrate D sphere g o
  have eq (i) : duet F H (d i).edge = (0,1) := by
    have ne : (d i).edge ≠ m.edge := away a c (fun t => b.tip i t.2)
    have no : ¬H.Adj (d i).fst (d i).snd :=
      fun e => ne ((pair.shared _ _).mp ⟨ports i,e⟩)
    exact (duet_read _ _ _ _).trans (by rw [ite_eq_left (ports i),ite_eq_right no])
  have t := b.enter a c o h eq
  exact b.colour sphere g t.1 t.2

include b sphere in
theorem gain (g : Geometry G) {s : V → F2} {U : Finset V} (state : Narrow G s U)
    (a : S m.fst) (c : S m.snd) (pair : Partner G F H m.fst m.snd)
    (ports : ∀ i, F.Adj (d i).fst (d i).snd) : ∃ t, Better G s t :=
  gain_of_tait g state (b.partner sphere g a c pair ports)

end Crown.Frame

end
end FourColor.Augment.Local.Port.Dual
