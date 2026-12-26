import MettapediaFourColor.LocalPortChamberPivot
import MettapediaFourColor.LocalPortChamberNative

/-!
# An interior change of one bit needs an even face

For any port ring, a face reached off the boundary by an exterior
edge lies entirely outside the patch. Its neighbours in cyclic order
form a closed walk in the exterior. Unless a neighbour changes in
the opposite direction the two lifts force the walk to alternate.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer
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

variable {S : V → Prop} (ring : PortRing D S d) {b c : Face D → F2}

include ring in
theorem avoids (off : u ∉ Set.range (left D ∘ d)) (k : left D m = u)
    (l : ¬ (S m.fst ∧ S m.snd)) (at_n : left D n = u) : ¬ S n.snd := by
  let R := D.toRotationSystem
  have eq (e : G.Dart) (a : left D e = u) : S e.fst ↔ S e.snd := by
    constructor
    · intro yes
      by_contra no
      obtain ⟨i,rfl⟩ := ring.onto e yes no
      exact off ⟨i,a⟩
    intro yes
    by_contra no
    obtain ⟨i,r⟩ := ring.onto e.symm yes no
    apply off
    refine ⟨i+1,?_⟩
    change left D (d (i+1)) = u
    rw [← ring.order,r]
    exact a
  have mem : n ∈ R.faceOrbit m := by
    rw [← orbitFaceDarts_dartOrbitFace_eq_faceOrbit]
    exact (on_rim _).mpr (at_n.trans k.symm)
  obtain ⟨i,rfl⟩ := (R.mem_faceOrbit.mp mem).exists_nat_pow_eq
  clear mem at_n
  suffices left D ((R.phi ^ i) m) = u ∧ ¬ S ((R.phi ^ i) m).snd from this.2
  induction i with
  | zero => exact ⟨k,fun h => l ⟨(eq m k).mpr h,h⟩⟩
  | succ i ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    have a := (advance_left (D := D) ((R.phi ^ i) m)).trans ih.1
    refine ⟨a,fun e => ih.2 ?_⟩
    exact (ends (D := D) ((R.phi ^ i) m)).1 ▸ (eq _ a).mpr e

include sphere g ring in
theorem even_face (off : u ∉ Set.range (left D ∘ d)) (k : left D m = u)
    (l : ¬ (S m.fst ∧ S m.snd)) (e : b u ≠ c u)
    (no : ¬Opposite (Outside D S) b c u)
    (vb : Viable (Outside D S) b) (vc : Viable (Outside D S) c) :
    Even (ShortFaces.size D.toRotationSystem u) := by
  let k' := ShortFaces.size D.toRotationSystem u
  have ge : 5 ≤ k' := Contact.girth D sphere g u
  let : NeZero k' := ⟨by omega⟩
  obtain ⟨t,h,_⟩ := index k (show (rim D u).card = k' from rfl)
  have link (i) : (Outside D S).Adj u (outer D (t i)) := by
    have e := outside_link (S := S) (e := t i) sphere
      (fun a => avoids ring off k l (h.mem i) a.2)
    rwa [h.mem] at e
  apply even_ring (fun i : Fin k' => b (outer D (t i)))
  intro i
  refine alternating vb vc e no (link i) (link (i+1)) ?_
  have e := outside_link (S := S) (e := spoke D (t i)) sphere
    (fun a => avoids ring off k l (h.mem i) a.1)
  rw [beside,behind sphere g,h.next] at e
  exact e.symm

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer
