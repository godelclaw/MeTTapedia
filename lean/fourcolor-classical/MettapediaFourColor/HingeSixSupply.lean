import MettapediaFourColor.HingeSixCaps
import MettapediaFourColor.NativeBandSourceFold
import MettapediaFourColor.NativeFaceCorners
import MettapediaFourColor.WheelNeighborhood

/-!
# Why both inscribed triangles are available on a five/six sphere

Three consecutive triangular corners of the strip lie at each end
vertex. An edge joining its two rim neighbours would close the link in
four steps. Every three-cycle here is facial and every link is longer.
Thus even a disk cut out of a larger sphere meets the parity condition.
-/
namespace FourColor.SixRing
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap WheelNeighborhood
open NativeBandSource NativeBandCells.Cells CylinderDarts
open GoertzelV24FaceDualConnectedness

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {rot : Data G} {n : ℕ} (s : NativeBandCells.Cells G rot cycle n)
  (tri : Triangular rot) (sphere : SphericalSixStarSupply.Sphere G rot)
  (deg : ∀ v, G.degree v = 5 ∨ G.degree v = 6)

include tri sphere deg in
theorem skip_three {p a b c e : V}
    (x : Corner rot p a b) (y : Corner rot p b c) (z : Corner rot p c e) :
    ¬ G.Adj a e := by
  obtain ⟨pa,pb,u⟩ := x
  obtain ⟨_,pc,v⟩ := y
  obtain ⟨_,pe,w⟩ := z
  let d : G.Dart := ⟨(p,a),pa⟩
  have third : around rot d 3 = ⟨(p,e),pe⟩ := by
    rw [← around_step rot d 2, ← around_step rot d 1, ← around_step rot d 0]
    change rot.vertexRotation (rot.vertexRotation (rot.vertexRotation ⟨(p,a),pa⟩)) = _
    rw [u,v,w]
  have low : 5 ≤ G.degree d.fst := (deg d.fst).elim (fun h => h.ge) (fun h => by omega)
  let i : Fin (G.degree d.fst) := ⟨0,by omega⟩
  let j : Fin (G.degree d.fst) := ⟨3,by omega⟩
  have last : neighbor rot d j = e := congrArg (fun t : G.Dart => t.snd) third
  have first : neighbor rot d i = a := rfl
  rw [← first,← last,rim_adj_iff rot d tri sphere.cyclic rfl (by omega)
    (fun _ _ _ => NativeFaceCorners.triangle_facial rot sphere deg)]
  simp only [i,j,WheelNeighborhood.next,Fin.mk.injEq]
  rw [Nat.mod_eq_of_lt (by omega : 0 + 1 < G.degree d.fst),
    Nat.mod_eq_of_lt (by omega : 3 + 1 < G.degree d.fst)]
  decide

include tri sphere deg in
theorem short_chord (side : Bool) (i : Column) :
    ¬ G.Adj (s.endPoint side i) (s.endPoint side (cycle (cycle i))) := by
  cases side
  · have x := ((s.lower 0 (cycle i)).rotate rot tri).rotate rot tri
    have y := s.upper 0 i
    have z := s.lower 0 i
    exact fun e => skip_three tri sphere deg x y z e.symm
  · have x := (s.upper (Fin.last n) i).rotate rot tri
    have y := (s.lower (Fin.last n) (cycle i)).rotate rot tri
    have z := ((s.upper (Fin.last n) (cycle i)).rotate rot tri).rotate rot tri
    exact skip_three tri sphere deg x y z

theorem alternating (size : 0 < n) (low : ∀ v, 4 ≤ G.degree v)
    (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6) (side : Bool) :
    Disk.Alternates
      (caps s no_fixed size tri sphere.cyclic no_two 0 SixRing.cyclic sphere low side) := by
  intro i j e same
  let cut := s.occurrence no_fixed size tri sphere.cyclic no_two 0 SixRing.cyclic
  let C := caps s no_fixed size tri sphere.cyclic no_two 0 SixRing.cyclic sphere low side
  have edge : G.Adj (s.endPoint side i) (s.endPoint side j) := by
    rw [← port_evaluate s no_fixed size tri sphere.cyclic no_two 0 SixRing.cyclic sphere low side i,
      ← port_evaluate s no_fixed size tri sphere.cyclic no_two 0 SixRing.cyclic sphere low side j]
    change (rotationPrimalGraph (cut.data side).toRotationSystem).Adj (C.port i) (C.port j) at e
    rw [EulerianSimpleColouring.primal] at e
    exact e
  have pair : ∀ a b : Column, a.val % 2 = b.val % 2 →
      a = b ∨ b = cycle (cycle a) ∨ a = cycle (cycle b) := by
    simp only [cycle_apply]
    decide +kernel
  rcases pair i j same with rfl|rfl|rfl
  · exact edge.ne rfl
  · exact short_chord s tri sphere degrees side i edge
  · exact short_chord s tri sphere degrees side j edge.symm

end
end FourColor.SixRing
