import MettapediaFourColor.ShortBoundaryUnit

/-!
# An elementary triangle and a fan of five faces
-/
namespace FourColor.ShortBoundary

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open IntrinsicCliqueAtoms FourCycleDescent NativeTriangularDual
open GoertzelV24FaceBoundaryLinearAlgebra GoertzelV24OrbitFaceCycleSpaceEquality
open GoertzelV24PrimalCycleSpace

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)

local notation "R" => rotation.toRotationSystem

omit [Fintype V] [DecidableEq V] in
theorem distinct {a b c : V} (bc : b ≠ c) : s(a, b) ≠ s(a, c) := by
  simp
  grind

include sphere in
theorem ordered {a b c : V} (ab : G.Adj a b)
    (bc : G.Adj b c) (ca : G.Adj c a)
    (h : (tip rotation ⟨(a, b), ab⟩).fst = c) :
    Filled rotation (arc G a b + arc G b c + arc G c a) 1 := by
  let d : G.Dart := ⟨(a, b), ab⟩
  let f := dartOrbitFace R d
  refine ⟨point rotation f,{f},?_,le_of_eq (Finset.card_singleton _),?_⟩
  · funext e
    simp only [point_value, f, face_edges rotation sphere d]
    change (if e.val = s(a, b) ∨ e.val = s(b,(tip rotation d).fst) ∨
      e.val = s((tip rotation d).fst,a) then (1 : F2) else 0) = _
    change (tip rotation d).fst = c at h
    have x : s(a, b) ≠ s(b, c) := by
      rw [show s(a, b) = s(b, a) from Sym2.eq_swap]
      exact distinct ca.ne.symm
    have y : s(a, b) ≠ s(c, a) := by
      rw [show s(c, a) = s(a, c) from Sym2.eq_swap]
      exact distinct bc.ne
    have z : s(b, c) ≠ s(c, a) := by
      rw [show s(b, c) = s(c, b) from Sym2.eq_swap]
      exact distinct ab.ne.symm
    simp only [h,Pi.add_apply,arc]
    by_cases t : e.val = s(a, b)
    · simp [t,x,y]
    by_cases u : e.val = s(b, c)
    · simp [u,x.symm,z]
    simp [t,u]
  intro t miss
  simp only [Finset.mem_singleton] at miss
  simp [point,Ne.symm miss]

include sphere in
theorem triangle (core : Core G) {a b c : V} (ab : G.Adj a b)
    (bc : G.Adj b c) (ca : G.Adj c a) :
    Filled rotation (arc G a b + arc G b c + arc G c a) 1 := by
  rcases third rotation sphere core ab bc ca with f|r
  · exact ordered rotation sphere ab bc ca f
  have yes := ordered rotation sphere ab.symm ca.symm bc.symm r
  rwa [flip_arc b a,flip_arc a c,flip_arc c b,add_right_comm] at yes

omit [Fintype V] [DecidableEq V] in
theorem double (p : G.edgeSet → F2) : p + p = 0 := by
  funext e
  exact zmod2_add_self _

theorem Filled.glue {x y z : G.edgeSet → F2} {m n : ℕ}
    (a : Filled rotation (x + z) m) (b : Filled rotation (z + y) n) :
    Filled rotation (x + y) (m + n) := by
  have t := a.add rotation b
  rwa [← add_assoc,add_assoc x z z,double,add_zero] at t

include sphere in
theorem fan (core : Core G) {a b c d e v : V} (ab : G.Adj a b)
    (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e) (ea : G.Adj e a)
    (va : G.Adj v a) (vb : G.Adj v b) (vc : G.Adj v c) (vd : G.Adj v d) (ve : G.Adj v e) :
    Filled rotation (arc G a b + arc G b c + arc G c d + arc G d e + arc G e a) 5 := by
  have tri := fun {i j : V} (x : G.Adj v i) (y : G.Adj i j) (z : G.Adj v j) =>
    triangle rotation sphere core x y z.symm
  have ab' := tri va ab vb
  have bc' := tri vb bc vc
  have cd' := tri vc cd vd
  have de' := tri vd de ve
  have ea' := tri ve ea va
  rw [flip_arc b v] at ab'
  rw [flip_arc c v,add_assoc] at bc'
  rw [flip_arc d v,add_assoc] at cd'
  rw [flip_arc e v,add_assoc] at de'
  rw [flip_arc a v,add_assoc] at ea'
  have p := ab'.glue rotation bc'
  rw [← add_assoc] at p
  have q := p.glue rotation cd'
  rw [← add_assoc] at q
  have r := q.glue rotation de'
  rw [← add_assoc] at r
  have s := r.glue rotation ea'
  rw [← add_assoc,add_comm _ (arc G v a),← add_assoc,← add_assoc,← add_assoc,← add_assoc,
    ← add_assoc,double,zero_add] at s
  exact s

end
end FourColor.ShortBoundary
