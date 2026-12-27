import MettapediaFourColor.ShortBoundaryAtom

/-!
# Filling an actual triangle with a unit face coefficient
-/
namespace FourColor.ShortBoundary

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24HexFaceRungType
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

def arc (G : SimpleGraph V) (x y : V) : G.edgeSet → F2 :=
  fun e => if e.val = s(x, y) then 1 else 0

def point (f : OrbitFace R) : OrbitFace R → F2 := fun t => if f = t then 1 else 0

def Filled (h : G.edgeSet → F2) (k : ℕ) : Prop :=
  ∃ (p : OrbitFace R → F2) (s : Finset (OrbitFace R)), orbitFaceBoundaryLinearMap R p = h ∧
    s.card ≤ k ∧ ∀ t, t ∉ s → p t = 0

omit [Fintype V] in
theorem flip_arc (x y : V) : arc G x y = arc G y x := by
  funext e
  unfold arc
  rw [Sym2.eq_swap]

theorem Filled.add {u v : G.edgeSet → F2} {m n : ℕ}
    (a : Filled rotation u m) (b : Filled rotation v n) : Filled rotation (u + v) (m + n) := by
  obtain ⟨p,s,rfl,sc,ps⟩ := a
  obtain ⟨q,t,rfl,tc,qt⟩ := b
  refine ⟨p+q,s ∪ t,map_add _ _ _,(Finset.card_union_le _ _).trans (Nat.add_le_add sc tc),?_⟩
  intro f absent
  simp only [Finset.mem_union,not_or] at absent
  simp [ps f absent.1,qt f absent.2]

theorem point_value (f : OrbitFace R) (e : G.edgeSet) :
    orbitFaceBoundaryLinearMap R (point rotation f) e =
      if e ∈ orbitFaceBoundary R f then 1 else 0 := by
  rw [orbitFaceBoundaryLinearMap_apply,Finset.sum_eq_single f]
  · simp [point]
  · intro j _ diff
    simp [point,Ne.symm diff]
  simp

include sphere in
theorem face_edges (d : G.Dart) :
    ∀ e : G.edgeSet, e ∈ orbitFaceBoundary R (dartOrbitFace R d) ↔
      e.val = s(d.fst,d.snd) ∨ e.val = s(d.snd,(tip rotation d).fst) ∨
      e.val = s((tip rotation d).fst,d.fst) := by
  let t := tip rotation d
  let f := dartOrbitFace R d
  have b : ((R).phi d).fst = d.snd := (R).vert_rho _
  have c : t.fst = ((R).phi d).snd := (R).vert_rho _
  have a : t.snd = d.fst := by
    have step : ((R).phi t).fst = t.snd := (R).vert_rho _
    rw [show (R).phi t = d from
      EulerianDartGeometry.triangular R (EulerianSphere.ofSimple rotation sphere) d] at step
    exact step.symm
  have around (u : G.Dart) (same : dartOrbitFace R u = f) :
      (R).edgeOf u ∈ orbitFaceBoundary R f := same ▸ edgeOf_mem_orbitFaceBoundary_dartOrbitFace R u
  intro e
  constructor
  · intro mem
    obtain ⟨z,member,rfl⟩ := (mem_orbitFaceBoundary_iff R _ _).mp mem
    have on : z ∈ (R).faceOrbit d := by
      rwa [← orbitFaceDarts_dartOrbitFace_eq_faceOrbit]
    obtain ⟨k,bound,value⟩ := (faceOrbit_isCycleOn R d).exists_pow_eq
      ((R).mem_faceOrbit_self d) on
    have count := sphere.triangles (dartOrbitFace R d)
    rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit] at count
    rw [count] at bound
    interval_cases k
    · have h : d = z := by simpa using value
      exact .inl (h ▸ rfl)
    · have h : (R).phi d = z := by simpa using value
      subst z
      exact .inr (.inl (show s(((R).phi d).fst,((R).phi d).snd) = s(d.snd,t.fst) by rw [b,c]))
    · have h : t = z := by simpa [t,tip,pow_two] using value
      subst z
      exact .inr (.inr (show s(t.fst,t.snd) = s(t.fst,d.fst) by rw [a]))
  rintro (eq|eq|eq)
  · rw [show e = (R).edgeOf d from Subtype.ext eq]
    exact around d rfl
  · rw [show e = (R).edgeOf ((R).phi d) from Subtype.ext (eq.trans
      (show s(d.snd,t.fst) = s(((R).phi d).fst,((R).phi d).snd) by rw [b,c]))]
    exact around _ (dartOrbitFace_phi_eq R d)
  · rw [show e = (R).edgeOf t from Subtype.ext
        (eq.trans (show s(t.fst,d.fst) = s(t.fst,t.snd) by rw [a]))]
    exact around _ (tip_face rotation d)

end
end FourColor.ShortBoundary
