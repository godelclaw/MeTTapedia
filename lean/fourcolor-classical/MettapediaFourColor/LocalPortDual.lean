import MettapediaFourColor.LocalVertexKempe
import MettapediaFourColor.LocalCapSides

/-!
# The opened dual and its four colours

Remove just one dual link. Keep both of its ends and the four
incidences around the opening. The graph below uses the actual
orbits of the rotation. Repeated links impose the same inequality.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceDualConnectedness GoertzelV24BridgelessFaceTwoSided
open RotationConservedFacePotential
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {x y i j : V} {f h : Sym2 V → Ink}

abbrev Face := OrbitFace D.toRotationSystem

abbrev left (d : G.Dart) : Face D := dartOrbitFace D.toRotationSystem d

def exterior (x y : V) : SimpleGraph (Face D) where
  Adj u v := u ≠ v ∧ ∃ d : G.Dart, d.edge ≠ s(x,y) ∧ left D d = u ∧ left D d.symm = v
  symm := by
    constructor
    rintro u v ⟨ne,d,b,rfl,rfl⟩
    exact ⟨ne.symm,d.symm,by simpa using b,rfl,rfl⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

include sphere in
theorem link {d : G.Dart} (ne : d.edge ≠ s(x, y)) :
    (exterior D x y).Adj (left D d) (left D d.symm) :=
  ⟨BridgelessSphericalCubicMapData.orbitFacesTwoSided _ sphere d,d,ne,rfl,rfl⟩

def complete (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) (f : Sym2 V → Ink) :=
  f + pulse x y (amount G f x)

def Reads (x y : V) (p : Face D → Ink) (f : Sym2 V → Ink) :=
  ∀ d : G.Dart, p (left D d) + p (left D d.symm) = complete G x y f d.edge

variable {D} {p q : Face D → Ink}

theorem Reads.edge (b : Reads D x y p f) {d : G.Dart} (ne : d.edge ≠ s(x, y)) :
    p (left D d) + p (left D d.symm) = f d.edge := by
  simpa only [complete,Pi.add_apply,pulse,ite_eq_right ne,add_zero] using b d

theorem Reads.proper (b : Reads D x y p f) (o : Opened G x y f) :
    Vertex.Proper (exterior D x y) p := by
  rintro _ _ ⟨_,d,ne,rfl,rfl⟩ eq
  exact ne ((o.zero _ _ d.adj).mp ((b.edge ne).symm.trans ((ink_zero _ _).mpr eq)))

theorem Reads.mark (b : Reads D x y p f) (o : Opened G x y f) :
    let d : G.Dart := ⟨(x,y),o.edge⟩
    p (left D d) + p (left D d.symm) = amount G f x := by
  intro d
  rw [b d,show d.edge = s(x,y) from rfl,complete,Pi.add_apply,(o.zero _ _ o.edge).mpr rfl,
    zero_add,pulse,ite_eq_left rfl]

theorem Reads.stalled (b : Reads D x y p f) (o : Opened G x y f) (g : Geometry G) :
    let d : G.Dart := ⟨(x,y),o.edge⟩
    p (left D d) = p (left D d.symm) ↔ Single G x y f := by
  intro d
  rw [← ink_zero,b.mark o,o.stalled g]

variable (D)
include sphere in
theorem integrate (g : Geometry G) (o : Opened G x y f) :
    ∃ p, Reads D x y p f := by
  have b := (o.conserved g).add (pulse_boundary g o.edge (amount G f x))
  rw [show ∀ t : V → Ink, t + t = 0 from fun t => funext fun _ => ink_twice _] at b
  exact FaceCut.integrate D sphere g b

include sphere in
theorem unique {p q : Face D → Ink} (b : Reads D x y p f) (c : Reads D x y q f)
    (root : Face D) : ∀ i, p i + q i = p root + q root :=
  potentials_differ_by_constant D.toRotationSystem
    (BridgelessSphericalCubicMapData.orbitFacesTwoSided _ sphere)
    (orbitFaceInteriorDual_connected _ sphere.spherical.cubic
      sphere.primalConnected sphere.vertexRotationCyclic)
    (fun e => complete G x y f e.val) b c root

def field (x y : V) (p : Face D → Ink) (e : Sym2 V) : Ink :=
  if e = s(x,y) then 0 else Clock.diff (Cap.side D p) e

theorem diff_at (p : Face D → Ink) (d : G.Dart) :
    Clock.diff (Cap.side D p) d.edge = p (left D d) + p (left D d.symm) := by
  change Cap.side D p d.fst d.snd + Cap.side D p d.snd d.fst = _
  rw [Cap.side_val D p d.adj,Cap.side_val D p d.adj.symm]
  rfl

include sphere in
theorem conservation (g : Geometry G) (p : Face D → Ink) :
    Boundary G (Clock.diff (Cap.side D p)) 0 := by
  let R := around D
  let w := Cap.side D p
  have r := around_rho D sphere g
  have glue (x y) (e : G.Adj x y) : w x (R x y) = w y x := by
    rw [show R x y = around D x y from rfl]
    unfold w
    rw [Cap.side_val D p (around_edge D e),Cap.side_val D p e.symm,← around_dart D e]
    exact congrArg p (dartOrbitFace_phi_eq D.toRotationSystem ⟨(y,x),e.symm⟩)
  intro x a b c e f h ab ac bc
  have one (u v z : V) (xu : G.Adj x u) (xv : G.Adj x v) (xz : G.Adj x z)
      (uv : u ≠ v) (uz : u ≠ z) (vz : v ≠ z) (eq : R x u = v) :
      Clock.diff w s(x,u) + (Clock.diff w s(x,v) + Clock.diff w s(x,z)) = 0 := by
    obtain ⟨l,m⟩ := r.cycle xu xv xz uv uz vz eq
    rw [Clock.delta,Clock.delta,Clock.delta,← glue _ _ xu,← glue _ _ xv,← glue _ _ xz,
      eq,show R x v = z from l,show R x z = u from m]
    exact (show ∀ x y z : Ink, x+y+(y+z+(z+x)) = 0 by decide +kernel) _ _ _
  rcases eq_or_ne (R x a) b with t|t
  · exact one _ _ _ e f h ab ac bc t
  have t' := ((list_three g e f h ab ac bc _ (r.near e)).resolve_left (r.away e)).resolve_left t
  rw [add_comm (Clock.diff _ s(x,b))]
  exact one _ _ _ e h f ac ab bc.symm t'

include sphere in
theorem project (g : Geometry G) (xy : G.Adj x y) {p : Face D → Ink}
    (c : Vertex.Proper (exterior D x y) p) :
    Opened G x y (field D x y p) ∧ Reads D x y p (field D x y p) := by
  let t := Clock.diff (Cap.side D p)
  have b : Boundary G t 0 := conservation D sphere g p
  have off (i j) (_ : G.Adj i j) (ne : s(i, j) ≠ s(x, y)) :
      t s(i,j) = field D x y p s(i,j) := (ite_eq_right ne).symm
  have o : Opened G x y (field D x y p) := by
    refine ⟨xy,?_,?_⟩
    · intro i j e
      refine ⟨fun z => ?_,fun h => by simp [field,h]⟩
      by_contra n
      let d : G.Dart := ⟨(i,j),e⟩
      exact c (link D sphere (d := d) n) ((ink_zero _ _).mp
        ((diff_at D p d).symm.trans ((off i j e n).trans z)))
    intro i hi j k l ij ik il jk jl kl
    have ne (v) : s(i, v) ≠ s(x, y) := fun h =>
      (Sym2.eq_iff.mp h).elim (fun t => hi.1 t.1) (fun t => hi.2 t.1)
    rw [← off _ _ ij (ne _),← off _ _ ik (ne _),← off _ _ il (ne _)]
    exact b i j k l ij ik il jk jl kl
  refine ⟨o,fun d => ?_⟩
  rw [← diff_at D p d]
  change t d.edge = _
  by_cases z : d.edge = s(x,y)
  · rw [z,o.fill_unique g b off,complete,Pi.add_apply,pulse,ite_eq_left rfl,
      (o.zero x y xy).mpr rfl,zero_add]
  rw [complete,Pi.add_apply,pulse,ite_eq_right z,add_zero]
  exact off _ _ d.adj z

end
end FourColor.Augment.Local.Port.Dual
