import MettapediaFourColor.LocalSignRequest
import MettapediaFourColor.LocalReference

/-!
# Two explicit subset sums on the sphere and reconstruction from either
-/
namespace FourColor.Augment.Local.Sign
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24InducedHexCorridorTypes GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

open GoertzelV24TwoDefectParity Port Port.Vertex.Tally.Triad
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (g : Geometry G) {A : Chart G} {f : Sym2 V → Trit} {i j k : V}

open Net

variable (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  {l m : V} {x y : V → Trit}

include g sph

theorem requested (c : Coherent A) (order : ∀ i, around D i (A.a i) = A.b i)
    (e : G.Adj i j) (h : A.image x) (tips : only x i j) :
    Request D.toRotationSystem i j x ↔ OddUpdate A x := by
  constructor
  · rintro ⟨S,hs⟩
    have q := (face_image g D sph order).mpr ((query _ _ _ _ S).mp hs)
    obtain ⟨p,u,v⟩ := proposal tips e.ne S
    refine ⟨_,q,p,(odd_iff g c h q e tips p).mpr ⟨u.trans v.symm,?_⟩⟩
    rw [u]
    exact one_ne_zero
  intro o
  obtain ⟨z,t,full,same⟩ := (odd_update_iff g c h e tips).mp o
  obtain ⟨u,s,r,a,b⟩ := normalize t full same
  refine ⟨{v ∈ (univ : Finset V) | u v ≠ x v},(query _ _ _ _ _).mpr ?_⟩
  rw [← unpack tips e.ne r a b]
  exact (face_image g D sph order).mp (subtract h s)

/-- The columns and loads come from the actual drawing. Only the two
openings have to be supplied. They do not have to come from one class. -/
theorem two_targets (rim : Rim G (around D) i j k l m)
    (p : FaceLaw D.toRotationSystem x) (ij : only x i j)
    (q : FaceLaw D.toRotationSystem y) (kl : only y k l) :
    TaitColorable G ↔ Request D.toRotationSystem i j x ∨ Request D.toRotationSystem k l y := by
  obtain ⟨A,c,r⟩ := surface g D sph
  have a := (face_image g D sph r).mpr p
  have b := (face_image g D sph r).mpr q
  rw [requested g D sph c r rim.ij a ij,requested g D sph c r rim.kl b kl]
  exact two_contacts g c (around_rho D sph g) r rim a ij b kl

theorem pair_input (nt : ¬TaitColorable G)
    (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f) (ij : G.Adj i j) :
    ∃ x, FaceLaw D.toRotationSystem x ∧ only x i j := by
  obtain ⟨A,_,o⟩ := surface g D sph
  obtain ⟨_,s⟩ := all i j ij
  obtain ⟨x,h,t⟩ := supply g A nt s
  exact ⟨x,(face_image g D sph o).mp h,t⟩

omit g sph in
theorem picked_iff (g : Geometry G)
    (rim : Rim G (around D) i j k l m)
    (s : BridgelessSphericalCubicMapData D.toRotationSystem)
    (nx : ∃ x, FaceLaw D.toRotationSystem x ∧ only x i j)
    (ny : ∃ y, FaceLaw D.toRotationSystem y ∧ only y k l) :
    TaitColorable G ↔
      ∀ x y, FaceLaw D.toRotationSystem x → only x i j →
        FaceLaw D.toRotationSystem y → only y k l →
        Request D.toRotationSystem i j x ∨ Request D.toRotationSystem k l y := by
  refine ⟨fun h a b x u y v => (two_targets g D s rim x u y v).mp h,?_⟩
  obtain ⟨x,t,n⟩ := nx
  obtain ⟨y,p,h⟩ := ny
  exact fun q => (two_targets g D s rim t n p h).mpr (q x y t n p h)

end
end FourColor.Augment.Local.Sign
