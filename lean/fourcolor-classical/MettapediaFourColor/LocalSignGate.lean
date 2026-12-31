import MettapediaFourColor.LocalSignTarget

/-!
# Actual subset targets at a residual obstruction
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

def Exposed {E : Type} [Fintype E] [DecidableEq E] (R : RotationSystem.{0, 0, 0} V E)
    (x : V → Trit) (i j : V) :=
  FaceLaw R x ∧ only x i j

def Blocked (G : SimpleGraph V) [DecidableRel G.Adj] (D : Data G) :=
  ∀ i j, G.Adj i j → (∃ x, Exposed D.toRotationSystem x i j) ∧
    ∀ x, Exposed D.toRotationSystem x i j → ¬Request D.toRotationSystem i j x

variable (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)

include g sph in
theorem no_target (nt : ¬TaitColorable G)
    (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f) : Blocked G D := by
  obtain ⟨A,c,o⟩ := surface g D sph
  refine fun i j ij => ⟨pair_input g D sph nt all ij,?_⟩
  rintro x ⟨t,tips⟩ q
  have a := (face_image g D sph o).mpr t
  obtain ⟨_,u,p,s⟩ := (requested g D sph c o ij a tips).mp q
  exact nt (finish_by_parity g c a u ij tips p s).2

include g sph in
theorem blocked_iff (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f) :
    Blocked G D ↔ ¬TaitColorable G := by
  refine ⟨?_,fun h => no_target g D sph h all⟩
  intro b ok
  obtain ⟨i,j,k,l,m,r⟩ := has_rim D sph g
  obtain ⟨⟨x,h⟩,noX⟩ := b i j r.ij
  obtain ⟨⟨y,t⟩,noY⟩ := b k l r.kl
  exact ((two_targets g D sph r h.1 h.2 t.1 t.2).mp ok).elim (noX _ h) (noY _ t)

/-- The only unproved input below. This version asks for a subset on
one edge anywhere, under the size and connectivity restrictions.
It refers only to the sphere and the vertex-face incidences. -/
def Selection : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Data G), BridgelessSphericalCubicMapData D.toRotationSystem →
    CubicDualInternallySixConnected G → 20 ≤ Fintype.card V → Geometry G → ¬ Blocked G D

theorem gain_of_selection (h : Selection) : ResidualGain := by
  intro W _ _ H _ data sphere six n geom all r U state
  by_contra fail
  apply h H data sphere six n geom
  exact no_target geom data sphere (fun t => fail (gain_of_tait geom state.narrow t)) all

theorem fourColor_of_selection (h : Selection) : FourColorTheorem :=
  fourColor_of_residual (gain_of_selection h)

theorem drawing_of_selection (h : Selection) {W : Type*} [Finite W] {H : SimpleGraph W}
    (d : PlaneDrawing H) : H.Colorable 4 :=
  drawing_of_residual (gain_of_selection h) d

end
end FourColor.Augment.Local.Sign
