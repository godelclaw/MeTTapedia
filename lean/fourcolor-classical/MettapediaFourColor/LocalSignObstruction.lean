import MettapediaFourColor.LocalSignEquation
import MettapediaFourColor.LocalReference

/-!
# Opening tests on the abstract cubic graph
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

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (g : Geometry G)


/-- The drawing is absent from both the local charts and this conclusion.
An opening of each *selected* edge suffices to refute compatibility. -/
def Obstructed (G : SimpleGraph V) [DecidableRel G.Adj] :=
  ∃ A : Chart G, ¬ A.Fits

include sph g in
theorem planar : ¬ Obstructed G := fun ⟨A,bad⟩ => bad (fits D sph g A)

/-- A sufficient abstract graph conjecture. The size, cut and degree
premises are inherited from the map reduction. No drawing or rotation
system is among the premises. -/
def SignObstruction : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    CubicDualInternallySixConnected G → 20 ≤ Fintype.card V → Geometry G →
    (∀ i j, G.Adj i j → ∃ f, Single G i j f) → ¬ TaitColorable G → Obstructed G

theorem gain_of_sign (s : SignObstruction) : ResidualGain := by
  intro V _ _ G _ D sph six size g all p U state
  by_contra fail
  have nt : ¬ TaitColorable G := fun t => fail (gain_of_tait g state.narrow t)
  exact planar D sph g (s G six size g all nt)

theorem onePair_of_sign (s : SignObstruction) : OnePair :=
  onePair_of_residual (gain_of_sign s)

theorem fourColor_of_sign (s : SignObstruction) : FourColorTheorem :=
  fourColor_of_onePair (onePair_of_sign s)

theorem drawing_of_sign (s : SignObstruction) {W : Type*} [Finite W] {H : SimpleGraph W}
    (d : PlaneDrawing H) : H.Colorable 4 :=
  drawing_of_onePair (onePair_of_sign s) d

end
end FourColor.Augment.Local.Sign
