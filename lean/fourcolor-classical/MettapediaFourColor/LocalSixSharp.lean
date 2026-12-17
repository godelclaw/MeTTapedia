import MettapediaFourColor.LocalCubeChoice
import MettapediaFourColor.LocalCubeMap

/-!
# The least universal width of unrestricted completion is six

The upper bound is relative to the existence of a colouring. The lower
bound uses an independently coloured spherical graph, and holds even
for one of its maximum cuts. Another cut of the same size succeeds
strictly with one edit per step.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24TwoEdgeCutMinimality SimpleGraphDartRotation
open GoertzelV24SimpleGraphFaceDualConnectedness GoertzelV24CubicSmallBoundaryCycle
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem Walk.widen {V : Type} {G : SimpleGraph V} {k l : ℕ} (h : k ≤ l)
    {a b : Actual G} (w : Walk (Width k) a b) : Walk (Width l) a b := by
  induction w with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨E,k,e⟩ := step
    exact .tail ih ⟨E,Nat.le_trans k h,e⟩

namespace Dod
open TwoCellCycleObstruction

abbrev hard := now (base (peak.stable geometry))

theorem isolated {b : Actual graph} (w : Walk (Width 5) hard b) : b.val.1 = start := by
  induction w with
  | refl => rfl
  | @tail x y _ z ih =>
    apply fixed y.property
    rw [← ih]
    exact z

theorem missed {b : Actual graph} (w : Walk (Width 5) hard b) : Free b.val.1 0 := by
  rw [isolated w]
  intro y h
  have n : ∀ d : CubicRotationByteCertificate.Position 20, d.1 = 0 →
      seed d.1 ≠ seed (code.mate d).1 := by decide +kernel
  obtain ⟨⟨d,r,e⟩,m⟩ := h
  exact n d r ((congrArg seed r).trans (m.trans (congrArg seed e.symm)))

theorem colour : TaitColorable graph :=
  Augment.terminal (hasCubicIncidentEdgeTriples_of_degree_eq_three geometry.cubic) path done

theorem contrast :
    BridgelessSphericalCubicMapData data.toRotationSystem ∧
    CubicDualInternallySixConnected graph ∧ TaitColorable graph ∧
    Peak graph seed ∧ Peak graph other ∧
    (∀ b : Actual graph, Walk (Width 5) hard b → Free b.val.1 0) ∧
    Walk (Twin graph) hard (now path) ∧
    StrictPath (Both graph 1 1) (now (base (other_peak.stable geometry))) (now path) ∧
    (∀ i, ¬Free finish i) :=
  ⟨embedded,six,colour,peak,other_peak,fun _ => missed,twin_connected geometry _ _,
    cheap geometry,done⟩

end Dod

/-- All starts, or all starts at a maximum cut. A supplied Tait colouring
is used only to establish terminal existence. -/
def Completes (k : ℕ) (peaksOnly : Bool) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Data G), BridgelessSphericalCubicMapData D.toRotationSystem →
    CubicDualInternallySixConnected G → 20 ≤ Fintype.card V → TaitColorable G →
    ∀ a : Actual G, (peaksOnly = true → Peak G a.val.2 ∧ a.val.1 = req G a.val.2) →
    ∃ b : Actual G, Walk (Width k) a b ∧ ∀ x, ¬Free b.val.1 x

theorem threshold (k : ℕ) (peaksOnly : Bool) : Completes k peaksOnly ↔ 6 ≤ k := by
  constructor
  · intro h
    obtain ⟨b,w,m⟩ := h TwoCellCycleObstruction.graph Dod.data Dod.embedded Dod.six
      (by decide) Dod.colour Dod.hard (fun _ => ⟨Dod.peak,rfl⟩)
    by_contra! p
    exact m 0 (Dod.missed (w.widen (Nat.le_of_lt_succ p)))
  intro h V _ _ G _ D sphere internal bound t a _
  have reg := D.toRotationSystem_isCubic_iff.mp sphere.spherical.cubic
  obtain ⟨tri,sq⟩ := PartialCubicDartSeparation.Realization.girth_of_cyclicallyFive D
    (fun i => (degree_instance_independent i _ _).trans (reg i)) internal.1 (by omega)
  have conn := sphere.primalConnected
  rw [rotationPrimalGraph_toRotationSystem_eq] at conn
  have g : Geometry G :=
    ⟨fun i => (degree_instance_independent i _ _).trans (reg i),
     fun {a b d} => tri a b d,
     fun {a b d e} ab bd de ea ne => Classical.byContradiction (sq a b d e ab bd de ea ne),
     conn,by omega⟩
  obtain ⟨b,w,m⟩ := (six_iff g a).mpr t
  exact ⟨b,w.widen h,m⟩

end
end FourColor.Augment.Local
