import MettapediaFourColor.LocalMinimum
import MettapediaFourColor.LocalEuler
import MettapediaFourColor.AugmentReference

/-!
# A one-pair target for the spherical geometric step

One-zero flows are supplied independently for *each* edge by the
smaller-map argument. The exchange principle below remains open.
The reduction to a minimal map uses the Gonthier–Werner argument
in Chris Emery's Lean port.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24TwoEdgeCutMinimality GoertzelV24SimpleGraphTaitBridge
open GoertzelV24FaceDualConnectedness ReferenceRotationRealization
open GoertzelV24CubicSmallBoundaryCycle

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

/-- New compulsory edges and rematches must pay for deletions and
losses. Equality is useful only when fewer compulsory edges remain. -/
def Better {V : Type} (G : SimpleGraph V) [Fintype V] (p q : V → F2) :=
  Good G q ∧ (released G p q + loss G p q < released G q p + loss G q p ∨
    (released G p q + loss G p q = released G q p + loss G q p ∧
     released G q p < released G p q))

/-- The outstanding geometric implication, with no noncolourability
or optimality assumption. Only deficiency two enters. -/
def OnePair : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (data : Data G), BridgelessSphericalCubicMapData data.toRotationSystem →
    CubicDualInternallySixConnected G → 20 ≤ Fintype.card V → Geometry G →
    (∀ i j, G.Adj i j → ∃ f, Single G i j f) →
    ∀ p D, Narrow G p D → ∃ q, Better G p q

theorem no_minimal_one (h : OnePair) {D : Type} [Finite D] (A : Hypermap D) :
    ¬ A.MinimalCounterExample := by
  classical
  intro small
  cases isEmpty_or_nonempty D with
  | inl empty =>
    exact small.noncolorable ⟨fun _ => 0, fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  | inr ne =>
    let := Fintype.ofFinite D
    let x := Classical.choice ne
    let R := minimalRotation A small x
    let G := rotationPrimalGraph R
    let : DecidableRel G.Adj := Classical.decRel _
    let data : Data G := minimalGraphData A small x
    have minimal : GraphBackedVertexMinimalTaitCounterexample data :=
      minimal_graphbacked A small x
    have internal := cubicDualInternallySixConnected_of_vertexMinimalTaitCounterexample data minimal
    have bound := minimal_twenty_vertices A small x
    have cubic := data.toRotationSystem_isCubic_iff.mp minimal.spherical.cubic
    have big := lt_of_lt_of_le (by decide : 10 < 20) bound
    obtain ⟨tri,sq⟩ := PartialCubicDartSeparation.Realization.girth_of_cyclicallyFive
      data (fun v => (degree_instance_independent v _ _).trans (cubic v))
        internal.1 (lt_trans (by decide : 6 < 10) big)
    have conn := minimal.primalConnected
    rw [GoertzelV24SimpleGraphFaceDualConnectedness.rotationPrimalGraph_toRotationSystem_eq] at conn
    have g : Geometry G :=
      ⟨fun v => (degree_instance_independent v _ _).trans (cubic v),
        fun {a b d} => tri a b d,
        fun {a b d e} ab bd de ea ne' => Classical.byContradiction
          (sq a b d e ab bd de ea ne'),conn,big⟩
    have all := fun i j (e : G.Adj i j) => single_of_minimal data minimal e
    have sphere := minimal.toBridgelessSphericalCubicMapData
    obtain ⟨i,j,k,l,m,rim⟩ := has_rim data sphere g
    obtain ⟨f,s⟩ := all l m rim.lm
    have nt := graphBackedVertexMinimalTaitCounterexample_not_graphTaitColorable data minimal
    obtain ⟨p,D,n,l⟩ := narrow g nt (one_pair g data sphere rim s nt)
    obtain ⟨q,a,b⟩ := h G data minimal.toBridgelessSphericalCubicMapData internal bound g all p D n
    obtain ⟨price,tie⟩ := l.block a
    exact b.elim price.not_gt fun r => (tie r.1.symm).not_gt r.2

theorem fourColor_of_onePair (h : OnePair) : FourColorTheorem :=
  fourColorTheorem_of_unavoidability (no_minimal_one h)

theorem drawing_of_onePair (h : OnePair) {V : Type*} [Finite V] {G : SimpleGraph V}
    (d : PlaneDrawing G) : G.Colorable 4 :=
  d.colorable (fourColor_of_onePair h)

end
end FourColor.Augment.Local
