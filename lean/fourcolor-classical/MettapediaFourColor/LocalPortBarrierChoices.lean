import MettapediaFourColor.LocalPortBarrierCriterion

/-!
# Two global matching witnesses from the same exterior

The geometry supplies both fillings before any parity test is made.
Their common edges are precisely the exterior matching. The obstruction
test in each case uses the loops of these actual witnesses.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24FaceOrbitIncidence
open GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {A B C S W : Finset V} {x y z : V} {w : Fin 6 ↪ V} (g : Geometry K)
open GoertzelV24OrbitFaceCyclicOrder
variable {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
variable {n : ℕ} {u : Fin n ↪ V} {s t : Fin n → Fin n} {M X Y : SimpleGraph V}
  {p q : Fin n → Fin 3} {r l : Fin n}
variable {v : Fin 8 ↪ V} {R : V → V → V}

structure Choices (K : SimpleGraph V) (u : Fin n ↪ V) (s t : Fin n → Fin n)
    (p q : Fin n → Fin 3) : Prop where
  shape : BoundaryPair K u s t
  available : ∃ M, OutsidePair K M (rimSet u)
  both : ∀ M, OutsidePair K M (rimSet u) →
    Local.Full K (fill M u s) ∧ Local.Full K (fill M u t) ∧
    fill M u s ⊓ fill M u t = M ∧
    (FailsBoth K M u s t p q ↔ ¬ (Ready K (fill M u s) ∨ Ready K (fill M u t)))

include g in
theorem choices_of (pair : BoundaryPair K u s t) (out : Covered K (rimSet u))
    (h : Groups t p q r l) (k : Groups s q p r l)
    (connect : ∀ M, OutsidePair K M (rimSet u) →
      (K \ fill M u s).Reachable (u r) (u l) ∧
      (K \ fill M u t).Reachable (u r) (u l)) :
    Choices K u s t p q := by
  refine ⟨pair,out.lift_pair,fun M m => ⟨m.complete pair.left,m.complete pair.right,
    pair.left.common pair.right pair.distinct M,?_⟩⟩
  exact criterion g pair m h k (connect M m).1 (connect M m).2

include sphere g in
theorem Marked.choices (internal : CubicDualInternallySixConnected K) (h : Marked D w) :
    Choices K w even6 odd6 left6 right6 :=
  choices_of g h.toHex.boundary (h.bare g sphere internal) groups_six.1 groups_six.2
    (fun _ _ => ⟨.refl _,.refl _⟩)

include sphere g in
theorem Joined.choices (internal : CubicDualInternallySixConnected K) (h : Joined K R v) :
    Choices K v even8 odd8 left8 right8 := by
  apply choices_of g h.boundary (h.bare g sphere internal) groups_eight.1 groups_eight.2
  intro M m
  have link (a : Fin 8 → Fin 8) (b : Scheme K v a) (d : a 0 ≠ 4) :
      (K \ fill M v a).Adj (v 0) (v 4) := by
    refine ⟨h.bottom.mi,fun take => ?_⟩
    rcases (b.read _ _).mp take with e|⟨j,w,t⟩
    · exact m.out e (on_rim _ _)
    have := v.injective w
    subst j
    exact d (v.injective t)
  exact ⟨(link _ h.boundary.left (by decide)).reachable,
    (link _ h.boundary.right (by decide)).reachable⟩

variable {z : V → F2} {U : Finset V}

include g in
theorem Choices.gain (a : Choices K u s t p q) (state : Narrow K z U)
    (m : OutsidePair K M (rimSet u)) (clear : ¬ FailsBoth K M u s t p q) :
    ∃ f, Better K z f := by
  have ok := ((a.both M m).2.2.2).not.mp clear
  apply gain_of_tait g state
  rcases not_not.mp ok with ⟨b,_,c,d⟩|⟨b,_,c,d⟩ <;> exact duet_finish g b c d

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
