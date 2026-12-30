import MettapediaFourColor.StraightAngleLocal
import MettapediaFourColor.EdgeTurnSimple

/-!
# Propagating a common choice through the whole connected sphere
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Port.Wheel Parallel Ternary

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {n : ℕ}

attribute [-instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

open GoertzelV24FaceOrbitIncidence GoertzelV24StellarDualStructure
open GoertzelV24FaceDualConnectedness

inductive Repair
  | thin | tiled | marks

def scanBits (S : Stage) (bits : S.A → F2) (x : S.A) :=
  (List.range (S.word x).1).map (fun i => bits ((S.step.symm ^ i) x))

/-- The palette is on local labels. None of its fields quantify
over maps, embeddings, or vertex colourings. -/
structure Palette (S : Stage) where
  use : S.A → Repair
  bits : S.A → F2
  turn : ∀ x y, S.pairs x y → use (S.step x) = use x
  same : ∀ x y, S.pairs x y → use y = use x
  sparse : ∀ x y, S.pairs x y → use x = .thin → Thin (S.word x)
  panels : ∀ x y, S.pairs x y → use x = .tiled → Tiled (S.word x)
  matchBit : ∀ x y, S.pairs x y → use x = .marks → bits y = bits x
  close : ∀ x y, S.pairs x y → use x = .marks → EdgeTurn.run (scanBits S bits x) = 0

def Endgame := ∃ a b c, Nonempty (Palette (Stage.twice a b c))

variable [DecidableEq W] [DecidableRel G.Adj]
  (sph : SphericalSixStarSupply.Sphere G R)
  {S : Stage} (p : Palette S) {f : G.Dart → S.A} (w : Strand S R f)

include w
include sph in
theorem uniform_mode (x y : G.Dart) : p.use (f x) = p.use (f y) := by
  let value := p.use ∘ f
  have turns (d : G.Dart) : value (R.vertexRotation d) = value d := by
    have e := p.turn _ _ (w.2.1 (R.vertexRotation d))
    rw [← w.1,Equiv.symm_apply_apply] at e
    exact e.symm
  have g := EulerianSphere.ofSimple R sph
  have h := wordReachable_pair_all_of_primalConnected R.toRotationSystem
    g.connected g.cyclic x y
  induction h with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨z,hz,rfl⟩ := step
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl
    · exact ih.trans (turns _).symm
    · exact ih.trans (p.same _ _ (w.2.1 _)).symm

theorem read_marks (d : G.Dart) :
    EdgeTurn.word R.toRotationSystem (p.bits ∘ f) d = scanBits S p.bits (f d) := by
  unfold EdgeTurn.word scanBits
  rw [w.2.2,EulerianSimpleColouring.degree]
  apply congrArg₂ List.map _ rfl
  funext i
  change p.bits (f ((R.vertexRotation ^ i) d)) = p.bits ((S.step.symm ^ i) (f d))
  apply congrArg
  induction i generalizing d with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ,pow_succ,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,ih,previous S.step f w.1]

include geo sph p in
theorem paint : G.Colorable 4 := by
  obtain ⟨x⟩ := sph.connected.nonempty
  have := geo.minimum_degree x
  obtain ⟨y,e⟩ := (G.degree_pos_iff_exists_adj x).mp (by omega)
  let a : G.Dart := ⟨(x,y),e⟩
  have same (d : G.Dart) := uniform_mode sph p w d a
  cases h : p.use (f a) with
  | thin =>
    apply thin_colourable geo
    intro d
    rw [← w.2.2]
    exact p.sparse _ _ (w.2.1 d) ((same d).trans h)
  | tiled =>
    have ok (d : G.Dart) : Tiled (raw R d) := by
      rw [← w.2.2]
      exact p.panels _ _ (w.2.1 d) ((same d).trans h)
    exact HexTurn.tiled_colourable R sph (D := fun x => G.degree x = 5)
      (fun x hx => (G.degree_instance_independent x _ _).trans hx) (Sphere.two_links geo)
      (triples geo ok) (every geo ok)
  | marks =>
    apply (EdgeTurn.criterion R sph).mp
    refine ⟨p.bits ∘ f,fun d => p.matchBit _ _ (w.2.1 d) ((same d).trans h),fun d => ?_⟩
    rw [read_marks p w]
    exact p.close _ _ (w.2.1 d) ((same d).trans h)

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle
