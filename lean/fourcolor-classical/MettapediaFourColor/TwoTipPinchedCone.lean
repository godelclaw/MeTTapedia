import MettapediaFourColor.TwoTipPinchedDisk
import MettapediaFourColor.QuadrilateralHoleFilling

/-!
# The physical quadrilateral shore has one actual four-valent cone cap

Only four boundary stars change when the cap apex is added. Both spoke
choices use the same fifteen-vertex spherical map. Their exact off-apex
graphs match the two previously admitted diagonal caps.
-/
namespace FourColor.TwoTipPinchedCone

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap GoertzelV24FaceDualConnectedness

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

abbrev W := TwoTipPinchedCaps.W
abbrev C := Option W
local instance : BEq W := instBEqOfDecidableEq
local instance : BEq C := instBEqOfDecidableEq

def star : C → List C
  | none => (List.ofFn TwoTipPinchedDisk.ports).reverse.rotate 3 |>.map some
  | some v =>
    match v.val.val with
    | 0 => (TwoTipPinchedDisk.star v).map some ++ [none]
    | 11 => [some ⟨1,by decide⟩,some (TwoTipPinchedDisk.ports 1),none,
        some (TwoTipPinchedDisk.ports 3),some ⟨5,by decide⟩]
    | 14 => [some (TwoTipPinchedDisk.ports 0),none,some (TwoTipPinchedDisk.ports 2),
        some ⟨1,by decide⟩,some ⟨15,by decide⟩]
    | 19 => [some (TwoTipPinchedDisk.ports 0),some ⟨18,by decide⟩,some ⟨5,by decide⟩,
        some (TwoTipPinchedDisk.ports 2),none]
    | _ => (TwoTipPinchedDisk.star v).map some

theorem symmetric : ∀ u v : C, v ∈ star u → u ∈ star v := by decide +kernel
theorem loopless : ∀ v : C, v ∉ star v := by decide +kernel
theorem nodup : ∀ v : C, (star v).Nodup := by decide +kernel
abbrev graph := FiniteStarRotation.graph star symmetric loopless
instance : DecidableRel graph.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∈ star _))
instance : graph.LocallyFinite := fun v => Subtype.fintype (fun w => graph.Adj v w)

theorem steps : FiniteStarRotation.Steps star := by
  unfold FiniteStarRotation.Steps
  decide +kernel

def outer : graph.Dart := ⟨(none,some (TwoTipPinchedDisk.ports 0)),by decide +kernel⟩
def rotation := FiniteStarRotation.rotation star symmetric loopless steps outer

theorem reaches : ∀ u : C, (star u).all (fun v => (star u).all (fun w =>
    decide (FiniteStarRotation.walk star u
      (((star u).idxOf w + (star u).length - (star u).idxOf v) % (star u).length) v = w))) =
    true := by decide +kernel

theorem cyclic : rotation.IsVertexwiseCyclic :=
  FiniteStarRotation.cyclic star symmetric loopless steps outer reaches
theorem triangular : Triangular rotation := by unfold Triangular; decide +kernel

def parent : C → C
  | none => none
  | some v => if v.val = 0 then none else some (TwoTipPinchedCaps.nativeParent v)
def rank : C → ℕ
  | none => 0
  | some v => TwoTipPinchedCaps.rank v.val + 1
theorem descending : ∀ v : C, v ≠ none → parent v ∈ star v ∧ rank (parent v) < rank v :=
  by decide +kernel
theorem connected : graph.Connected :=
  FiniteStarRotation.connected star symmetric loopless none parent rank descending
theorem degree_length (v : C) : graph.degree v = (star v).length :=
  FiniteStarRotation.degree_eq_length star symmetric loopless nodup v
theorem darts : Fintype.card graph.Dart = 78 := by
  calc
    _ = ∑ v : C, graph.degree v := graph.dart_card_eq_sum_degrees
    _ = ∑ v : C, (star v).length := Finset.sum_congr rfl (fun v _ => degree_length v)
    _ = _ := by decide +kernel
theorem sphere : SphericalSixStarSupply.Sphere graph rotation :=
  TriangularRotationSphere.of_dart_count rotation triangular connected cyclic (by
    change Fintype.card graph.Dart + 12 = 6 * Fintype.card C
    rw [darts]
    decide +kernel)

def chosen (b : Bool) : graph.Dart :=
  if b then ⟨(none,some (TwoTipPinchedDisk.ports 0)),by decide +kernel⟩
  else ⟨(none,some (TwoTipPinchedDisk.ports 1)),by decide +kernel⟩
theorem chosen_at (b : Bool) : (chosen b).fst = none := by cases b <;> rfl

theorem four (b : Bool) : EulerianSphere.degree rotation.toRotationSystem (chosen b).fst = 4 := by
  rw [EulerianSimpleColouring.degree,chosen_at,degree_length]
  decide +kernel

theorem simple (b : Bool) : TriangularFlip.SimpleAt rotation.toRotationSystem (chosen b).fst := by
  intro x y source target same
  apply Dart.ext
  exact Prod.ext (source.trans target.symm) same

theorem geometry : EulerianSphere.Geometry rotation.toRotationSystem :=
  EulerianSphere.ofSimple rotation sphere

theorem model_edges : ∀ b (u v : W), (TwoTipPinchedCaps.graph b).Adj u v ↔
    (rotationPrimalGraph rotation.toRotationSystem).Adj (some u) (some v) ∨
      (some u = TriangularFlip.corner rotation.toRotationSystem (chosen b) 2 ∧
        some v = TriangularFlip.corner rotation.toRotationSystem (chosen b) 3) ∨
      (some u = TriangularFlip.corner rotation.toRotationSystem (chosen b) 3 ∧
        some v = TriangularFlip.corner rotation.toRotationSystem (chosen b) 2) := by
  rw [EulerianSimpleColouring.primal]
  decide +kernel

theorem shore_edges : ∀ u v : W, TwoTipPinchedControl.graph.Adj u.val v.val ↔
    graph.Adj (some u) (some v) := by decide +kernel

end
end FourColor.TwoTipPinchedCone
