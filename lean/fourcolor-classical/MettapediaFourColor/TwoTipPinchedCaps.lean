import MettapediaFourColor.TwoTipPinchedControl
import MettapediaFourColor.NativeFourContinuation

/-!
# Both diagonal caps of the physical pinched sphere are admitted smaller maps

The actual fourteen-vertex left shore admits either diagonal. Complete
cyclic neighbour lists retain every shore edge and add just that diagonal.
The marked vertex depends on the diagonal: the old core for the first,
and one tip for the second. Both actual spherical maps satisfy the native
induction domain and have seventy-two darts, against the source's 132 darts.
No colouring search or successful-choice assumption supplies admission.
-/
namespace FourColor.TwoTipPinchedCaps

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap GoertzelV24FaceDualConnectedness

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

abbrev W := ↥TwoTipPinchedControl.left

local instance : BEq W := instBEqOfDecidableEq

def row (b : Bool) (v : TwoTipPinchedControl.V) : List TwoTipPinchedControl.V :=
  match v.val with
  | 0 => if b then [14,15,16,17,18,19] else [11,14,15,16,17,18,19]
  | 11 => if b then [1,14,19,5] else [0,19,5,1,14]
  | 14 => if b then [0,19,11,1,15] else [0,11,1,15]
  | 19 => if b then [0,18,5,11,14] else [0,18,5,11]
  | _ => TwoTipPinchedControl.star v

def star (b : Bool) (v : W) : List W :=
  ((row b v.val).filter (· ∈ TwoTipPinchedControl.left)).attach.map
    fun w => ⟨w.val,by
      have passed : decide (w.val ∈ TwoTipPinchedControl.left) = true :=
        (List.mem_filter.mp w.property).2
      exact of_decide_eq_true passed⟩

theorem symmetric : ∀ b : Bool, ∀ u v : W, v ∈ star b u → u ∈ star b v :=
  by decide +kernel
theorem loopless : ∀ b : Bool, ∀ v : W, v ∉ star b v := by decide +kernel
theorem nodup : ∀ b : Bool, ∀ v : W, (star b v).Nodup := by decide +kernel

abbrev graph (b : Bool) := FiniteStarRotation.graph (star b) (symmetric b) (loopless b)
instance (b : Bool) : DecidableRel (graph b).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∈ star b _))
instance (b : Bool) : (graph b).LocallyFinite :=
  fun v => Subtype.fintype (fun w => (graph b).Adj v w)

theorem steps : ∀ b, FiniteStarRotation.Steps (star b) := by
  unfold FiniteStarRotation.Steps
  decide +kernel

def outer (b : Bool) : (graph b).Dart :=
  ⟨(⟨0,by decide⟩,⟨14,by decide⟩),by cases b <;> decide +kernel⟩
def rotation (b : Bool) :=
  FiniteStarRotation.rotation (star b) (symmetric b) (loopless b) (steps b) (outer b)

theorem reaches : ∀ b (u : W), (star b u).all (fun v => (star b u).all (fun w =>
    decide (FiniteStarRotation.walk (star b) u
      (((star b u).idxOf w + (star b u).length - (star b u).idxOf v) %
        (star b u).length) v = w))) = true := by decide +kernel

theorem cyclic (b : Bool) : (rotation b).IsVertexwiseCyclic :=
  FiniteStarRotation.cyclic (star b) (symmetric b) (loopless b) (steps b) (outer b) (reaches b)

theorem triangular : ∀ b, Triangular (rotation b) := by
  unfold Triangular
  decide +kernel

def parent (v : TwoTipPinchedControl.V) : TwoTipPinchedControl.V :=
  ![0,14,15,16,17,18,0,0,0,0,0,14,1,0,0,0,0,0,0,0,0,0,0,0] v

def rank (v : TwoTipPinchedControl.V) : ℕ :=
  ![0,2,2,2,2,2,0,0,0,0,0,2,3,0,1,1,1,1,1,1,0,0,0,0] v

theorem parent_kept : ∀ v : W, parent v.val ∈ TwoTipPinchedControl.left := by decide +kernel
def nativeParent (v : W) : W := ⟨parent v.val,parent_kept v⟩
theorem descending : ∀ b (v : W), v ≠ ⟨0,by decide⟩ →
    nativeParent v ∈ star b v ∧ rank (nativeParent v).val < rank v.val := by decide +kernel

theorem connected (b : Bool) : (graph b).Connected :=
  FiniteStarRotation.connected (star b) (symmetric b) (loopless b)
    ⟨0,by decide⟩ nativeParent (fun v => rank v.val) (descending b)

theorem degree_length (b : Bool) (v : W) : (graph b).degree v = (star b v).length :=
  FiniteStarRotation.degree_eq_length (star b) (symmetric b) (loopless b) (nodup b) v

theorem darts (b : Bool) : Fintype.card (graph b).Dart = 72 := by
  calc
    _ = ∑ v : W, (graph b).degree v := (graph b).dart_card_eq_sum_degrees
    _ = ∑ v : W, (star b v).length := Finset.sum_congr rfl (fun v _ => degree_length b v)
    _ = _ := by cases b <;> decide +kernel

theorem sphere (b : Bool) : SphericalSixStarSupply.Sphere (graph b) (rotation b) :=
  TriangularRotationSphere.of_dart_count (rotation b) (triangular b) (connected b) (cyclic b)
    (by change Fintype.card (graph b).Dart + 12 = 6 * Fintype.card W
        rw [darts]; decide +kernel)

def core (b : Bool) : W := if b then ⟨14,by decide⟩ else ⟨0,by decide⟩

theorem frame : ∀ b,
    (∀ v : W, 3 ≤ (graph b).degree v) ∧
    (∀ v : W, v ≠ core b → (graph b).degree v ≤ 6) ∧
    (∀ v : W, v ≠ core b → ¬ (graph b).Adj (core b) v → 5 ≤ (graph b).degree v) ∧
    (Finset.univ.filter (fun v : W => v ≠ core b ∧ Odd ((graph b).degree v))).card ≤ 12 ∧
    (∃ v : W, (graph b).Adj (core b) v ∧ (graph b).degree v ≤ 4) := by
  simp only [degree_length]
  decide +kernel

theorem shore_edges : ∀ b (u v : W), TwoTipPinchedControl.graph.Adj u.val v.val →
    (graph b).Adj u v := by decide +kernel

theorem adjacency_exact : ∀ b (u v : W), (graph b).Adj u v ↔
    TwoTipPinchedControl.graph.Adj u.val v.val ∨
      (if b then (u.val = 14 ∧ v.val = 19) ∨ (u.val = 19 ∧ v.val = 14)
        else (u.val = 0 ∧ v.val = 11) ∨ (u.val = 11 ∧ v.val = 0)) := by decide +kernel

theorem odd_exact : ∀ b,
    (Finset.univ.filter (fun v : W => v ≠ core b ∧ Odd ((graph b).degree v))).card = 9 := by
  simp only [degree_length]
  decide +kernel

theorem first_diagonal : (graph false).Adj ⟨0,by decide⟩ ⟨11,by decide⟩ := by decide +kernel
theorem second_diagonal : (graph true).Adj ⟨14,by decide⟩ ⟨19,by decide⟩ := by decide +kernel

theorem strict_darts (b : Bool) : Nat.card (rotation b).toRotationSystem.D <
    Nat.card TwoTipPinchedControl.rotation.toRotationSystem.D := by
  change Nat.card (graph b).Dart < Nat.card TwoTipPinchedControl.graph.Dart
  simp only [Nat.card_eq_fintype_card,darts,TwoTipPinchedControl.darts]
  decide

theorem colourable (smaller : NativeTwoSeamContinuation.Smaller
    TwoTipPinchedControl.rotation.toRotationSystem) (b : Bool) : (graph b).Colorable 4 := by
  let S := (rotation b).toRotationSystem
  obtain ⟨minimum,upper,remote,odd,low⟩ := frame b
  have minimum' : ∀ v, 3 ≤ EulerianSphere.degree S v := by
    simpa only [S,EulerianSimpleColouring.degree] using minimum
  have upper' : ∀ v, v ≠ core b → EulerianSphere.degree S v ≤ 6 := by
    simpa only [S,EulerianSimpleColouring.degree] using upper
  have remote' : ∀ v, v ≠ core b → ¬ (rotationPrimalGraph S).Adj (core b) v →
      5 ≤ EulerianSphere.degree S v := by
    simpa only [S,EulerianSimpleColouring.primal,EulerianSimpleColouring.degree] using remote
  have odd' : (NativeCoreParity.oddOutside S (core b)).card ≤ 12 := by
    simpa only [S,NativeCoreParity.oddOutside,EulerianSimpleColouring.degree] using odd
  have low' : ∃ v, (rotationPrimalGraph S).Adj (core b) v ∧ EulerianSphere.degree S v ≤ 4 := by
    simpa only [S,EulerianSimpleColouring.primal,EulerianSimpleColouring.degree] using low
  have supplied := smaller S (core b) (EulerianSphere.ofSimple (rotation b) (sphere b))
    minimum' upper' remote' odd' low' (strict_darts b)
  simpa only [S,EulerianSimpleColouring.primal] using supplied

end
end FourColor.TwoTipPinchedCaps
