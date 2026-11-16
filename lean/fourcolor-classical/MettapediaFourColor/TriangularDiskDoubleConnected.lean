import MettapediaFourColor.DiskInnerConnectivity
import Mettapedia.GraphTheory.Hypermap.Connectivity

/-!
# Connectedness of the native two-sheet disk double

Inner-face connectivity is derived from the original cyclic stars, simple
outer boundary, minimum degree two and connected source graph. An exposed
edge joins the two developed sheets. Thus the constructed dart system has
one component, independently of its later parity or colouring argument.
-/
namespace FourColor.TriangularDiskDouble
open Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor EulerianSphere
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24WordReachability

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E)

def doubleMoves : List (Perm (Dart R)) := [face R,alpha R]

theorem lift_phi (side : Bool) (d : Inner R) :
    WordReachable (doubleMoves R) (side,d) (side,innerPhi R d) := by
  cases side
  · exact wordReachable_step (g := face R) (by simp [doubleMoves]) (false,d)
  · have path := (wordReachable_step (L := doubleMoves R) (g := face R)
      (by simp [doubleMoves]) (true,innerPhi R d)).symm
    change WordReachable (doubleMoves R)
      (true,(innerPhi R).symm (innerPhi R d)) (true,innerPhi R d) at path
    simpa only [Equiv.symm_apply_apply] using path

theorem lift_alpha (side : Bool) (d : Inner R) :
    WordReachable (doubleMoves R) (side,d) (side,innerAlpha R d) := by
  by_cases h : exposed R d
  · have same : innerAlpha R d = d := by simp only [innerAlpha,Equiv.coe_fn_mk,mate,dif_pos h]
    rw [same]
    exact .refl _ _
  · have path := wordReachable_step (L := doubleMoves R) (g := alpha R)
      (by simp [doubleMoves]) (side,d)
    simpa only [alpha,Equiv.coe_fn_mk,flip,dif_neg h,innerAlpha,mate] using path

theorem lift_inner (side : Bool) {d e : Inner R} (path : WordReachable (innerMoves R) d e) :
    WordReachable (doubleMoves R) (side,d) (side,e) := by
  induction path with
  | refl => exact .refl _ _
  | @tail d e prior edge ih =>
    obtain ⟨g,member,rfl⟩ := edge
    simp only [innerMoves,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact ih.trans (lift_phi R side d)
    · exact ih.trans (lift_alpha R side d)

theorem double_connected
    (cyclic : VertexRotationCyclic R)
    (simple : Function.Injective (fun d : OuterDart R => R.vertOf d.val))
    (minimum : ∀ v, 2 ≤ degree R v) (connected : (rotationPrimalGraph R).Connected)
    (a b : Dart R) : WordReachable (doubleMoves R) a b := by
  have second := (edges_have_inner_face R cyclic simple minimum R.outer).resolve_left
    (by intro wrong; exact wrong rfl)
  let seam : Inner R := ⟨R.alpha R.outer,second⟩
  have exposedSeam : exposed R seam := by
    change dartOrbitFace R (R.alpha (R.alpha R.outer)) = outer R
    rw [R.alpha_involutive]
    rfl
  have jump (side : Bool) : WordReachable (doubleMoves R) (side,seam) (!side,seam) := by
    have path := wordReachable_step (L := doubleMoves R) (g := alpha R)
      (by simp [doubleMoves]) (side,seam)
    simpa only [alpha,Equiv.coe_fn_mk,flip,dif_pos exposedSeam] using path
  rcases a with ⟨side,d⟩
  rcases b with ⟨other,e⟩
  by_cases equal : side = other
  · subst other
    exact lift_inner R side (inner_connected R cyclic simple minimum connected d e)
  · have opposite : (!side) = other := by cases side <;> cases other <;> simp_all
    have first := lift_inner R side (inner_connected R cyclic simple minimum connected d seam)
    have last := lift_inner R other (inner_connected R cyclic simple minimum connected seam e)
    exact first.trans ((opposite ▸ jump side).trans last)

theorem component_count (root : Inner R)
    (cyclic : VertexRotationCyclic R)
    (simple : Function.Injective (fun d : OuterDart R => R.vertOf d.val))
    (minimum : ∀ v, 2 ≤ degree R v) (connected : (rotationPrimalGraph R).Connected) :
    Mettapedia.GraphTheory.Hypermap.compCount
      (Mettapedia.GraphTheory.Hypermap.ofRotationSystem (system R root)) = 1 := by
  rw [Mettapedia.GraphTheory.Hypermap.compCount_eq_pair]
  change wordOrbitCount [(system R root).phi,alpha R] = 1
  have same : (system R root).phi = face R := Equiv.ext (native_face R root)
  rw [same]
  change Fintype.card (Quotient (wordSetoid (doubleMoves R))) = 1
  rw [Fintype.card_eq_one_iff]
  refine ⟨Quotient.mk _ (false,root),?_⟩
  intro q
  induction q using Quotient.inductionOn with
  | h d => exact Quotient.sound (double_connected R cyclic simple minimum connected d (false,root))

end
end FourColor.TriangularDiskDouble
