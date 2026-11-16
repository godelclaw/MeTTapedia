import MettapediaFourColor.EulerianDartGeometry
import Mettapedia.GraphTheory.FourColor.GoertzelV24RotationSpliceConstructor

/-!
# Face darts of a triangular disk double

Keep the nonouter original face darts in two sheets. Internal edges retain
their two sheet identities; exposed edges are paired across the sheets.
Only original boundary vertices are identified. The back sheet reverses
facial orientation. No colouring or Eulerian output is an input.
-/
namespace FourColor.TriangularDiskDouble
open Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24RotationSpliceConstructor

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E)

def outer : OrbitFace R := dartOrbitFace R R.outer
abbrev Inner := {d : R.D // dartOrbitFace R d ≠ outer R}
def boundary (v : V) : Prop := ∃ d : R.D, dartOrbitFace R d = outer R ∧ R.vertOf d = v
abbrev Vertex := (Bool × {v : V // ¬ boundary R v}) ⊕ {v : V // boundary R v}
abbrev Dart := Bool × Inner R

def place (side : Bool) (v : V) : Vertex R :=
  if member : boundary R v then .inr ⟨v,member⟩ else .inl (side,⟨v,member⟩)

def read : Vertex R → V
  | .inl (_,v) => v.val
  | .inr v => v.val

@[simp] theorem read_place (side : Bool) (v : V) : read R (place R side v) = v := by
  simp only [place]
  split_ifs <;> rfl

theorem place_boundary (side other : Bool) (v : V) (member : boundary R v) :
    place R side v = place R other v := by simp [place,member]

def innerPhi : Perm (Inner R) :=
  R.phi.subtypePerm (fun d => by simp only [dartOrbitFace_phi_eq])

@[simp] theorem phi_val (d : Inner R) : (innerPhi R d).val = R.phi d.val := rfl
@[simp] theorem phi_inv_val (d : Inner R) :
    ((innerPhi R).symm d).val = R.phi.symm d.val := rfl

def exposed (d : Inner R) : Prop := dartOrbitFace R (R.alpha d.val) = outer R

def flip : Dart R → Dart R
  | (side,d) => if h : exposed R d then (!side,d)
      else (side,⟨R.alpha d.val,h⟩)

theorem flip_flip (d : Dart R) : flip R (flip R d) = d := by
  rcases d with ⟨side,d⟩
  by_cases h : exposed R d
  · simp [flip,h]
  · have first : flip R (side,d) = (side,(⟨R.alpha d.val,h⟩ : Inner R)) := by
      simp only [flip,dif_neg h]
    rw [first]
    have inner : ¬ exposed R (⟨R.alpha d.val,h⟩ : Inner R) := by
      change dartOrbitFace R (R.alpha (R.alpha d.val)) ≠ outer R
      simpa only [R.alpha_involutive] using d.property
    rw [flip,dif_neg inner]
    exact Prod.ext rfl (Subtype.ext (R.alpha_involutive d.val))

def alpha : Perm (Dart R) := ⟨flip R,flip R,flip_flip R,flip_flip R⟩

def face : Perm (Dart R) where
  toFun d := (d.1,if d.1 then (innerPhi R).symm d.2 else innerPhi R d.2)
  invFun d := (d.1,if d.1 then innerPhi R d.2 else (innerPhi R).symm d.2)
  left_inv d := by rcases d with ⟨side,d⟩; cases side <;> simp
  right_inv d := by rcases d with ⟨side,d⟩; cases side <;> simp

def source : Dart R → Vertex R
  | (false,d) => place R false (R.vertOf d.val)
  | (true,d) => place R true (R.vertOf (R.phi d.val))

theorem source_phi (d : R.D) : R.vertOf (R.phi d) = R.vertOf (R.alpha d) :=
  R.vert_rho (R.alpha d)

private theorem source_phi_alpha (d : R.D) : R.vertOf (R.phi (R.alpha d)) = R.vertOf d := by
  rw [source_phi,R.alpha_involutive]

theorem exposed_ends (d : Inner R) (h : exposed R d) :
    boundary R (R.vertOf d.val) ∧ boundary R (R.vertOf (R.phi d.val)) := by
  refine ⟨⟨R.phi (R.alpha d.val),?_,source_phi_alpha R d.val⟩,?_⟩
  · rw [dartOrbitFace_phi_eq]
    exact h
  · exact ⟨R.alpha d.val,h,(source_phi R d.val).symm⟩

def rho : Perm (Dart R) := face R * alpha R

theorem source_turn (d : Dart R) : source R (rho R d) = source R d := by
  rcases d with ⟨side,d⟩
  cases side
  · by_cases h : exposed R d
    · have ends := exposed_ends R d h
      simp only [rho,Perm.mul_apply,alpha,Equiv.coe_fn_mk,flip,dif_pos h,face,
        Bool.not_false,Bool.false_eq_true,↓reduceIte,source,phi_inv_val]
      rw [Equiv.apply_symm_apply]
      exact place_boundary R true false _ ends.1
    · simp only [rho,Perm.mul_apply,alpha,Equiv.coe_fn_mk,flip,dif_neg h,face,
        Bool.false_eq_true,↓reduceIte,source,phi_val]
      rw [source_phi_alpha]
  · by_cases h : exposed R d
    · have ends := exposed_ends R d h
      simp only [rho,Perm.mul_apply,alpha,Equiv.coe_fn_mk,flip,dif_pos h,face,
        Bool.not_true,Bool.false_eq_true,↓reduceIte,source,phi_val]
      exact place_boundary R false true _ ends.2
    · simp only [rho,Perm.mul_apply,alpha,Equiv.coe_fn_mk,flip,dif_neg h,face,
        ↓reduceIte,source,phi_inv_val]
      rw [Equiv.apply_symm_apply,source_phi]

theorem no_self_loops (d : Dart R) : source R d ≠ source R (flip R d) := by
  intro equal
  have value := congrArg (read R) equal
  rcases d with ⟨side,d⟩
  cases side <;> by_cases h : exposed R d
  all_goals simp [flip,h,source] at value
  · exact R.no_self_loops d.val (value.trans (source_phi R d.val))
  · exact R.no_self_loops d.val value
  · exact R.no_self_loops d.val ((source_phi R d.val).symm.trans value).symm
  · have bad : R.vertOf (R.alpha d.val) = R.vertOf d.val := by
      simpa only [R.vert_rho,R.alpha_involutive] using value
    exact R.no_self_loops d.val bad.symm

def raw (root : Inner R) : RewiredDartSystem (Vertex R) (Dart R) where
  vertOf := source R
  alpha := alpha R
  rho := rho R
  alpha_involutive := flip_flip R
  alpha_fixfree d equal := no_self_loops R d (congrArg (source R) equal).symm
  vert_rho := source_turn R
  outer := (false,root)
  no_self_loops := no_self_loops R

def system (root : Inner R) : RotationSystem (Vertex R) (raw R root).Edge :=
  (raw R root).toRotationSystem

theorem native_face (root : Inner R) (d : Dart R) :
    (system R root).phi d = face R d := by
  change face R (flip R (flip R d)) = _
  rw [flip_flip]

end
end FourColor.TriangularDiskDouble
