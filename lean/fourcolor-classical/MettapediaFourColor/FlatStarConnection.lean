import MettapediaFourColor.NativeCoreLink
import Mathlib.Data.ZMod.Basic

/-!
# A six-direction connection supplied by actual flat vertex stars

Every six-valent cyclic star supplies its own direction index. Reversal
then defines an antisymmetric connection on internal edges. Its sum around
an actual triangular face of six-valent vertices is zero modulo six.
No common vertex phase or plane development is assumed.
-/
namespace FourColor.FlatStarConnection

open Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere EulerianDartGeometry

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (geometry : Geometry R)

def root (v : V) : R.D := (vertex_surjective R geometry v).choose

theorem root_source (v : V) : R.vertOf (root R geometry v) = v :=
  (vertex_surjective R geometry v).choose_spec

def around (v : V) (_six : degree R v = 6) (i : ZMod 6) : {d : R.D // R.vertOf d = v} :=
  ⟨(R.rho^i.val) (root R geometry v), by
    exact (EulerianDartDeletion.vertex_pow R i.val _).trans (root_source R geometry v)⟩

theorem around_bijective (v : V) (six : degree R v = 6) :
    Function.Bijective (around R geometry v six) := by
  have start : root R geometry v ∈ R.dartsAt v := by
    simp only [RotationSystem.dartsAt,Finset.mem_filter,Finset.mem_univ,true_and,root_source]
  constructor
  · intro i j same
    have values := congrArg Subtype.val same
    have powers := ((vertex_cycle R geometry v).pow_apply_eq_pow_apply start).mp values
    change i.val % degree R v = j.val % degree R v at powers
    rw [six,Nat.mod_eq_of_lt (ZMod.val_lt i),Nat.mod_eq_of_lt (ZMod.val_lt j)] at powers
    exact ZMod.val_injective 6 powers
  · intro d
    have member : d.val ∈ R.dartsAt v := by
      simp only [RotationSystem.dartsAt,Finset.mem_filter,Finset.mem_univ,true_and,d.property]
    obtain ⟨i,bound,value⟩ := (vertex_cycle R geometry v).exists_pow_eq start member
    change i < degree R v at bound
    rw [six] at bound
    exact ⟨⟨i,bound⟩,Subtype.ext value⟩

def starEquiv (v : V) (six : degree R v = 6) : ZMod 6 ≃ {d : R.D // R.vertOf d = v} :=
  Equiv.ofBijective (around R geometry v six) (around_bijective R geometry v six)

theorem around_rotation (v : V) (six : degree R v = 6) (i : ZMod 6) :
    (around R geometry v six (i+1)).val = R.rho (around R geometry v six i).val := by
  have atRoot : degree R (R.vertOf (root R geometry v)) = 3 + 3 := by
    rw [root_source,six]
  exact NativeCoreLink.after R (root R geometry v) geometry atRoot i

def indexAt (v : V) (six : degree R v = 6) (d : {d : R.D // R.vertOf d = v}) : ZMod 6 :=
  (starEquiv R geometry v six).symm d

theorem indexAt_rotation (v : V) (six : degree R v = 6)
    (d : {d : R.D // R.vertOf d = v}) :
    indexAt R geometry v six ⟨R.rho d.val,(R.vert_rho _).trans d.property⟩ =
      indexAt R geometry v six d + 1 := by
  let i := indexAt R geometry v six d
  have actual : starEquiv R geometry v six i = d :=
    (starEquiv R geometry v six).apply_symm_apply d
  have step : starEquiv R geometry v six (i+1) =
      ⟨R.rho d.val,(R.vert_rho _).trans d.property⟩ := by
    apply Subtype.ext
    exact (around_rotation R geometry v six i).trans
      (congrArg R.rho (congrArg Subtype.val actual))
  change (starEquiv R geometry v six).symm _ = i+1
  rw [← step,Equiv.symm_apply_apply]

def phase (inside : V → Prop) (flat : ∀ v, inside v → degree R v = 6) (d : R.D) : ZMod 6 :=
  if h : inside (R.vertOf d) then indexAt R geometry (R.vertOf d) (flat _ h) ⟨d,rfl⟩ else 0

theorem phase_at (inside : V → Prop) (flat : ∀ v, inside v → degree R v = 6)
    (v : V) (member : inside v) (d : R.D) (base : R.vertOf d = v) :
    phase R geometry inside flat d = indexAt R geometry v (flat v member) ⟨d,base⟩ := by
  subst v
  simp only [phase,dite_eq_left member]

theorem phase_rotation (inside : V → Prop) (flat : ∀ v, inside v → degree R v = 6)
    (d : R.D) (member : inside (R.vertOf d)) :
    phase R geometry inside flat (R.rho d) = phase R geometry inside flat d + 1 := by
  rw [phase_at R geometry inside flat (R.vertOf d) member (R.rho d) (R.vert_rho d),
    phase_at R geometry inside flat (R.vertOf d) member d rfl]
  exact indexAt_rotation R geometry (R.vertOf d) (flat _ member) ⟨d,rfl⟩

def connection (inside : V → Prop) (flat : ∀ v, inside v → degree R v = 6)
    (d : R.D) : ZMod 6 :=
  phase R geometry inside flat d + 3 - phase R geometry inside flat (R.alpha d)

theorem connection_reverse (inside : V → Prop) (flat : ∀ v, inside v → degree R v = 6)
    (d : R.D) : connection R geometry inside flat (R.alpha d) =
      -connection R geometry inside flat d := by
  simp only [connection,R.alpha_involutive]
  ring_nf
  have opposite : (3 : ZMod 6) = -3 := by decide
  linear_combination opposite

theorem connection_face (inside : V → Prop) (flat : ∀ v, inside v → degree R v = 6)
    (d : R.D) (first : inside (R.vertOf d))
    (second : inside (R.vertOf (R.phi d)))
    (third : inside (R.vertOf (R.phi (R.phi d)))) :
    connection R geometry inside flat d + connection R geometry inside flat (R.phi d) +
      connection R geometry inside flat (R.phi (R.phi d)) = 0 := by
  have next (e : R.D) (member : inside (R.vertOf (R.phi e))) :
      phase R geometry inside flat (R.phi e) =
        phase R geometry inside flat (R.alpha e) + 1 := by
    have atEdge : inside (R.vertOf (R.alpha e)) := by
      simpa only [R.vert_phi_eq_vert_alpha] using member
    exact phase_rotation R geometry inside flat (R.alpha e) atEdge
  have one := next d second
  have two := next (R.phi d) third
  have three := next (R.phi (R.phi d)) (by simpa only [triangular R geometry] using first)
  rw [triangular R geometry] at three
  calc
    _ = (12 : ZMod 6) := by
      simp only [connection]
      linear_combination one + two + three
    _ = 0 := by decide

end
end FourColor.FlatStarConnection

#check FourColor.FlatStarConnection.connection_face
