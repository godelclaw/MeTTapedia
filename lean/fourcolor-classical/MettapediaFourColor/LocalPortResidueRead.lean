import MettapediaFourColor.LocalPortResidueTurns

/-!
# Reading vertex names from a single integrated field

Read the edge label plus the directed difference at its tail. All
darts based at the same unmarked vertex give the same answer.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
open Mettapedia.GraphTheory.FourColor GoertzelV24FaceOrbitIncidence
open SphericalTurns
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {R : RotationSystem V E} {A : V → Prop} {z : R.D → K}
  (geo : EulerianSphere.Geometry R)

variable {x : E → K}

def read (R : RotationSystem V E) (x : E → K) (z : R.D → K) (d : R.D) :=
  x (R.edgeOf d) + z d

def Lift (R : RotationSystem V E) (A : V → Prop) (z : R.D → K) (x : E → K) :=
  ∀ d, x (R.edgeOf (R.rho d)) - x (R.edgeOf d) = turn R A z d

theorem Lift.rotate (b : Lift R A z x) {d : R.D} (off : ¬ A (R.vertOf d)) :
    read R x z (R.rho d) = read R x z d := by
  have t := b d
  rw [turn,ite_eq_right off] at t
  unfold read
  linear_combination t

include geo in
theorem Lift.coherent (b : Lift R A z x) {d e : R.D}
    (eq : R.vertOf d = R.vertOf e) (off : ¬ A (R.vertOf d)) :
    read R x z d = read R x z e := by
  obtain ⟨n,rfl⟩ := (geo.cyclic d e eq).exists_nat_pow_eq
  clear eq
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    apply ih.trans
    symm
    apply b.rotate
    have same : ∀ k : ℕ, R.vertOf ((R.rho ^ k) d) = R.vertOf d := by
      intro k
      induction k with
      | zero => rfl
      | succ k h => rw [pow_succ',Equiv.Perm.mul_apply,R.vert_rho,h]
    rwa [same]

theorem Motion.delta (p : Motion R A z) (x : E → K) (d : R.D) :
    read R x z (R.alpha d) - read R x z d = z d := by
  unfold read
  rw [R.edge_alpha,p.skew]
  exact (show ∀ i j : K, i + -j - (i + j) = j by decide +kernel) _ _

def Records (R : RotationSystem V E) (A : V → Prop) (w : V → K) (z : R.D → K) :=
  ∀ d, free R A d → w (R.vertOf (R.alpha d)) - w (R.vertOf d) = z d

include geo in
theorem Motion.readback (a : Apart R A) (p : Motion R A z) :
    ∃ w, Records R A w z := by
  obtain ⟨x,hx⟩ := lift_edges geo a p
  have l : Lift R A z x := hx
  choose base atBase using EulerianSphere.vertex_surjective R geo
  let w (v : V) := read R x z (base v)
  have here (d : R.D) (off : ¬ A (R.vertOf d)) : w (R.vertOf d) = read R x z d :=
    Lift.coherent geo l (atBase _) (by rwa [atBase])
  have r : Records R A w z := by
    intro d f
    rw [here d f.1,here _ f.2]
    exact p.delta x d
  exact ⟨w,r⟩

include geo in
theorem recover (a : Apart R A) (p : Pattern R A z) (h : Closed R A z) :
    ∃ w, Naming R A w ∧ Records R A w z := by
  obtain ⟨w,r⟩ := Motion.readback geo a (p.motion h)
  refine ⟨w,fun d f e => (p.live d).mpr f ?_,r⟩
  rw [← r d f,e,sub_self]

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
