import MettapediaFourColor.LocalPortResidueMotion

/-!
# A second presentation by linear vertex equations

One row per blank triangle suffices. The two presentations agree
also on motions that vanish on some of the demanded edges.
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

variable {w : V → K}

def Flat (R : RotationSystem V E) (A : V → Prop) (w : V → K) :=
  ∀ d, free R A d → free R A (R.phi d) →
    w (R.vertOf d) + w (R.vertOf (R.alpha d)) + w (R.vertOf (R.alpha (R.phi d))) = 0

theorem equal_steps : ∀ i j k : K, k - j = j - i ↔ i + j + k = 0 := by decide +kernel

theorem Motion.flat (p : Motion R A z) (r : Records R A w z) : Flat R A w := by
  intro d f i
  have e := p.blank d f i
  rw [← r _ i,← r _ f,head_eq] at e
  exact (equal_steps _ _ _).mp e

theorem Motion.agrees (p : Motion R A z) (r : Records R A w z) : write R A w = z := by
  funext d
  by_cases f : free R A d
  · rw [write,ite_eq_left f,r _ f]
  rw [write,ite_eq_right f,p.fixed _ f]

include geo in
theorem Flat.motion (a : Apart R A) (p : Flat R A w) : Motion R A (write R A w) := by
  refine ⟨?_,fun d f => ite_eq_right f,?_,closed_write geo a w⟩
  · intro d
    unfold write
    simp only [rev,R.alpha_involutive]
    split <;> abel
  intro d f i
  rw [write,ite_eq_left i,write,ite_eq_left f,head_eq]
  exact (equal_steps _ _ _).mpr (p d f i)

include geo in
theorem exact_coordinates (a : Apart R A) :
    z ∈ space R A ↔ ∃ w, Flat R A w ∧ write R A w = z := by
  change Motion R A z ↔ _
  constructor
  · intro p
    obtain ⟨w,r⟩ := Motion.readback geo a p
    exact ⟨w,p.flat r,p.agrees r⟩
  rintro ⟨w,h,rfl⟩
  exact Flat.motion geo a h

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
