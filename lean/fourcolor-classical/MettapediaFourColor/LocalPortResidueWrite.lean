import MettapediaFourColor.LocalPortResidueRead

/-!
# The boundary equations are also necessary

Each three-colouring of the unmarked vertices writes a signed
pattern. At a marked hole the sum is a telescoping difference of
the names along its link.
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

def write (R : RotationSystem V E) (A : V → Prop) (w : V → K) (d : R.D) : K :=
  if free R A d then w (R.vertOf (R.alpha d)) - w (R.vertOf d) else 0

theorem rev (R : RotationSystem V E) (A : V → Prop) (d : R.D) :
    free R A (R.alpha d) ↔ free R A d := by
  rw [free,free,R.alpha_involutive,and_comm]

theorem Pattern.agrees (p : Pattern R A z) (r : Records R A w z) :
    write R A w = z := by
  funext d
  by_cases f : free R A d
  · rw [write,ite_eq_left f,r _ f]
  have zero := not_ne_iff.mp (mt (p.live d).mp f)
  rw [write,ite_eq_right f,zero]

include geo in
theorem Naming.pattern (p : Naming R A w) : Pattern R A (write R A w) := by
  constructor
  · intro d
    unfold write
    simp only [rev,R.alpha_involutive]
    split <;> abel
  · intro d
    by_cases f : free R A d
    · rw [write,ite_eq_left f]
      exact iff_of_true (sub_ne_zero.mpr (p d f).symm) f
    rw [write,ite_eq_right f]
    simp [f]
  · intro d f i
    have j : free R A (R.phi (R.phi d)) := by
      rw [free,head_eq,third geo]
      exact ⟨i.2,f.1⟩
    have h := p d f
    have u := p _ i
    have v := p _ j
    rw [head_eq] at u
    rw [head_eq,third geo] at v
    rw [write,ite_eq_left i,write,ite_eq_left f,head_eq]
    exact (show ∀ x y k : K, x ≠ y → y ≠ k → k ≠ x → k - y = y - x
      by decide +kernel) _ _ _ h u v

include geo in
theorem around_tip (d : R.D) :
    R.vertOf (R.alpha (R.phi (R.rho d))) = R.vertOf (R.alpha d) := by
  have g : R.phi (R.alpha d) = R.rho d := by
    change R.rho (R.alpha (R.alpha d)) = _
    rw [R.alpha_involutive]
  rw [← g,third geo]

include geo in
theorem closed_write (a : Apart R A) (w : V → K) : Closed R A (write R A w) := by
  intro v av
  let f (d : R.D) := w (R.vertOf (R.alpha d))
  have around (d : R.D) (h : d ∈ R.dartsAt v) :
      write R A w (R.phi (R.rho d)) = f d - f (R.rho d) := by
    have nd : A (R.vertOf d) := (Finset.mem_filter.mp h).2.symm ▸ av
    have i : free R A (R.phi (R.rho d)) := by
      rw [free,head_eq,around_tip geo]
      exact ⟨a _ (by rwa [R.vert_rho]),a _ nd⟩
    rw [write,ite_eq_left i,head_eq,around_tip geo]
  unfold loadAt
  rw [← rho_sum R (fun d => write R A w (R.phi d)),Finset.sum_congr rfl around]
  rw [Finset.sum_sub_distrib,rho_sum,sub_self]

include geo in
theorem criterion (a : Apart R A) :
    (∃ w, Naming R A w) ↔ ∃ z, Pattern R A z ∧ Closed R A z := by
  constructor
  · rintro ⟨w,p⟩
    exact ⟨_,Naming.pattern geo p,closed_write geo a w⟩
  rintro ⟨z,p,h⟩
  obtain ⟨w,u,_⟩ := recover geo a p h
  exact ⟨w,u⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
