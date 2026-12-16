import Mettapedia.Combinatorics.WitnessRigidity.TwoEquations
import Mettapedia.Combinatorics.WitnessRigidity.TwelvePoints

/-!
# One nonlinear equation necessarily accepts two extra points

Even an unlimited collection of affine equations cannot remove these
false positives. The interpolation certificate applies after arbitrary
quadratic combinations of the physical variables.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace ConferenceSection

variable {g : Finset Site → F}

theorem quadratic_rule (h : DegreeLE g 2) : Rule (fun x => g (point x)) := by
  apply h.test_two point quadratic_law
  · rw [← feature_one]
    exact feature_rule 5
  · intro i
    simp_rw [point_bit]
    exact feature_rule _
  intro i j
  simp_rw [point_bit]
  exact pair_features _ _

theorem affine_rule (h : LinearForm g) : AffineRule (fun x => g (point x)) := by
  apply h.test point affine_law
  · rw [← feature_one]
    exact affine_features 5
  intro i
  simp_rw [point_bit]
  exact affine_features _

theorem sample_zero (h : ∀ x, table x ≠ 0 → g x = 0) (i : ℕ) (hi : i < 12) :
    g (point (good i)) = 0 := h _ (accepted_in ⟨i,hi⟩)

theorem affine_zeros (h : LinearForm g) (zero : ∀ x, table x ≠ 0 → g x = 0)
    (t : Fin 20) : g (rejected t) = 0 :=
  (affine_rule h).zeros (sample_zero zero) t

theorem two_extra (h : DegreeLE g 2) (zero : ∀ x, table x ≠ 0 → g x = 0) :
    ∃ x y, x ≠ y ∧ table x = 0 ∧ table y = 0 ∧ g x = 0 ∧ g y = 0 ∧
      ∀ E : Finset Site → F, LinearForm E → (∀ z, table z ≠ 0 → E z = 0) → E x = 0 ∧ E y = 0 := by
  obtain ⟨i,j,ne,hi,hj⟩ := (quadratic_rule h).two_zeros (sample_zero zero)
  exact ⟨rejected i,rejected j,fun e => ne (rejected_inj e),rejected_out i,rejected_out j,hi,hj,
    fun _ e hz => ⟨affine_zeros e hz i,affine_zeros e hz j⟩⟩

theorem no_single {J : Type*} (E : J → Finset Site → F) (lin : ∀ i, LinearForm (E i))
    (h : DegreeLE g 2) :
    ¬ ∀ x, table x ≠ 0 ↔ (∀ i, E i x = 0) ∧ g x = 0 := by
  intro e
  obtain ⟨x,_,_,out,_,hx,_,a⟩ := two_extra h (fun x hx => ((e x).mp hx).2)
  exact (e x).mpr ⟨fun i => (a (E i) (lin i) (fun y hy => ((e y).mp hy).1 i)).1,hx⟩ out

theorem sharp :
    Indicator table ∧ DegreeLE table 7 ∧ weight table = 12 ∧
    2 * weight table = 3 * 2^(Fintype.card Site - 7) ∧
    Presentation table (Exceptional table 3) ∧ ¬ Presentation table False := by
  have t : 2 * weight table = 3 * 2^3 := by rw [weight_eq]; decide
  have size : Fintype.card Site = 7+3 := by simp [Site]
  refine ⟨indicator,degree,weight_eq,by rw [size]; exact t,degree.two_equations size t.le,?_⟩
  rintro ⟨E,g,h,lin,dg,_,e,hz⟩
  exact no_single E lin dg (fun x => by simpa [hz.resolve_right id] using e x)

end ConferenceSection

end Mettapedia.Combinatorics.WitnessRigidity
