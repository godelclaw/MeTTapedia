import Mettapedia.Combinatorics.WitnessRigidity.TraceExchange

/-!
# Two local moment identities on the legal product
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Trace
open scoped Classical
open Finset Module Locus


theorem letter_first (a b c : F) :
    ∑ p, mark p * (p.2 * (a+p.1*b+p.2*c)) = c := by
  revert a b c
  decide

theorem ignore (p : Letter) : mark p * p.1 = p.1 := by revert p; decide

theorem sum_quadratic (a b c : F) :
    ∑ y : F, (a + y*b + y^2*c) = -c := by
  revert a b c
  decide

theorem sum_linear (a b c : F) : ∑ t : F, t*(a+t*b)*(-c) = b*c := by
  revert a b c
  decide

variable {V : Type*} [AddCommGroup V] [Module F V]

theorem sum_line (Q : Quad V F) (c v : V) :
    ∑ y : F, Q (c+y•v) (c+y•v) = -Q v v := by
  have e (y : F) : Q (c+y•v) (c+y•v) = Q c c + y * (Q c v + Q v c) + y^2 * Q v v := by
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    ring
  simp_rw [e]
  exact sum_quadratic _ _ _

variable {I : Type*} [DecidableEq I]

theorem first (i : I) (c : Word I) (p : Letter) (z : c (.inl i) = 0) :
    install i c p (.inl i) = p.1 := by simp [install,basis,z]

theorem second (i : I) (c : Word I) (p : Letter) (z : c (.inr i) = 0) :
    install i c p (.inr i) = p.2 := by simp [install,basis,z]

variable [Fintype I]

theorem vertical (i : I) (L : Word I →ₗ[F] F) :
    avg (fun x => x (.inr i) * L x) = L (basis (.inr i)) := by
  apply evaluate i
  intro c _ z
  simp_rw [second i c _ z]
  simp only [install,map_add,map_smul,smul_eq_mul]
  exact letter_first _ _ _

theorem radial (i : I) (L : Word I →ₗ[F] F) (Q : Quad (Word I) F)
    (v : L (basis (.inr i)) = 0) :
    avg (fun x => x (.inl i) * (L x * Q x x)) =
      L (basis (.inl i)) * Q (basis (.inr i)) (basis (.inr i)) := by
  apply evaluate i
  intro c z _
  simp_rw [first i c _ z,← mul_assoc,ignore]
  rw [Fintype.sum_prod_type]
  rw [← sum_linear (L c)]
  apply sum_congr rfl
  intro t _
  have e (y : F) : L (install i c (t,y)) = L c + t * L (basis (.inl i)) := by
    simp [install,map_add,v]
  simp_rw [e,← mul_sum]
  rw [← sum_line Q (c + t • basis (.inl i))]
  rfl

end Mettapedia.Combinatorics.WitnessRigidity.Trace
