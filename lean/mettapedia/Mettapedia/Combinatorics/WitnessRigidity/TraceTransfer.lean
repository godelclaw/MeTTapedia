import Mettapedia.Combinatorics.WitnessRigidity.TraceSum

/-!
# Transferring constant moments to every selection of output classes
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Trace
open scoped Classical
open Finset Module Locus
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable {P : Vec I → Vec J} {w f : Vec I → F}

omit [DecidableEq J] in
theorem push_test (P : Vec I → Vec J) (f : Vec I → F) (z : Vec J) :
    push P f z = ∑ x ∈ univ.filter (fun x => P x = z), f x := by
  simp [push,sum_filter]

theorem factor (P : Vec I → Vec J) (u : Vec J → F) {c : F}
    (h : ∀ y, push P f y = c) : ∑ x, u (P x) * f x = (∑ y, u y) * c := by
  simp_rw [sum_mul,← h (0 : Vec J)]
  have eq (y : Vec J) : push P f 0 = push P f y := (h 0).trans (h y).symm
  calc
    _ = ∑ x, ∑ y, u y * (f x * (if P x = y then 1 else 0)) := by simp
    _ = ∑ y, u y * push P f 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [eq y,push,mul_sum]

def Factors (P : Vec I → Vec J) (w : Vec I → F) :=
  ∃ g : Vec J → F, ∀ x, w x = g (P x)

theorem transfer (a : Factors P w) (norm : ∑ x, w x = 1)
    (flat : ∀ y z, push P f y = push P f z) (zero : ∑ x, w x * f x = 0)
    (unit : ∀ y z, push P (fun _ => 1) y = push P (fun _ => 1) z) :
    (∀ y, push P f y = 0) ∧ (∀ y, push P (fun _ => 1) y ≠ 0) := by
  obtain ⟨g,b⟩ := a
  simp_rw [b] at norm zero
  have eq (y : Vec J) : (∑ z, g z) * push P (fun _ => 1) y = 1 := by
    simpa using (factor P g (fun z => unit z y)).symm.trans (by simpa using norm)
  have ne : ∑ z, g z ≠ 0 := left_ne_zero_of_mul_eq_one (eq 0)
  refine ⟨fun y => ?_,fun y => right_ne_zero_of_mul_eq_one (eq _)⟩
  rw [factor P g (fun z => flat z y)] at zero
  exact (mul_eq_zero.mp zero).resolve_left ne

theorem neutral {e d : ℕ} (h : ∀ j, Degree (fun x => P x j) e) (u : Degree f d)
    (small : d + 2 * Fintype.card J * e < 2 * Fintype.card I + e)
    (a : Factors P w) (norm : ∑ x, w x = 1) (zero : ∑ x, w x * f x = 0) :
    (∀ y, push P f y = 0) ∧ (∀ y, push P (fun _ => 1) y ≠ 0) := by
  have lower : (0:ℕ) + 2 * Fintype.card J * e < 2 * Fintype.card I + e := by omega
  apply transfer a norm _ zero
  · exact degree_zero (push_degree h (constant 1 0) (by simpa using lower))
  exact degree_zero (push_degree h u (by simpa using small))

theorem vanish_on (a : Factors P w) (v : ∀ y, push P f y = 0)
    (g : Vec J → F) : ∑ x, w x * f x * g (P x) = 0 := by
  obtain ⟨b,e⟩ := a
  have t := factor P (fun y => b y * g y) v
  simpa only [e,mul_right_comm _ (g _),mul_zero] using t

end Mettapedia.Combinatorics.WitnessRigidity.Trace
