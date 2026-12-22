import Mettapedia.Combinatorics.WitnessRigidity.OrbitLog
import Mettapedia.Combinatorics.WitnessRigidity.OrbitEnergy

/-!
# Counting inside each polar kernel

Write M for the number of ordered orthogonal pairs. A sum of a
function of one endpoint over these pairs is its sum weighted by
the kernel sizes. Symmetry gives the same sum at either endpoint.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Orbit
open Finset
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq X] [DecidableEq Y]

open Real

noncomputable def ends (H : X → X → Y) (S : Finset X) (v : X → ℝ) :=
  ∑ x ∈ S, (#(ker H S x) : ℝ) * v x

variable {S : Finset X} {f : X → Y} {H : X → X → Y}

omit [DecidableEq X] in
theorem Regular.flip (h : Regular f H) (S : Finset X) (v : X → ℝ) :
    (∑ x ∈ S, ∑ y ∈ ker H S x, v y) = ends H S v := by
  simp only [ker,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp_rw [fun j => h.symm j i,← sum_filter]
  rw [sum_const,nsmul_eq_mul]
  rfl

omit [DecidableEq X] in
theorem Regular.upper (h : Regular f H) (s : GroupSet S) :
    ends H S (fun x => log #((ker H S x).image f)) -
    ends H S (fun x => log #(ker H S x)) ≤
    (mass H S : ℝ) * (2 * log #(S.image f) - log (mass H S)) := by
  have a := s.values f
  have e := h.mass_pos s
  have u := weighted S (fun x => #(ker H S x)) (fun x => #((ker H S x).image f))
    ((#(S.image f) : ℝ)^2) (mass H S)
    (fun x _ => by exact_mod_cast (h.space s x).pos)
    (fun x _ => by exact_mod_cast (h.space s x).values f)
    (by positivity) (by positivity) (by simp [mass]) (by exact_mod_cast h.pack s)
  simpa only [ends,log_pow,Nat.cast_ofNat] using u

def Growth (f : X → Y) (S : Finset X) (β : ℝ) :=
  ∀ U ⊆ S, GroupSet U → β * log #U ≤ log #(U.image f)

variable {β : ℝ}

omit [DecidableEq X] in
theorem Regular.first (h : Regular f H) (s : GroupSet S) (p : Growth f S β) :
    β * ends H S (fun x => log #(ker H S x)) ≤
      ends H S (fun x => log #((ker H S x).image f)) := by
  rw [ends,ends,mul_sum]
  apply sum_le_sum
  intro x _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (p _ (filter_subset _ _) (h.space s x)) (by positivity)

omit [DecidableEq X] in
theorem Regular.overlap (h : Regular f H) (s : GroupSet S) (p : Growth f S β)
    (b : 0 ≤ β) (x y : X) :
    β * (log #(ker H S x) + log #(ker H S y) - log #S) ≤
      log #((ker H (ker H S x) y).image f) := by
  have a := (h.space s x).pos
  have r := (h.space s y).pos
  have u := (h.space (h.space s x) y).pos
  have l := s.pos
  have i : (0 : ℝ) < #(ker H S x) := by positivity
  have j : (0 : ℝ) < #(ker H S y) := by positivity
  have t := log_le_log (mul_pos i j)
    (show _ ≤ (#S : ℝ) * #(ker H (ker H S x) y) by exact_mod_cast h.meet s x y)
  rw [log_mul i.ne' j.ne',log_mul (by positivity) (by positivity)] at t
  apply le_trans _ (p (ker H (ker H S x) y) (Subset.trans (filter_subset _ _) (filter_subset _ _))
    (h.space (h.space s x) y))
  exact mul_le_mul_of_nonneg_left (by linarith) b

end Mettapedia.Combinatorics.WitnessRigidity.Orbit
