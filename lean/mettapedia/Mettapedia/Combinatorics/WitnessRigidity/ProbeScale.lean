import Mettapedia.Combinatorics.WitnessRigidity.ProbeEarly

/-!
# The exact query set at every budget below twice minimum

The integer budget selects a radius by division and a base-two
logarithm. Two earlier regimes distinguish minimum support and
the first positive step of the spectrum.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LocalMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x z S T : Finset ι} {i : ι} {k m n : ℕ}
variable {D : Finset ι} {a b : ℕ}
variable {r : ℕ}
variable {B : ℕ}

def radius (m B : ℕ) := Nat.log 2 (2^m / (2 * 2^m - B)) + 1

theorem radius_band (floor : 3 * 2^m ≤ 2 * B) (ceil : B < 2 * 2^m) :
    2 ≤ radius m B ∧ FloorBound m B (radius m B) ∧ Below B m (radius m B) := by
  let L := 2^m / (2 * 2^m - B)
  have p : 0 < 2 * 2^m - B := by omega
  have two : 2^1 ≤ L := (Nat.le_div_iff_mul_le p).mpr (by omega)
  have a := Nat.le_log_of_pow_le (by decide : 1 < 2) two
  have b := (Nat.le_div_iff_mul_le p).mp
    (Nat.pow_log_le_self 2 (by omega : L ≠ 0))
  have c := (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L)
  rw [Nat.mul_sub] at b c
  change 2 ≤ Nat.log 2 L + 1 ∧ FloorBound m B (Nat.log 2 L + 1) ∧ Below B m (Nat.log 2 L + 1)
  unfold FloorBound Below
  rw [pow_succ']
  rw [pow_succ'] at c
  simp only [L,mul_assoc] at a b c ⊢
  omega

def budget_probes (D : Finset ι) (B : ℕ) :=
  if 2 * B < 3 * 2^Dᶜ.card then early D B else exact_probes D (radius Dᶜ.card B)

theorem least_below (floor : 2^Dᶜ.card ≤ B) (ceil : B < 2 * 2^Dᶜ.card) :
    Least D B (budget_probes D B) := by
  unfold budget_probes
  split_ifs with h
  · exact least_early floor h
  obtain ⟨p,a,b⟩ := radius_band (by omega) ceil
  exact least_signed p a b

def probe_cost (d m B : ℕ) :=
  if 2 * B < 3 * 2^m then d * (m+1) +
    if 5 * 2^m ≤ 4 * B then d.choose 2 * m.choose 2 else 0
  else volume_between d (m+1) 1 (effective m (radius m B))

theorem budget_card (D : Finset ι) (B : ℕ) :
    (budget_probes D B).card = probe_cost D.card Dᶜ.card B := by
  unfold budget_probes probe_cost
  by_cases a : 2 * B < 3 * 2^Dᶜ.card
  · rw [ite_eq_left a,ite_eq_left a,early_card]
  rw [ite_eq_right a,ite_eq_right a,exact_card]

end LocalMoments

end Mettapedia.Combinatorics.WitnessRigidity
