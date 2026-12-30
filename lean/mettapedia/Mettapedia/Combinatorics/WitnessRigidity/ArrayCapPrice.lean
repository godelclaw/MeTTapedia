import Mettapedia.Combinatorics.WitnessRigidity.ArrayCapEventual

/-!
# Exact and uniform worst costs of extending a family of a specified size
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCap
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

open Real Filter Topology
open ArrayScale (factor pairPrice)
variable {x y z a c C X α β ε δ : ℝ} {M N W : ℕ → ℕ}


def price (m u : ℕ) := sInf {r | AllFit m u r}
def uniform (m : ℕ) := sInf {r | ∀ u, 0 < u → AllFit m u r}

theorem finite (m : ℕ) (hu : 0 < u) : AllFit m u (4*(m+1)) := by
  intro I _ V hn hm hv
  obtain ⟨B,hs,hb,hw,hh⟩ := hv.extend hn hu (by nlinarith : V.card ≤ (m+1)^2)
  exact ⟨B,hs,hb,hw,by omega⟩

theorem attained (m : ℕ) (hu : 0 < u) : AllFit m u (price m u) :=
  Nat.sInf_mem (s := {r | AllFit m u r}) ⟨_,finite m hu⟩

theorem uniform_attained (m : ℕ) : ∀ u, 0 < u → AllFit m u (uniform m) :=
  Nat.sInf_mem (s := {r | ∀ u, 0 < u → AllFit m u r}) ⟨_,fun _ => finite m⟩

theorem price_le (h : AllFit m u r) : price m u ≤ r :=
  Nat.sInf_le (s := {r | AllFit m u r}) h

theorem price_uniform (m : ℕ) (hu : 0 < u) : price m u ≤ uniform m :=
  price_le (uniform_attained m _ hu)

theorem ceil_bounds (h : Ready k m) (hk : 2 ≤ k) :
    largest m k ≤ price m (k+1)*(k+1) ∧ price m (k+1)*(k+1) < largest m k+(k+1) := by
  have hh := (exact_inverse h hk _).mp (attained m (Nat.succ_pos k))
  refine ⟨hh,?_⟩
  have hl := h.large hk
  have hp : 0 < price m (k+1) := by
    by_contra! h
    rw [show price m (k+1) = 0 by omega,zero_mul] at hh
    omega
  by_contra! ht
  have he : largest m k ≤ (price m (k+1)-1)*(k+1) := by
    rw [Nat.sub_mul,one_mul]
    omega
  have := price_le ((exact_inverse h hk _).mpr he)
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCap
