import Mettapedia.Combinatorics.WitnessRigidity.PersistentProbeCommon

/-!
# A quadratic union bound for minimal subfamilies with small intersection
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PersistentProbe
open Finset
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {H G W : Finset (Finset I)} {C : Finset I → Finset I} {D N : ℕ}


structure Minimal (S : Finset I) (G : Finset (Finset I)) (a : ℕ) : Prop where
  few : (common S G).card ≤ a
  strict : ∀ Z ∈ G, a+1 ≤ (common S (G.erase Z)).card

theorem minimal_subfamily (hc : (common S W).card ≤ a) : ∃ G ⊆ W, Minimal S G a := by
  let L := W.powerset.filter fun G => (common S G).card ≤ a
  have hw : W ∈ L := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hc⟩
  obtain ⟨G,hg,hmin⟩ := exists_min_image L card ⟨W,hw⟩
  obtain ⟨hs,hf⟩ := mem_filter.mp hg
  have hs := mem_powerset.mp hs
  refine ⟨G,hs,hf,fun Z hz => ?_⟩
  by_contra! hh
  have hm := hmin (G.erase Z) (mem_filter.mpr ⟨mem_powerset.mpr
    ((erase_subset _ _).trans hs),Nat.le_of_lt_succ hh⟩)
  have := card_erase_lt_of_mem hz
  omega

theorem Minimal.omissions (h : Minimal S G a) :
    G.card * (a+1-(common S G).card) ≤ ∑ Z ∈ G, (missing S G Z).card := by
  rw [← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro Z hz
  have hh := h.strict Z hz
  rw [missing_card hz] at hh
  omega

theorem quadratic (k D : ℕ) : k * (D+2) ≤ (D+2)^2/4 + k*k := by
  have hh := gain_le 1 (D+2) k
  rw [gain,Nat.choose_one_right,peak_one] at hh
  by_cases hk : k ≤ D+2
  · rw [Nat.mul_sub] at hh
    omega
  exact le_add_left (Nat.mul_le_mul_left _ (Nat.le_of_not_le hk))

theorem overlap_arith (hk : 3 ≤ k) (hm : m ≤ a)
    (hu : k * (a+1-m) ≤ n) (hv : b + k * (m+n) ≤ m+n+n+k*(D+a)) :
    b ≤ (D+2)^2/4 + a := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show m+r+1-m = r+1 by omega] at hu
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hu
  have hr := Nat.mul_le_mul_right r (show 3*k ≤ k*k+1 by nlinarith)
  have hw := Nat.mul_le_mul_right v (show 2 ≤ k by omega)
  linarith [quadratic k D]

theorem Minimal.union_bound (h : Minimal S G a) (hk : 3 ≤ G.card)
    (hd : ∀ Z ∈ G, Z.card ≤ D+a) : (vertices G).card ≤ (D+2)^2/4 + a := by
  have hu := union_omit G (near S G)
  have hs : ∑ Z ∈ G, Z.card ≤ G.card * (D+a) := by
    simpa using sum_le_sum hd
  rw [near_card] at hu
  rw [sum_congr rfl fun _ hz => congrArg card (near_sdiff (S := S) hz)] at hu
  exact overlap_arith hk h.few h.omissions (hu.trans (Nat.add_le_add_left hs _))

end

end Mettapedia.Combinatorics.WitnessRigidity.PersistentProbe
