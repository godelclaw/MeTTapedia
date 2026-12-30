import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesGuarantee

/-!
# Matching bounds on the saving for all width allowances
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

open PairGround PersistentProbe

variable {c q l v : ℕ}

theorem Universal.weaken (h : Universal a b c r) (hc : c ≤ q) (hr : r ≤ m) :
    Universal a b q m := by
  intro I G hw
  obtain ⟨H,he,hl,hh⟩ := h I G hw
  exact ⟨H,he,hl.trans hr,fun _ ha => (hh _ ha).trans (Nat.add_le_add_left hc a)⟩

theorem deletion_universal (a b c : ℕ) : Universal a b c ((a+b).choose b) := by
  intro I G hw
  obtain ⟨H,hs,hc,he⟩ := deletion hw b
  rw [Nat.choose_symm_add] at hc
  exact ⟨H,he,hc,fun _ ha => (hw _ (hs ha)).trans (Nat.le_add_right ..)⟩

theorem universal_nonempty (a b c : ℕ) : ∃ r, Universal a b c r :=
  ⟨_,deletion_universal a b c⟩

def optimum (a b c : ℕ) := Nat.find (universal_nonempty a b c)

theorem attained (a b c : ℕ) : Universal a b c (optimum a b c) :=
  Nat.find_spec (universal_nonempty a b c)

theorem optimum_iff : optimum a b c ≤ r ↔ Universal a b c r :=
  ⟨fun h => (attained a b c).weaken le_rfl h, Nat.find_min' (universal_nonempty a b c)⟩

theorem optimum_anti (a b : ℕ) : Antitone (optimum a b) :=
  fun _ _ h => optimum_iff.mpr ((attained a b _).weaken h le_rfl)

theorem deletion_ceiling (a b c : ℕ) : optimum a b c ≤ (a+b).choose b :=
  optimum_iff.mpr (deletion_universal a b c)

def saving (a b c : ℕ) := (a+b).choose b - optimum a b c

theorem sharp_order (hb : 2 ≤ b) (ha : 4*(b+1) ≤ a+b) (c : ℕ) :
    min a (c+1)*(a+b).choose b ≤ multiplier b*(a+1)*saving a b c ∧
    (a+b)*saving a b c ≤ b^2*(c+2)*(a+b).choose b := by
  have he : saving a b c + optimum a b c = (a+b).choose b :=
    Nat.sub_add_cancel (deletion_ceiling ..)
  rw [add_comm a b] at ha
  obtain ⟨m,hm,hl⟩ := guaranteed (by omega : 0 < b) ha c
  rw [add_comm b a] at hl
  constructor
  · have hh := Nat.mul_le_mul_left (multiplier b*(a+1)) (optimum_iff.mpr hm)
    linarith [congrArg (multiplier b*(a+1) * ·) he]
  linarith [(attained a b c).deficit hb,congrArg ((a+b) * ·) he]

theorem constant_fraction (hb : 2 ≤ b) (ha : 4*(b+1) ≤ a+b) (hc : a ≤ c+1) :
    (a+b).choose b ≤ 2*multiplier b*saving a b c := by
  have hl := (sharp_order hb ha c).1
  rw [min_eq_left hc] at hl
  apply Nat.le_of_mul_le_mul_left _ (show 0 < a by omega)
  linarith [Nat.mul_le_mul_right (multiplier b*saving a b c) (by omega : a+1 ≤ 2*a)]

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
