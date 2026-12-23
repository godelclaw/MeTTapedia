import Mettapedia.Combinatorics.WitnessRigidity.PathRepairJoin

/-!
# Optimal bounded-error passage with every link accurate to one tick
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PathRepair
open Finset
open scoped Classical
variable {n b i : ℕ} {x y z : Clock}


theorem basic : Route 0 (radius 0+1) 0 finish := by
  have he (x : Clock) : bill 0 x ≤ 1 := (bill_zero x).trans_le (by decide)
  refine .single ⟨⟨he _,fun i hi => by omega,by decide⟩,
    ⟨he _,fun i hi => by omega,by decide⟩,⟨0,le_rfl,rfl,?_⟩,fun _ => ⟨he _,he _⟩⟩
  intro j hj hj'
  omega

theorem short (hb : 1 ≤ b) : Route 1 b 0 finish := by
  let u := node 0 1 0 0
  let v := node 1 1 0 0
  have hh (x : Clock) (hd : (x 1 - 2*x 0).natAbs ≤ 1) (ha : 0 ≤ x 0 ∧ x 0 ≤ 1) :
      Safe 1 b x ∧ bill 1 x ≤ 1 := by
    have hu : bill 1 x ≤ 1 := by
      rw [bill_next,bill_zero,zero_add]
      exact hd
    refine ⟨⟨hu.trans hb,?_,ha⟩,hu⟩
    intro i hi
    have : i = 0 := by omega
    subst i
    exact hd
  have hu := hh u (by decide +revert) (by decide +revert)
  have hv := hh v (by decide +revert) (by decide +revert)
  have h₀ := hh 0 (by decide) (by decide)
  have h₁ := hh finish (by decide) (by decide)
  have h (x y : Clock) (hx : Safe 1 b x) (hy : Safe 1 b y) (ha : x 0 = y 0)
      (hd : y 1 = x 1+1) : Advance 1 b x y := by
    refine ⟨hx,hy,⟨1,le_rfl,hd,?_⟩,fun e => False.elim (e ha)⟩
    intro j hj hj'
    rwa [show j = 0 by omega]
  have hm : Advance 1 b u v := by
    refine ⟨hu.1,hv.1,⟨0,by decide,rfl,?_⟩,fun _ => ⟨hu.2,hv.2⟩⟩
    intro j hj hj'
    rw [show j = 1 by omega]
    rfl
  exact .tail ((h _ _ h₀.1 hu.1 rfl rfl).join hm) (h _ _ hv.1 h₁.1 rfl rfl)

theorem schedule (n : ℕ) : Route n (radius n+1) 0 finish := by
  match n with
  | 0 => exact basic
  | 1 => exact short (by decide)
  | n+2 =>
    have h := schedule n
    have h₀ := lift (j := 0) h (by decide) (by decide)
    have h₁ := lift (j := 1) h (by decide) (by decide)
    have h₂ := lift (j := 2) h (by decide) (by decide)
    have h₃ := lift (j := 3) h (by decide) (by decide)
    rw [left_end,first_join] at h₀
    rw [last_join] at h₂
    rw [right_end] at h₃
    rw [show radius (n+2) = radius n+1 by unfold radius; omega]
    exact ((h₀.trans h₁).tail (center n)).trans (h₂.trans h₃)

end Mettapedia.Combinatorics.WitnessRigidity.PathRepair
