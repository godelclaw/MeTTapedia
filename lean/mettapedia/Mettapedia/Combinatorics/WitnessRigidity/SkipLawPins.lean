import Mettapedia.Combinatorics.WitnessRigidity.SkipLawEnergy

/-!
# Hard-core measures conditioned on partial assignments
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipLaw
open Finset CrossMass CrossRead
open scoped Classical

variable {I : Type*}

noncomputable section

variable {G : I → I → Prop} {x y : Bits I} {i j : I} {S : Finset I}
variable [Fintype I] {m : Bits I → ℝ}
variable {F : Finset I} {z : Bits I}

def raw (G : I → I → Prop) (F : Finset I) (z x : Bits I) :=
  if Agrees z x F then weight G x else 0

def part (G : I → I → Prop) (F : Finset I) (z : Bits I) :=
  ∑ x, raw G F z x

def prior (G : I → I → Prop) (F : Finset I) (z x : Bits I) :=
  raw G F z x / part G F z

structure Pins (G : I → I → Prop) (F : Finset I) (z : Bits I) (m : Bits I → ℝ) : Prop
    extends Distribution m where
  sym : ∀ i j, G i j → G j i
  loop : ∀ i, ¬ G i i
  form : m = prior G F z

theorem raw_pos (G : I → I → Prop) (F : Finset I) (z x : Bits I) :
    0 ≤ raw G F z x := by unfold raw; split; exact weight_pos _ _; exact le_rfl

theorem pins (hs : ∀ i j, G i j → G j i) (hn : ∀ i, ¬ G i i)
    (hp : 0 < part G F z) : Pins G F z (prior G F z) where
  pos _ := div_nonneg (raw_pos _ _ _ _) hp.le
  total := by simp only [prior,div_eq_mul_inv,← sum_mul]; exact mul_inv_cancel₀ hp.ne'
  sym := hs
  loop := hn
  form := rfl

theorem Pins.support (h : Pins G F z m) (hx : m x ≠ 0) : Legal G x ∧ Agrees z x F := by
  rw [h.form] at hx
  by_cases hg : Agrees z x F
  · by_cases hl : Legal G x
    · exact ⟨hl,hg⟩
    · simp [prior,raw,weight,hg,hl] at hx
  · simp [prior,raw,hg] at hx

omit [Fintype I] in
theorem agree_toggle (hi : i ∉ F) (z x : Bits I) :
    Agrees z (toggle i x) F ↔ Agrees z x F :=
  forall_congr' fun j => forall_congr' fun hj => by
    rw [toggle_else (show j ≠ i from fun he => hi (he ▸ hj))]

theorem Pins.switch (h : Pins G F z m) (hi : i ∉ F)
    (ho : x i = true) (hc : Legal G x) : m (toggle i x) = 299 * m x := by
  have hh := hc.turn h.sym h.loop (Or.inl ho)
  rw [h.form]
  unfold prior raw
  simp only [agree_toggle hi,weight_switch hc ho hh]
  split <;> ring

def OpenAt (m : Bits I → ℝ) (G : I → I → Prop) (i : I) :=
  ∀ x, m x ≠ 0 → Clear G x i

theorem Pins.exact (h : Pins G F z m) (hi : i ∉ F) (ho : x i = true)
    (hc : m (toggle i x) ≠ 0 → Clear G (toggle i x) i) :
    m (toggle i x) = 299 * m x := by
  by_cases hh : Legal G x
  · exact h.switch hi ho hh
  have hz : m x = 0 := by by_contra hu;exact hh (h.support hu).1
  rw [hz,mul_zero]
  by_contra hg
  have hl := (h.support hg).1.turn h.sym h.loop (Or.inr (hc hg))
  rw [twice i x] at hl
  exact hh hl

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipLaw
