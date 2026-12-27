import Mettapedia.Combinatorics.WitnessRigidity.IntegralSectionGap

/-!
# An intrinsic cost for every minimal unmeasured interaction
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IntegralSection
open Finset SignedMarginal
open LocalDistribution (Agrees)
open scoped Classical

variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A]
variable {s t : Finset V} {a b d : V → A} {w : (V → A) → ℤ}
variable {F : Visible V}

noncomputable section

variable {P Q : Operator V A} {D E : ℤ}

theorem lift_self (P : Operator V A) (w : Law V A) :
    lift (fun b => P (atom b)) w = P w := by
  rw [lift_apply]
  conv => rhs; rw [decomposes w]
  simp only [map_sum,map_zsmul]

theorem invisible (hf : Lower F) (ht : ¬ F t) (ha : Opposite d a) (w : Law V A) :
    observe (project d F w) t a = 0 := by
  apply sum_eq_zero
  intro b hb
  have hh : t ⊆ support d b := by
    intro i hi
    have he := (mem_filter.mp hb).2 i hi
    exact mem_support.mpr (he.symm ▸ ha i)
  exact sparse hf d _ _ (fun h => ht (hf hh h))

theorem Scaled.changed (hp : Scaled F D P) (hd : D ≠ 0)
    (hf : Lower F) (ht : ¬ F t) (ha : Opposite d a) :
    ∃ b, observe (P (atom b)) t a ≠ D * observe (atom b) t a := by
  by_contra! h
  have hh (w : Law V A) : observe (P w) t a = D * observe w t a := by
    rw [← lift_self P w]
    exact recover_lift t a h w
  have he := hp.forget _ _ (project_realizes hf d (atom a))
  have hs := congrArg (fun w => observe w t a) he
  change observe (P (atom a)) t a = observe (P (project d F (atom a))) t a at hs
  rw [hh,hh,invisible hf ht ha,observe_atom,ite_eq_left (show Agrees t a a from fun _ _ => rfl),
    mul_one,mul_zero] at hs
  exact hd hs

/-- No prescribed support, fixed reference or rule for choosing a
section is assumed. The reference is used only to exhibit lost information. -/
theorem Scaled.missing [Nontrivial A] (hp : Scaled F 1 P)
    (hf : Lower F) (ht : ¬ F t) (h : ∀ s, s ⊂ t → F s) :
    ∃ b, 2 ^ t.card - 1 ≤ variation (P (atom b)) := by
  obtain ⟨x,y,hxy⟩ := exists_pair_ne A
  let a := fun _ : V => x
  let d := fun _ : V => y
  obtain ⟨b,hb⟩ := hp.changed one_ne_zero hf ht (show Opposite d a from fun _ => hxy)
  let v := P (atom b) - atom b
  have hv (s : Finset V) :
      observe v s a = observe (P (atom b)) s a - observe (atom b) s a := by
    simp [v,observe,sum_sub_distrib]
  have hz : observe v t a ≠ 0 := by
    rw [hv,sub_ne_zero]
    simpa only [one_mul] using hb
  have he (s : Finset V) (hs : s ⊂ t) : observe v s a = 0 := by
    rw [hv,hp.recover _ s (h s hs),one_mul,sub_self]
  have hl := trade he
  have hu := variation_sub (P (atom b)) (atom b)
  rw [single] at hu
  have hh := mul_le_mul_of_nonneg_left (Int.one_le_abs hz)
    (show (0 : ℤ) ≤ 2 ^ t.card from pow_nonneg (by decide) _)
  rw [mul_one] at hh
  exact ⟨b,sub_le_iff_le_add.mpr (hh.trans (hl.trans hu))⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.IntegralSection
