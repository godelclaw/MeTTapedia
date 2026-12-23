import Mettapedia.Combinatorics.WitnessRigidity.MaskSignalCube

/-!
# A projection recurrence and the first nonzero signal
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.MaskSignal
open Finset ParityFace LocalCertificate.Cylinder
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {v : (I → Bool) → ℤ} {l : ℤ} {s : Finset I} {x : I → Bool}

theorem recurrence (hv : Eigen l v) (s : Finset I) (x : I → Bool) :
    (l + 2 * s.card - Fintype.card I) * mass v s x = ∑ i ∈ s, mass v (s.erase i) x := by
  let m := mass v s x
  have he (i : I) : ∑ y ∈ cylinder s x, v (flip i y) =
      m + if i ∈ s then mass v (s.erase i) x - 2*m else 0 := by
    by_cases hi : i ∈ s
    · rw [ite_eq_left hi,← cross hi x]
      change _ = mass v s x + (_ - 2 * mass v s x)
      ring
    rw [ite_eq_right hi,add_zero,same_cylinder hi]
  have hs := sum_congr (s₁ := univ) rfl (fun i _ => he i)
  rw [sum_comm] at hs
  simp_rw [hv _] at hs
  rw [← mul_sum,sum_add_distrib,← sum_filter] at hs
  have hh : univ.filter (fun i => i ∈ s) = s := by ext; simp
  rw [hh,sum_sub_distrib,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul] at hs
  change l * mass v s x = _ at hs
  unfold m at hs
  linear_combination hs

theorem first (hv : Eigen l v) (hn : mass v s x ≠ 0)
    (h : ∀ i ∈ s, mass v (s.erase i) x = 0) : l + 2 * s.card = Fintype.card I := by
  have hh := recurrence hv s x
  rw [sum_eq_zero h] at hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hn)

theorem invisible (hv : Eigen l v) (hs : l + 2 * s.card < Fintype.card I) (x : I → Bool) :
    mass v s x = 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_contra hn
    apply hs.ne
    refine first hv hn (fun i hi => ih _ (erase_ssubset hi) ?_)
    have := card_lt_card (erase_ssubset hi)
    omega

theorem visible (hv : Eigen l v) (hx : v x ≠ 0) :
    ∃ s : Finset I, l + 2 * s.card = Fintype.card I ∧ mass v s x ≠ 0 := by
  let A := univ.filter (fun s => mass v s x ≠ 0)
  have he : A.Nonempty := ⟨univ,by simp [A,singleton,hx]⟩
  obtain ⟨s,hs,hh⟩ := exists_min_image A card he
  have hn := (mem_filter.mp hs).2
  refine ⟨s,first hv hn ?_,hn⟩
  intro i hi
  by_contra h
  exact (card_lt_card (erase_ssubset hi)).not_ge
    (hh _ (mem_filter.mpr ⟨mem_univ _,h⟩))

end Mettapedia.Combinatorics.WitnessRigidity.MaskSignal
