import Mettapedia.Combinatorics.WitnessRigidity.ParallelCubes

/-!
# Parallel cubes in every ambient dimension

When only one coordinate above the pivot is available, a table at
the endpoint is governed by a single affine test missing exactly a
quarter of the cube. Such a test uses two or three directions.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Y y x z : Finset ι}
variable {f g h : Finset ι → F} {D : Finset (Finset ι)}

variable {m : ℕ}

theorem LinearForm.three_quarters (h : LinearForm g)
    (w : 4 * weight g = 3 * 2^Fintype.card ι) :
    ∃ T : Finset ι, T.card ≤ 3 ∧ ∀ x, g (x ∩ T) = g x := by
  let k := fun x => g x + 2
  have hk : LinearForm k := h.add (LinearForm.const _)
  let T := relevant univ k
  have he : misses univ k + weight g = 2^Fintype.card ι := by
    rw [← Spin.present_sum,misses,powerset_univ,← sum_add_distrib,
      sum_const_nat (m := 1),card_univ,Fintype.card_finset,mul_one]
    intro x _
    by_cases hz : g x = 0 <;> simp [miss,k,Spin.present,hz]
  have ht := (hk.quarter_iff univ).mp (by rw [card_univ]; omega)
  refine ⟨T,by unfold T; omega,?_⟩
  intro x
  have eq : k (x ∩ T) = k x := by
    rw [hk.expand (x ∩ T),hk.expand x]
    congr 1
    apply sum_subset inter_subset_left
    intro i hi hn
    by_contra hb
    exact hn (mem_inter.mpr ⟨hi,mem_filter.mpr ⟨mem_univ _,hb⟩⟩)
  exact add_right_cancel eq

theorem Vanishes.codim_one (h : Vanishes f m) (hm : Fintype.card ι = m+1)
    (t : 2 * weight f = 3 * 2^m) :
    ∃ C R q, C.card ≤ 8 ∧ m ≤ R.card + 2 ∧ ParallelCubes f C R q := by
  have a : AffineProjection f univ := fun i =>
    ⟨_,LinearForm.bit _ _,fun x _ => by rw [inter_univ]⟩
  obtain ⟨g,hg,e⟩ := h.affine_face (S := univ) (by rw [card_univ,hm])
  have eq : projected f univ = g := by
    funext x
    simp only [projected,signed,e,alternatingOn,ite_eq_left (subset_univ _),
      ← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,inter_univ]
  have w : 4 * weight g = 3 * 2^Fintype.card ι := by
    rw [← eq,a.projected_weight,card_univ,hm,Nat.sub_self,pow_zero,one_mul,pow_succ]
    omega
  obtain ⟨T,sz,d⟩ := hg.three_quarters w
  obtain ⟨q,b⟩ := a.parallel (subset_univ T) (by rw [eq]; exact d)
  have hc : (branches f univ T).card ≤ 2^T.card :=
    (card_le_card (filter_subset _ _)).trans (card_powerset T).le
  exact ⟨_,_,_,hc.trans (Nat.pow_le_pow_right (by decide : 0 < 2) sz),
    by rw [card_sdiff_of_subset (subset_univ _),card_univ]; omega,b⟩

theorem Vanishes.endpoint_cubes (h : Vanishes f m) (t : 2 * weight f = 3 * 2^m)
    (base : Spin.ThroughEight (Option ι)) :
    ∃ C R q, C.card ≤ 24 ∧ m ≤ R.card + 4 ∧ ParallelCubes f C R q := by
  by_cases hm : m+2 ≤ Fintype.card ι
  · exact h.parallel_endpoint hm t base
  have b : weight f ≤ 2^Fintype.card ι := by
    rw [← Fintype.card_finset]
    exact card_le_univ _
  have hn : m+1 ≤ Fintype.card ι := by
    by_contra! hle
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show Fintype.card ι ≤ m by omega)
    have := Nat.two_pow_pos m
    omega
  obtain ⟨C,R,q,hc,hr,p⟩ := h.codim_one (by omega) t
  exact ⟨C,R,q,by omega,by omega,p⟩

theorem DegreeLE.endpoint_cubes {d : ℕ} (h : DegreeLE f d) (hn : Fintype.card ι = d+m)
    (t : 2 * weight f = 3 * 2^m) (base : Spin.ThroughEight (Option ι)) :
    ∃ C R q, C.card ≤ 24 ∧ m ≤ R.card + 4 ∧ ParallelCubes f C R q := by
  have v : Vanishes (twist f) m := by
    simpa only [hn,Nat.add_sub_cancel_left] using degree_iff.mp h
  obtain ⟨C,R,q,hc,hr,p⟩ := v.endpoint_cubes (by rwa [weight_twist]) base
  have he : hits (twist f) = hits f := by ext; simp [mem_hits,twist_ne]
  exact ⟨C,R,q,hc,hr,p.disjoint,p.direct,p.unique,p.exact.trans he,p.columns⟩

end Mettapedia.Combinatorics.WitnessRigidity
