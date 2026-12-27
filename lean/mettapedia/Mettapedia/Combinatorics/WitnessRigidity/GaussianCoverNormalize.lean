import Mettapedia.Combinatorics.WitnessRigidity.GaussianCoverRepeat

/-!
# From an arbitrary full-support Laurent relation to normalized projective rows
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GaussianCover
open AddMonoidAlgebra GaussianTerm GaussianStar Finset
open scoped Classical

variable {F : Frame} {R J : Type*}

theorem normalize (p : P) (h : p ≠ 0) : ∃ t : Term, ∃ d : ℤ, Shape (p*t.pol) d := by
  have ne : p.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (fun e => h (AddMonoidAlgebra.ext e))
  let a := p.coeff.support.min' ne
  let b := p.coeff.support.max' ne
  have ha : p.coeff a ≠ 0 := Finsupp.mem_support_iff.mp (min'_mem _ ne)
  have hb : p.coeff b ≠ 0 := Finsupp.mem_support_iff.mp (max'_mem _ ne)
  obtain ⟨z,u,v⟩ := PhaseChoice.orient ha
  let t : Term := ⟨-a,z,u⟩
  have td : t.deg = -a := rfl
  refine ⟨t,b-a,?_,?_,?_,?_⟩
  · rw [Term.translate,td,zero_sub,neg_neg]
    exact v
  · intro l e
    have r : p.coeff (l-t.deg) = 0 := by
      by_contra r
      have m : a ≤ l-t.deg := min'_le _ _ (Finsupp.mem_support_iff.mpr r)
      omega
    rw [Term.translate,r,zero_mul]
  · rw [Term.translate,show b-a-t.deg = b by omega]
    exact mul_ne_zero hb t.nz
  intro l e
  have r : p.coeff (l-t.deg) = 0 := by
    by_contra r
    have m : l-t.deg ≤ b := le_max' _ _ (Finsupp.mem_support_iff.mpr r)
    omega
  rw [Term.translate,r,zero_mul]

abbrev Col := Fin 4

structure Chart (c : Col → P) where
  frame : Frame
  order : Equiv.Perm Col
  adjust : Col → Term
  center : frame.C = c (order 0)*(adjust (order 0)).pol
  side : ∀ i : Idx, frame.A i = c (order i.succ)*(adjust (order i.succ)).pol

theorem chart {c : Col → P} (n : ∀ i, c i ≠ 0) : Nonempty (Chart c) := by
  choose t d h using fun i => normalize _ (n i)
  obtain ⟨j,_,le⟩ := exists_max_image univ d univ_nonempty
  let e := Equiv.swap 0 j
  have m (i : Idx) : d (e i.succ) ≤ d (e 0) := by
    simpa [e] using le (e i.succ) (mem_univ _)
  let F : Frame := ⟨_,_,_,_,h (e 0),fun i => h (e i.succ),m⟩
  exact ⟨⟨F,e,t,rfl,fun _ => rfl⟩⟩

namespace Chart

variable {c : Col → P}

noncomputable def scaled (b : Chart c) (u : Col → Term) (i : Col) : Term :=
  u (b.order i) * (b.adjust (b.order i))⁻¹

noncomputable def view (b : Chart c) (u : Col → Term) : Row :=
  fun i => b.scaled u i.succ * (b.scaled u 0)⁻¹

theorem solves (b : Chart c) (u : Col → Term)
    (h : ∑ j, c j*(u j).pol = 0) : b.frame.Solves (b.view u) := by
  have s (j : Col) :
      c (b.order j)*(b.adjust (b.order j)).pol * (b.scaled u j).pol =
        c (b.order j)*(u (b.order j)).pol := by
    rw [scaled,Term.pol_mul]
    linear_combination c (b.order j) * (u (b.order j)).pol * (b.adjust (b.order j)).inverse
  have m : ∑ j, c (b.order j)*(b.adjust (b.order j)).pol * (b.scaled u j).pol = 0 := by
    simp only [s]
    exact (Equiv.sum_comp b.order (fun j => c j*(u j).pol)).trans h
  rw [Fin.sum_univ_succ] at m
  unfold Frame.Solves
  simp only [view,b.center,b.side,Term.pol_mul,← mul_assoc,← sum_mul]
  linear_combination ((b.scaled u 0)⁻¹).pol * m -
    c (b.order 0) * (b.adjust (b.order 0)).pol * (b.scaled u 0).inverse

end Chart

end Mettapedia.Combinatorics.WitnessRigidity.GaussianCover
