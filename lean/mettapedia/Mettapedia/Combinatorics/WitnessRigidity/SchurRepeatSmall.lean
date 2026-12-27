import Mettapedia.Combinatorics.WitnessRigidity.SchurCircuitCombine

/-!
# A contracted relation cannot cancel on one or two outside terms
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C D E H S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

omit [Fintype I] in
theorem pair_zero (v : I → ℚ) (ne : i ≠ j) (one : 1 ∈ H) (nz : v i ≠ 0)
    (z : ∀ y ∈ H, tally v {i,j} y = 0) : Twin H i j := by
  intro y hy
  have eq := z 1 one
  rw [tally_sum,sum_pair ne,Pi.one_apply,Pi.one_apply,mul_one,mul_one] at eq
  have g := z y hy
  rw [tally_sum,sum_pair ne] at g
  apply mul_left_cancel₀ nz
  calc
    _ = -(v j*y j) := eq_neg_of_add_eq_zero_left g
    _ = _ := by rw [← neg_mul,← eq_neg_of_add_eq_zero_left eq]

omit [Fintype I] in
theorem two_only (yes : s.Nonempty) (small : s.card ≤ 2) (one : 1 ∈ H)
    (nz : ∀ i ∈ s, v i ≠ 0) (z : ∀ y ∈ H, tally v s y = 0) :
    ∃ i j, i ≠ j ∧ s = {i,j} ∧ Twin H i j := by
  have two : s.card = 2 := by
    have low := card_pos.mpr yes
    by_contra no
    obtain ⟨i,rfl⟩ := card_eq_one.mp (show s.card = 1 from by omega)
    exact nz i (mem_singleton_self _) (by simpa [tally_sum] using z 1 one)
  obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp two
  exact ⟨i,j,ne,rfl,pair_zero v ne one (nz i (by simp)) z⟩

theorem Shortest.no_small (p : Shortest o w A B C D E) (hk : k ≠ o)
    (yes : s.Nonempty) (st : s ⊆ Ordinary o) (small : s.card ≤ 2)
    (nz : ∀ i ∈ s, v i ≠ 0)
    (z : ∀ y ∈ B*(C*(D*E)), tally v s y = 0)
    (all : ∀ x ∈ A, x k = 0 → tally (w*x) s 1 = 0) : False := by
  obtain ⟨i,j,ne,rfl,same⟩ := two_only yes small
    (mul_one_mem p.b.one (mul_one_mem p.c.one (mul_one_mem p.d.one p.e.one))) nz z
  apply p.no_combine (ordinary_iff.mp (st (by simp : i ∈ ({i,j} : Finset I))))
    (ordinary_iff.mp (st (by simp : j ∈ ({i,j} : Finset I)))) hk ne same
  intro x hx
  have q := all _ (sub_mem hx (A.smul_mem (x k) p.a.one)) (by simp)
  simp only [tally_sum,sum_pair ne,Pi.mul_apply,Pi.one_apply,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,mul_one] at q
  exact sub_eq_zero.mp (by
    calc
      _ = w i * (x i - x k) + w j * (x j - x k) := by ring
      _ = 0 := q)

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
