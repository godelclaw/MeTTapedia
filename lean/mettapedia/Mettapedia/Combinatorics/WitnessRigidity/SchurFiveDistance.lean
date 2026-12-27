import Mettapedia.Combinatorics.WitnessRigidity.SchurDoubleSmall

/-!
# A factor with distinct columns forces distance five in every opposite pair
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C D E H S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

def supp (x : I → ℚ) : Finset I := univ.filter (fun i => x i ≠ 0)

theorem mem_supp : i ∈ supp x ↔ x i ≠ 0 := by simp [supp]

theorem Orth.by_word (h : Orth w univ (A*B) C) (hx : x ∈ A) :
    Orth (w*x) (supp x) B C :=
  h.contract hx (subset_univ _) (fun _ _ n => not_not.mp (mt mem_supp.mpr n))

theorem Orth.support_bound (h : Orth w univ (A*B) C) (ne : ∀ i, w i ≠ 0)
    (hx : x ∈ A) : dim B (supp x) + dim C (supp x) ≤ (supp x).card :=
  (h.by_word hx).bound (fun j m => mul_ne_zero (ne j) (mem_supp.mp m))

theorem Shortest.pair_distance (p : Shortest o w A B C D E)
    (inj : Function.Injective (column A)) : Distance (B*C) univ 5 := by
  rintro x hx ⟨i,_,nz⟩
  have h := p.split
  rw [mul_comm A] at h
  have cmp := h.support_bound p.ne hx
  have yes : (supp x).Nonempty := ⟨i,mem_supp.mpr nz⟩
  have l := one_dim p.a.full yes
  have r := one_dim (p.d.full.mul p.e.full) yes
  have two : 2 ≤ dim A (supp x) :=
    (general_one p.a.one inj.injOn).lower (by omega) Subset.rfl
  have q := p.rotate.rotate.rotate
  have three := q.three_rank (s := supp x) (by omega)
  have four := q.four_rank (s := supp x) (by omega)
  change 5 ≤ (supp x).card
  omega

theorem Distance.keeps {n : ℕ} (a : Distance A univ n) (loss : sᶜ.card < n) :
    dim A s = Rank A := by
  apply cut_zero_of
  intro x hx
  obtain ⟨m,z⟩ := mem_cut.mp hx
  funext i
  by_contra ne
  have size := a x m ⟨i,mem_univ i,ne⟩
  have sub : supp x ⊆ sᶜ := fun j hj => mem_compl.mpr (fun k => mem_supp.mp hj (z j k))
  exact loss.not_ge (size.trans (card_le_card sub))

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
