import Mettapedia.Combinatorics.WitnessRigidity.SchurNineSplit

/-!
# Any three different directions are independent at pair rank five
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C D E H S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

theorem general_one (one : 1 ∈ A) (inj : Set.InjOn (column A) t) : General A t 1 := by
  apply general_of_pick
  intro s st size i hi out
  rcases s.eq_empty_or_nonempty with rfl | ⟨j,hj⟩
  · exact full_detect (Full.of_one one) _
  have sub : s ⊆ {j} := fun k hk => mem_singleton.mpr (card_le_one.mp size k hk j hj)
  exact ((not_twin one).mp (fun h => out (inj hi (st hj) (twin_iff.mp h) ▸ hj))).shrink sub

theorem Aligned.general (h : Aligned A B) (a : Shape A o) (b : Shape B o)
    (r : Rank A = 3) (small : Rank (A*B) ≤ 5) (no : ∀ s, ¬Nine A o s)
    (inj : Set.InjOn (column A) t) : General A t 2 := by
  intro u ut bound
  have two := general_one a.one inj
  by_cases few : u.card ≤ 2
  · exact two _ ut few
  have free := (two.mul (general_one b.one (h.inj inj))) _ ut bound
  by_contra nf
  have low : dim A u ≤ 2 := by
    have le := dim_card A u
    unfold Free at nf
    omega
  obtain ⟨i,_,x,hx,nz⟩ := extend_one (show dim A u < dim A univ by rw [dim_univ,r]; omega)
  obtain ⟨m,z⟩ := mem_cut.mp hx
  let s := univ.filter (fun j => x j = 0)
  have st : u ⊆ s := fun j hj => mem_filter.mpr ⟨mem_univ _,z j hj⟩
  have l : dim A s ≤ 2 := by
    have cmp := detect_rank (s := s) (A := A) (i := i)
      ⟨x,mem_cut.mpr ⟨m,fun _ n => (mem_filter.mp n).2⟩,nz⟩
    omega
  have le := dim_mono (A*B) st
  rw [free] at le
  have e : sᶜ = univ.filter (fun j => x j ≠ 0) := by ext j; simp [s]
  have k := by_support m B
  change dim (A*B) s + _ ≤ _ at k
  obtain ⟨v,hv⟩ := h.split a b l (by rw [e]; omega)
  exact no v hv

theorem Shape.transversal (a : Shape A o) :
    ∃ t : Finset I, o ∈ t ∧ Set.InjOn (column A) t ∧ 8 ≤ t.card := by
  obtain ⟨s,st,inj,eq⟩ := SchurCode.transversal (Ordinary o) A
  have n : o ∉ s := fun m => ordinary_iff.mp (st m) rfl
  have lower := a.seven
  unfold directions at lower
  rw [← eq,card_image_of_injOn inj] at lower
  refine ⟨insert o s,mem_insert_self _ _,?_,by rw [card_insert_of_notMem n]; omega⟩
  intro i hi j hj e
  rcases mem_insert.mp hi with rfl | m <;> rcases mem_insert.mp hj with rfl | l
  · rfl
  · exact (a.distinct (ordinary_iff.mp (st l)) (twin_iff.mpr e.symm)).elim
  · exact (a.distinct (ordinary_iff.mp (st m)) (twin_iff.mpr e)).elim
  exact inj m l e

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
