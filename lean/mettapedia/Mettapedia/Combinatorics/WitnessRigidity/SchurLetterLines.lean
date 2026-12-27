import Mettapedia.Combinatorics.WitnessRigidity.SchurLetterChart

/-!
# Tags classify the lines through the target
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C D E H S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

theorem Chart.off_line (a : Chart A o v) (hi : i ≠ o) (hj : j ≠ o) :
    tag A o v i ≠ tag A o v j ↔ Detect A {o,i} j := by
  constructor
  · intro neq
    contrapose! neq
    funext x
    let r := tag A o v i x
    let y := x.val - x.val o • (1 : I → ℚ) - r • v
    have eq (k : I) : y k = x.val k - x.val o - r * v k := by simp [y]
    have cuty : y ∈ cut A {o,i} := by
      refine mem_cut.mpr ⟨sub_mem (sub_mem x.property (A.smul_mem _ a.one)) (A.smul_mem _ a.mem),?_⟩
      simp only [mem_insert,mem_singleton,or_imp,forall_and,forall_eq,eq]
      exact ⟨by simp [a.zero],by
        change x.val i - x.val o - (x.val i - x.val o) / v i * v i = 0
        rw [div_mul_cancel₀ _ (a.ne i hi),sub_self]⟩
    have z : y j = 0 := by_contra fun ne => neq ⟨y,cuty,ne⟩
    rw [eq,sub_eq_zero] at z
    exact (eq_div_iff (a.ne j hj)).mpr z.symm
  rintro ⟨x,hx,nz⟩ eq
  obtain ⟨m,z⟩ := mem_cut.mp hx
  have e := congrFun eq (⟨x,m⟩ : A)
  change (x i - x o) / v i = (x j - x o) / v j at e
  simp only [z o (by simp),z i (by simp),sub_zero,zero_div] at e
  exact (div_ne_zero nz (a.ne j hj)) e.symm

theorem Chart.pair (a : Chart A o v) (hi : i ≠ o) : Free A {o,i} := by
  have d := (not_twin a.one).mp (a.distinct hi)
  rw [pair_comm]
  exact (single a.full o).insert d

theorem Chart.cross (a : Chart A o v) (hi : i ≠ o) (hj : j ≠ o)
    (diff : tag A o v i ≠ tag A o v j) : Detect A {i,j} o := by
  have free := (a.pair hi).insert ((a.off_line hi hj).mp diff)
  have pick := free.pick (show o ∈ ({j,o,i} : Finset I) by simp)
  exact pick.shrink (insert_subset (mem_erase.mpr ⟨hi,by simp⟩)
    (singleton_subset_iff.mpr (mem_erase.mpr ⟨hj,by simp⟩)))

theorem Chart.low (a : Chart A o v) (st : s ⊆ Ordinary o) (low : dim A (insert o s) ≤ 2)
    (hi : i ∈ s) (hj : j ∈ s) : tag A o v i = tag A o v j := by
  by_contra ne
  have d := (a.off_line (ordinary_iff.mp (st hi)) (ordinary_iff.mp (st hj))).mp ne
  have inc : ({o,i} : Finset I) ⊆ insert o s :=
    insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (mem_insert_of_mem hi))
  have cmp := detect_dim d inc (mem_insert_of_mem hj)
  have eq := (ordinary_iff.mp (st hi)).symm
  rw [a.pair eq.symm,card_insert_of_notMem (by simpa using eq),card_singleton] at cmp
  omega

theorem Chart.flat (a : Chart A o v) (st : s ⊆ Ordinary o)
    (same : ∀ i ∈ s, ∀ j ∈ s, tag A o v i = tag A o v j) : dim A (insert o s) ≤ 2 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
  · exact (dim_card _ _).trans (by simp)
  have io := ordinary_iff.mp (st hi)
  have le : dim A {o,i} ≤ 2 := (dim_card _ _).trans (by simp [io.symm])
  by_contra! h
  obtain ⟨j,hj,d⟩ := extend_one (le.trans_lt h)
  rcases mem_insert.mp hj with rfl | m
  · exact d.fresh (by simp)
  exact (a.off_line io (ordinary_iff.mp (st m))).mpr d (same _ hi _ m)

theorem Chart.equal_of (a : Chart A o v) (hi : i ≠ o) (hj : j ≠ o)
    (eq : tag A o v i = tag A o v j) (hf : f ∈ A) (z : f o = 0) (zi : f i = 0) :
    f j = 0 := by
  by_contra ne
  exact (a.off_line hi hj).mpr ⟨f,mem_cut.mpr ⟨hf,by simp [z,zi]⟩,ne⟩ eq

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
