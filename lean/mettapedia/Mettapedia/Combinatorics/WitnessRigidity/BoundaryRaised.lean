import Mettapedia.Combinatorics.WitnessRigidity.BoundarySilent

/-!
# A small residual space cannot lose every leading contraction
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace BoundaryRank

open Filtration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x T : Finset ι} {i j : ι} {b c : Bool}
  {m n r s t a : ℕ} {U V : Submodule F (Finset ι → F)}


theorem double_face (u : Finset ι → F) (i j : ι) :
    face u {i,j} {i,j} = face (u * bit F i * bit F j) ∅ ∅ := by
  simp only [face,sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases a : i ∈ x <;> by_cases b : j ∈ x
  · rw [ite_eq_left (inter_eq_right.mpr (show ({i,j}:Finset ι) ⊆ x by exact insert_subset a (singleton_subset_iff.mpr b)))]
    simp [bit,a,b]
  · have ne : x ∩ {i,j} ≠ ({i,j}:Finset ι) :=
      fun h => b (mem_inter.mp (h.symm ▸ (show j ∈ ({i,j}:Finset ι) by simp))).1
    simp [bit,b,ne]
  all_goals
    have ne : x ∩ {i,j} ≠ ({i,j}:Finset ι) :=
      fun h => a (mem_inter.mp (h.symm ▸ mem_insert_self ..)).1
    rw [ite_eq_right ne]
    simp [bit,a]

theorem Silent.raised (d : Silent f Y) (p : Pivot f Y) (big : 3 ≤ Y.card)
    (pr : AffineProjection f T) (sz : (T \ Y).card ≤ 2) (hi : i ∈ T \ Y) :
    Vanishes (residual f Y i) Y.card := by
  have a : AffineProjection (residual f Y i) T := by
    intro k
    obtain ⟨L,h,e⟩ := pr k
    exact ⟨L,h,fun x hx => e x (left_ne_zero_of_mul hx)⟩
  apply a.order_iff.mpr
  intro S hs
  rw [face_project]
  let A := T ∩ S
  have low := p.residual_order i
  have cap : A.card ≤ S.card := card_le_card inter_subset_right
  by_cases small : A.card < Y.card - 1
  · exact low A small
  have count : A.card = Y.card - 1 := by omega
  by_contra v
  have w : Pivot (residual f Y i) A := ⟨by rwa [count],v⟩
  have sub : A ⊆ T \ Y := by
    intro k hk
    refine mem_sdiff.mpr ⟨(mem_inter.mp hk).1,fun ky => ?_⟩
    have a := d _ (show residual f Y i ∈ residualSpace f Y from ⟨_,p.centered_bit i,rfl⟩) k ky false
    have z := a (A.erase k) (by rw [card_erase_of_mem hk]; omega)
    rw [cut_face _ (notMem_erase _ _),insert_erase hk] at z
    exact v z
  have size := card_le_card sub
  have e : A = T \ Y := eq_of_subset_of_card_le sub (by omega)
  have ik : i ∈ A := e.symm ▸ hi
  obtain ⟨j,hj⟩ := card_eq_one.mp (show (A.erase i).card = 1 by rw [card_erase_of_mem ik]; omega)
  have eq : A = {i,j} := by rw [← hj,insert_erase ik]
  have z := w.face_ne (Subset.refl A)
  rw [eq,double_face] at z
  exact z (d.repeat_bit p i j ∅ (by rw [card_empty]; omega))

theorem Silent.zero_rank (d : Silent f Y) (p : Pivot f Y) (big : 3 ≤ Y.card)
    (lo : rank f Y ≤ 2) (tight : charge Y.card (weight f) = tariff (rank f Y)) :
    rank f Y = 0 := by
  obtain ⟨T,sub,sz,pr⟩ := minimum_coordinates p
  have small : (T \ Y).card ≤ 2 := by rw [card_sdiff_of_subset sub]; unfold rank at lo; omega
  have z := Submodule.finrank_eq_zero.mp (no_high p tight)
  have fixed (i) (hi : i ∈ T) (x) (hx : f x ≠ 0) : bit F i x = predict f Y i (x ∩ Y) := by
    by_cases hy : i ∈ Y
    · symm
      apply p.predict_of_constant inter_subset_right i
      intro a ha
      have h := (mem_cell.mp ha).2
      have v : i ∈ a ↔ i ∈ x := by
        simpa [hy] using (show i ∈ a ∩ Y ↔ i ∈ x ∩ Y by rw [h])
      simp [bit,v]
    have w : residual f Y i ∈ level (residualSpace f Y) Y.card :=
      ⟨⟨_,p.centered_bit i,rfl⟩,d.raised p big pr small (mem_sdiff.mpr ⟨hi,hy⟩)⟩
    rw [z,Submodule.mem_bot] at w
    have e : f x * (bit F i x - predict f Y i x) = 0 := congrFun w x
    exact (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hx)).trans (predict_eq rfl f i)
  have w : weight f ≤ 2^Y.card := by
    have inj : Set.InjOn (fun x => x ∩ Y) (↑(univ.filter fun x => f x ≠ 0)) := by
      intro x hx y hy eq
      have a := (mem_filter.mp hx).2
      have b := (mem_filter.mp hy).2
      refine pr.injective a b (ext_bit (K := F) fun i => ?_)
      by_cases it : i ∈ T
      · have e := fixed i it x a
        change x ∩ Y = y ∩ Y at eq
        rw [eq,← fixed i it y b] at e
        simpa [bit,it] using e
      simp [bit,it]
    rw [← card_powerset]
    exact card_le_card_of_injOn _ (fun x _ => mem_powerset.mpr inter_subset_right) inj
  have h := charge_zero.mpr (le_antisymm w p.minimum)
  rw [tariff_small (by omega),h] at tight
  exact_mod_cast tight.symm

theorem First.dichotomy (h : First f n r) (p : Pivot f (insert i Y)) (hi : i ∉ Y)
    (e : Y.card = n) (big : 3 ≤ n) :
    ∃ b s, Tight (cut F i b f) n s ∧ (s = 0 ∨ s+1 = r) := by
  obtain ⟨b,s,w,hb⟩ := h.split_pivot p hi e
  refine ⟨b,s,w,?_⟩
  rcases hb with z|z|⟨rfl,_,a⟩
  · exact .inl z
  · exact .inr z
  subst n
  have x := h.silent p hi rfl w a
  have q := branch_pivot p hi b
  have r := w.rank_eq q rfl
  left
  exact r.symm.trans (x.zero_rank q big (by omega) (by rw [r,w.eq]))

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
