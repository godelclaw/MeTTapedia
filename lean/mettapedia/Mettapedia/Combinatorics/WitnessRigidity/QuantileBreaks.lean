import Mettapedia.Combinatorics.WitnessRigidity.QuantileCuts

/-!
# The exact size of a sorted coupling
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Quantile
open Finset LatticePacking
open scoped Classical

variable {I Ω B M : Type*} {A : I → Type*}
variable [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M]

noncomputable section

variable [∀ i, LinearOrder (A i)]
variable {μ : ∀ i, A i → M} {m : M}
variable {t : Finset (∀ i, A i)} {w : (∀ i, A i) → M}

def support [Fintype B] (p : B → M) := univ.filter (fun a => 0 < p a)

def jumps [Fintype B] [LinearOrder B] (p : B → M) :=
  (support p).image fun a => ∑ b with b ≤ a, p b

theorem Sorted.strict (h : Sorted t w μ m) {x y : ∀ i, A i} (hy : y ∈ t) (hxy : x < y) :
    cdf t w x < cdf t w y := by
  refine lt_of_le_of_lt ?_ (h.step hy)
  apply sum_le_sum_of_subset_of_nonneg
  · intro z hz
    exact mem_filter.mpr ⟨(mem_filter.mp hz).1,lt_of_le_of_lt (mem_filter.mp hz).2 hxy⟩
  · exact fun z hz _ => h.nn z (mem_filter.mp hz).1

theorem Sorted.jump (h : Sorted t w μ m) (i : I) [Fintype (A i)] :
    jumps (μ i) ⊆ t.image (cdf t w) := by
  intro r hr
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hr
  have hp := (mem_filter.mp ha).2
  rw [← h.marg] at hp
  let s := t.filter (fun z => z i ≤ a)
  have he : s.Nonempty := by
    by_contra hn
    have hz : mass t w (fun z => id z i) a = 0 := by
      unfold mass
      apply sum_eq_zero
      intro z hz
      simp only [mem_filter,id] at hz
      exact (hn ⟨z,mem_filter.mpr ⟨hz.1,hz.2.le⟩⟩).elim
    exact hp.ne' hz
  obtain ⟨x,hx,maximal⟩ := exists_max_image s (cdf t w) he
  obtain ⟨xt,xa⟩ := mem_filter.mp hx
  refine mem_image.mpr ⟨x,xt,?_⟩
  rw [h.toRealizes.event i,cdf]
  congr 1
  apply filter_congr
  intro y yt
  refine ⟨fun hy => (hy i).trans xa,fun hy => ?_⟩
  exact (h.chain y yt x xt).elim id (fun xy =>
    xy.eq_or_lt.elim (fun he => he.ge) fun hl =>
      ((h.strict yt hl).not_ge (maximal y (mem_filter.mpr ⟨yt,hy⟩))).elim)

variable [Fintype I] [Nonempty I] [∀ i, Fintype (A i)]

theorem Sorted.ends (h : Sorted t w μ m) :
    t.image (cdf t w) = univ.biUnion (fun i => jumps (μ i)) := by
  apply Subset.antisymm
  · intro r hr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    obtain ⟨i,hi⟩ := h.attains x
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨x i,mem_filter.mpr
      ⟨mem_univ _,h.toRealizes.support hx (h.pos x hx) i⟩,hi.symm⟩⟩
  · intro r hr
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hr
    exact h.jump i hi

theorem Sorted.card_eq (h : Sorted t w μ m) :
    t.card = (univ.biUnion (fun i => jumps (μ i))).card := by
  rw [← h.ends,eq_comm,card_image_iff]
  intro x hx y hy he
  rcases h.chain x hx y hy with hxy|hyx
  · exact hxy.eq_or_lt.resolve_right fun hl => (h.strict hy hl).ne he
  · exact (hyx.eq_or_lt.resolve_right fun hl => (h.strict hx hl).ne he.symm).symm

omit [IsOrderedAddMonoid M] in
theorem trim_last [Fintype B] [LinearOrder B] {p : B → M}
    (hn : ∀ a, 0 ≤ p a) (hm : ∑ a, p a = m) :
    ((jumps p).erase m).card ≤ (support p).card - 1 := by
  rcases (support p).eq_empty_or_nonempty with h|h
  · simp [jumps,h]
  obtain ⟨a,ha,hl⟩ := exists_max_image _ id h
  have he : (∑ b with b ≤ a, p b) = m := by
    refine (sum_filter_of_ne ?_).trans hm
    intro b _ nb
    exact hl b (mem_filter.mpr ⟨mem_univ _,(hn b).lt_of_ne nb.symm⟩)
  have last : m ∈ jumps p := mem_image.mpr ⟨a,ha,he⟩
  rw [card_erase_of_mem last]
  exact Nat.sub_le_sub_right card_image_le _

theorem Sorted.card_le (h : Sorted t w μ m) (hμ : Rows μ m) :
    t.card ≤ 1 + ∑ i, ((support (μ i)).card - 1) := by
  let r := univ.biUnion (fun i => (jumps (μ i)).erase m)
  have sub : univ.biUnion (fun i => jumps (μ i)) ⊆ insert m r := by
    intro a ha
    obtain ⟨i,hi,hj⟩ := mem_biUnion.mp ha
    by_cases hm : a = m
    · exact mem_insert.mpr (.inl hm)
    · exact mem_insert_of_mem (mem_biUnion.mpr ⟨i,hi,mem_erase.mpr ⟨hm,hj⟩⟩)
  rw [h.card_eq,add_comm]
  exact (card_le_card sub).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (card_biUnion_le.trans
      (sum_le_sum fun i _ => trim_last (hμ.nn i) (hμ.total i))) _))

end

end Mettapedia.Combinatorics.WitnessRigidity.Quantile
