import Mettapedia.Combinatorics.WitnessRigidity.SchurMDSGrowth

/-!
# A word of weight two itself forces a third dimension of growth
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C S T U : Code I} {x y z f g : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

theorem Distance.erase (wt : Distance A t 2) :
    dim A (t.erase i) = dim A t := by
  refine le_antisymm (dim_mono _ (erase_subset _ _)) ?_
  by_contra! h
  obtain ⟨j,hj,x,hx,ne⟩ := extend_one h
  have cmp := wt x (cut_le A _ hx) ⟨j,hj,ne⟩
  have sub : (t.filter fun k => x k ≠ 0) ⊆ {i} := by
    intro k hk
    obtain ⟨kt,nk⟩ := mem_filter.mp hk
    rw [mem_singleton]
    exact by_contra fun neq => nk ((mem_cut.mp hx).2 k (mem_erase.mpr ⟨neq,kt⟩))
  exact absurd (cmp.trans (card_le_card sub)) (by simp)

theorem Distance.loss (wt : Distance A t 2) (st : s ⊆ t) (size : 0 < (t \ s).card) :
    dim A t + 1 ≤ dim A s + (t \ s).card := by
  obtain ⟨i,hi⟩ := card_pos.mp size
  obtain ⟨it,out⟩ := mem_sdiff.mp hi
  have se : s ⊆ t.erase i :=
    fun k hk => mem_erase.mpr ⟨fun h => out (h ▸ hk),st hk⟩
  have v := dim_shorten A se
  have l := dim_card (cut A s) (t.erase i \ s)
  rw [card_sdiff_of_subset se,card_erase_of_mem it] at l
  rw [wt.erase (i := i)] at v
  rw [card_sdiff_of_subset st] at size ⊢
  omega

theorem two_extra (x : I → ℚ) (hx : x ∈ A)
    (wt : Distance A t 2) (a : Full A) (b : Full B) (p : General B t 2)
    (size : dim A t + 3 ≤ t.card) (pair : (t.filter fun i => x i ≠ 0).card = 2) :
    dim A t + 3 ≤ dim (A*B) t := by
  let s := t.filter fun i => x i = 0
  have st : s ⊆ t := filter_subset _ _
  have small : (t \ s).card = 2 := by
    have e : t \ s = t.filter fun i => x i ≠ 0 := by
      ext k
      simp only [s,mem_sdiff,mem_filter]
      tauto
    rwa [e]
  have low := wt.loss st (by omega)
  have main := (p.sub st).growth a b
  have gain := outside (show x ∈ cut A s from
    mem_cut.mpr ⟨hx,fun _ m => (mem_filter.mp m).2⟩) B t
  rw [union_eq_right.mpr st,p _ (filter_subset _ _) (by omega),pair] at gain
  rw [card_sdiff_of_subset st] at small low
  omega

/-- Distance two suffices, even if the second code has repeated directions. -/
theorem Plane.gap_two {n : ℕ} (a : Plane A t) (ha : Full A) (b : Full B)
    (rk : dim B t = n+3) (wt : Distance B t 2) (size : n+8 ≤ t.card)
    (ho : o ∈ t) (d : Detect (A*A*A) (t.erase o) o) :
    n+6 ≤ dim (A*B) t := by
  by_cases large : Distance B t 3
  · exact a.gap ha b rk large size ho d
  unfold Distance at large
  push Not at large
  obtain ⟨x,hx,ne,h⟩ := large
  have two := wt x hx ne
  have low := two_extra x hx wt b ha a.general (by omega) (by omega)
  rw [mul_comm,rk] at low
  exact low

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
