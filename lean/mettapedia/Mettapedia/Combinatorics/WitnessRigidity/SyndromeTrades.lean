import Mettapedia.Combinatorics.WitnessRigidity.SyndromeBasis

/-!
# Two independent changes force all ternary values

On a fixed syndrome the remaining variation of an affine observation
must miss a field value if a common completion makes it Boolean.
Two disjoint variations would give all three values.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Syndrome

open Module

variable {ι V : Type*} [DecidableEq ι] [AddCommGroup V] [Module F V]
  {c : ι → V} {d : ι → F} {Y T U A B S x y : Finset ι} {i j : ι}

def Thin (c : ι → V) (Y : Finset ι) (d : ι → F) : Prop :=
  ∀ x ⊆ Y, ∃ t : F, ∀ y ⊆ Y, total c y = total c x → total d y ≠ t

def Trade (c : ι → V) (d : ι → F) (A : Finset ι) : Prop :=
  ∃ x ⊆ A, ∃ y ⊆ A, total c x = total c y ∧ total d x ≠ total d y

theorem total_union {G : Type*} [AddCommMonoid G] (a : ι → G) (s : Disjoint x y) :
    total a (x ∪ y) = total a x + total a y :=
  sum_union s

theorem rectangle (a b p q t : F) (u : a ≠ b) (v : p ≠ q)
    (e : a+p ≠ t) (f : a+q ≠ t) (g : b+p ≠ t) (h : b+q ≠ t) : False := by
  revert a b p q t; decide

omit [Module F V] in
theorem Thin.conflict (thin : Thin c Y d) (l : A ⊆ Y) (r : B ⊆ Y)
    (dis : Disjoint A B) (a : Trade c d A) (b : Trade c d B) : False := by
  obtain ⟨x,hx,y,hy,m,n⟩ := a
  obtain ⟨u,hu,v,hv,o,p⟩ := b
  obtain ⟨t,ht⟩ := thin (x ∪ u) (union_subset (hx.trans l) (hu.trans r))
  rw [total_union c (dis.mono hx hu)] at ht
  have miss {z w} (hz : z ⊆ A) (hw : w ⊆ B)
      (ez : total c z = total c x) (ew : total c w = total c u) :
      total d z + total d w ≠ t := by
    rw [← total_union d (dis.mono hz hw)]
    exact ht _ (union_subset (hz.trans l) (hw.trans r))
      (by rw [total_union c (dis.mono hz hw),ez,ew])
  exact rectangle _ _ _ _ t n p (miss hx hu rfl rfl) (miss hx hv rfl o.symm)
    (miss hy hu m.symm rfl) (miss hy hv m.symm o.symm)

theorem Columns.trade (a : Columns c Y A) {p : V →ₗ[F] F} (e : ∀ j ∈ A, p (c j) = d j)
    (h : i ∈ Y) (n : i ∉ A) (bad : p (c i) ≠ d i) : Trade c d (insert i A) := by
  obtain ⟨x,hx,y,hy,g⟩ := a.change i h
  have good {z} (hz : z ⊆ A) : p (total c z) = total d z := by
    rw [total,map_sum]
    exact sum_congr rfl fun j hj => e j (hz hj)
  refine ⟨x,hx.trans (subset_insert ..),insert i y,insert_subset_insert i hy,?_,?_⟩
  · rw [show total c (insert i y) = c i + total c y from sum_insert (notMem_mono hy n),g]
    exact (sub_add_cancel ..).symm
  intro eq
  apply bad
  rw [g,map_sub,good hx,good hy,eq]
  unfold total
  rw [sum_insert (notMem_mono hy n),add_sub_cancel_right]

/-- Modulo a linear reading of the syndrome there is at most one
exceptional coefficient on the indicated coordinates. -/
def Unary (c : ι → V) (T : Finset ι) (d : ι → F) : Prop :=
  ∃ p : V →ₗ[F] F, (T.filter fun i => p (c i) ≠ d i).card ≤ 1

/-- A reading that cannot be changed at fixed syndrome is linear
in the syndrome on the whole block. -/
theorem of_no_trade [Module.Finite F V] (h : ¬Trade c d T) :
    ∃ p : V →ₗ[F] F, ∀ i ∈ T, p (c i) = d i := by
  obtain ⟨B,b⟩ := columns c T
  obtain ⟨p,hp⟩ := b.fit d
  refine ⟨p,?_⟩
  intro i hi
  by_contra bad
  have n : i ∉ B := fun u => bad (hp i u)
  obtain ⟨x,hx,y,hy,eq,ne⟩ := b.trade hp hi n bad
  exact h ⟨x,hx.trans (insert_subset hi b.sub),y,hy.trans (insert_subset hi b.sub),eq,ne⟩

theorem Thin.unary [Module.Finite F V] (thin : Thin c Y d) (a : Columns c Y A) :
    Unary c (Y \ A) d := by
  obtain ⟨p,hp⟩ := a.fit d
  by_cases over : ∃ i ∈ Y \ A, p (c i) ≠ d i
  · obtain ⟨i,hi,bad⟩ := over
    obtain ⟨iy,no⟩ := mem_sdiff.mp hi
    have r := a.trade hp iy no bad
    have h : ¬Trade c d (Y \ insert i A) :=
      thin.conflict (insert_subset iy a.sub) sdiff_subset sdiff_disjoint.symm r
    obtain ⟨q,hq⟩ := of_no_trade h
    refine ⟨q,?_⟩
    have same {j} (hj : j ∈ (Y \ A).filter fun k => q (c k) ≠ d k) : j = i := by
      obtain ⟨t,ne⟩ := mem_filter.mp hj
      obtain ⟨jy,ja⟩ := mem_sdiff.mp t
      by_contra n
      exact ne (hq j (mem_sdiff.mpr ⟨jy,by simp [n,ja]⟩))
    exact card_le_one.mpr fun _ u _ v => (same u).trans (same v).symm
  push Not at over
  refine ⟨p,?_⟩
  rw [filter_eq_empty_iff.mpr (show ∀ i ∈ Y \ A, ¬ p (c i) ≠ d i from
    fun i hi e => e (over i hi))]
  simp

/-- Only one basis is fixed. It works simultaneously for every reading. -/
theorem controls [Module.Finite F V] (c : ι → V) (Y : Finset ι) :
    ∃ T ⊆ Y, Y.card ≤ T.card + finrank F V ∧
      ∀ d : ι → F, Thin c Y d → Unary c T d := by
  obtain ⟨A,a⟩ := columns c Y
  refine ⟨_,sdiff_subset,?_,fun _ h => h.unary a⟩
  rw [card_sdiff_of_subset a.sub]
  have := a.size
  omega

end Syndrome

end Mettapedia.Combinatorics.WitnessRigidity
