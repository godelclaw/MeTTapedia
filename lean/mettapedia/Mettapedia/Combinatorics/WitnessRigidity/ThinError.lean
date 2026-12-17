import Mettapedia.Combinatorics.WitnessRigidity.ExtensionMoment

/-!
# A sharp fair-coin witness below three halves

A minimal discrepancy concerns a single biased edge or a square with
exactly one doubled corner. All other visible bits may be fixed. In
both cases a Boolean query loses at least one twentieth in probability.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace ExtensionCount

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : Finset ι → F}
  {Y S y x B D : Finset ι} {i j : ι} {q : Finset ι → ℕ}

theorem active (p : Pivot f Y) (t : Thin f Y) (sub : B ∪ D ⊆ Y)
    (hi : i ∈ D) (a : Changes B D (counts f Y) i y) :
    ∃ j, Varies f Y j ∧ slope (predict f Y j) i ≠ 0 := by
  obtain ⟨hb,hd⟩ := union_subset_iff.mp sub
  have he := a.1.trans hd
  have h₀ := union_subset hb he
  have h₁ := union_subset hb (insert_subset_iff.mpr ⟨hd hi,he⟩)
  have e := card_pos.mpr (p.nonempty h₀)
  have g := card_pos.mpr (p.nonempty h₁)
  have ne := a.2.2
  have big : ∃ w, 1 < (cell f Y w).card := by
    unfold counts at ne
    by_cases h : 1 < (cell f Y (B ∪ y)).card
    · exact ⟨_,h⟩
    exact ⟨B ∪ insert i y,by omega⟩
  obtain ⟨w,hw⟩ := big
  obtain ⟨j,hj⟩ := exists_active hw
  obtain ⟨z,hz⟩ := card_pos.mp hj
  have v := varies_iff.mpr (weight_pos.mpr ⟨z,(mem_cell.mp hz).1⟩)
  refine ⟨j,v,fun slope_zero => ne ?_⟩
  have ni : i ∉ B ∪ y := by
    intro m
    have r : B ∪ insert i y = B ∪ y := by rw [union_insert,insert_eq_of_mem m]
    exact ne (congrArg _ r.symm)
  unfold counts
  rw [p.cell_formula t v h₀,p.cell_formula t v h₁,union_insert,
    (p.predict_linear j).step ni,slope_zero,add_zero]

theorem OneEdge.sum_thin (b : OneEdge B D (counts f Y) i y)
    (p : Pivot f Y) (t : Thin f Y) (sub : B ∪ D ⊆ Y) (dis : Disjoint B D) :
    total B D (counts f Y) = 2^D.card+1 := by
  obtain ⟨j,v,n⟩ := active p t sub b.free b.edge
  obtain ⟨hb,hd⟩ := union_subset_iff.mp sub
  have e (z) (hz : z ∈ (D.erase i).powerset) :
      (counts f Y (B ∪ z) : ℤ) + counts f Y (insert i B ∪ z) =
        2 + if z = y then 1 else 0 := by
    obtain ⟨s,u⟩ := subset_erase.mp (mem_powerset.mp hz)
    have h₀ := union_subset hb (s.trans hd)
    have h₁ := union_subset hb (insert_subset_iff.mpr ⟨hd b.free,s.trans hd⟩)
    have nn : i ∉ B ∪ z := by simp [u,disjoint_right.mp dis b.free]
    have w : counts f Y (B ∪ z) + counts f Y (B ∪ insert i z) ≤ 3 := by
      unfold counts
      rw [p.cell_formula t v h₀,p.cell_formula t v h₁,union_insert,(p.predict_linear j).step nn]
      exact (show ∀ u c : F, c ≠ 0 → 1 + miss u + (1 + miss (u+c)) ≤ 3 by decide) _ _ n
    have a₀ : 0 < counts f Y (B ∪ z) := card_pos.mpr (p.nonempty h₀)
    have a₁ : 0 < counts f Y (B ∪ insert i z) := card_pos.mpr (p.nonempty h₁)
    rw [insert_union,← union_insert]
    split
    · next eq => subst z; have := b.edge.2.2; omega
    · next ne => have := b.agree hz ne; omega
  have eq := total_split (B := B) (q := counts f Y) (notMem_erase i D)
  rw [insert_erase b.free] at eq
  have hy : y ∈ (D.erase i).powerset := mem_powerset.mpr (subset_erase.mpr
    ⟨b.edge.1,b.edge.2.1⟩)
  rw [eq,total,total,← sum_add_distrib,sum_congr rfl e,sum_add_distrib]
  simp [hy,card_powerset,← pow_succ,card_erase_add_one b.free]


omit [Fintype ι] in
theorem OneEdge.unit {k : Finset ι → ℕ} {u : ℕ} (a : OneEdge B D k i x)
    (bounds : ∀ z ⊆ D, u ≤ k (B ∪ z) ∧ k (B ∪ z) ≤ u+1) :
    (delta B k i x).natAbs = 1 := by
  have := a.edge.2.2
  obtain ⟨l,h⟩ := bounds x a.edge.1
  obtain ⟨l',h'⟩ := bounds _ (insert_subset_iff.mpr ⟨a.free,a.edge.1⟩)
  unfold delta
  omega

/-- On the resulting face the exact absolute probability change is
1 / (2^d * (2^d + 1)), where d is one or two. -/
theorem thin_error (p : Pivot f Y) (t : Thin f Y) (bq : ∀ z ⊆ Y, q z ≤ 1)
    (c : Conflict ∅ Y q (counts f Y)) :
    ∃ B D, B ∪ D ⊆ Y ∧ Disjoint B D ∧ (D.card = 1 ∨ D.card = 2) ∧
      total B D (counts f Y) = 2^D.card+1 ∧ (error B D q (counts f Y)).natAbs = 1 := by
  obtain ⟨B,D,sub,dis,h,u⟩ := c.minimal (Y := Y) (by simp) (by simp)
  obtain ⟨i,x,y,a,b⟩ := u.witness h
  have e : Below (weight f) Y.card 1 := by unfold Below; unfold Thin at t; omega
  obtain ⟨S,hs,sz,v,hd⟩ := p.stability e
  have w : D.card ≤ 2 := b.size (j := 1) p v hs hd sub (fun z => by
    have := p.one_bit t z
    omega)
  have l := card_pos.mpr (show D.Nonempty from ⟨_,a.free⟩)
  refine ⟨B,D,sub,dis,by omega,b.sum_thin p t sub dis,?_⟩
  have zsub (z) (hz : z ⊆ D) := (union_subset_union (Subset.refl B) hz).trans sub
  rw [u.error_eq a b,Int.natAbs_mul,a.unit (u := 0)
    (fun z hz => ⟨Nat.zero_le _,bq _ (zsub z hz)⟩),one_mul]
  exact b.unit (u := 1) (fun z hz => ⟨card_pos.mpr (p.nonempty (zsub z hz)),p.one_bit t _⟩)

end ExtensionCount

end Mettapedia.Combinatorics.WitnessRigidity
