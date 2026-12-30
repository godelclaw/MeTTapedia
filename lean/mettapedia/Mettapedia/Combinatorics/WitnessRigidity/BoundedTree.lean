import Mettapedia.Combinatorics.WitnessRigidity.BoundedEnds

/-!
# Disjoint sets of endpoints for different first steps
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BoundedSelection
open Finset CrossRead Isolation LabelCover
open scoped Classical

noncomputable section

variable {K Y : Type*} [Fintype K] {F : K → Finset Y}
variable {U W : Finset K} {S T : Finset Y} {a D t n : ℕ} {i j k z : K} {x y : Y}


def next (F : K → Finset Y) (U : Finset K) (i : K) :=
  U.filter fun j => i ≠ j ∧ ∃ y, incident F y = {i,j}

def ends (F : K → Finset Y) (U W : Finset K) (n : ℕ) (i : K) :=
  univ.filter fun z => ∃ S, PathSet F U W n i z S

theorem branches (hi : i ∉ W) (hf : IsolatesSmall F a) (ha : 2*(n+1) ≤ a) :
    (↑(next F U i \ W) : Set K).PairwiseDisjoint (ends F U (insert i W) n) := by
  intro j hj k hk hn
  obtain ⟨hl,hw⟩ := mem_sdiff.mp hj
  obtain ⟨hr,hv⟩ := mem_sdiff.mp hk
  obtain ⟨_,hij,y,hy⟩ := mem_filter.mp hl
  obtain ⟨_,hik,x,hx⟩ := mem_filter.mp hr
  apply disjoint_left.mpr
  intro z hz hz'
  obtain ⟨S,hS⟩ := (mem_filter.mp hz).2
  obtain ⟨T,hT⟩ := (mem_filter.mp hz').2
  have he := (hS.step hy hij hi hw).unique (hT.step hx hik hi hv) hf ha
  have hm : y ∈ insert x T := he ▸ mem_insert_self _ _
  have hxy : y = x := (mem_insert.mp hm).resolve_right (fun h =>
    hT.free y h i (mem_insert_self _ _) (mem_incident.mp (by rw [hy];simp)))
  have hjk : j ∈ ({i,k} : Finset K) := by rw [← hx,← hxy,hy];simp
  exact hn (mem_singleton.mp ((mem_insert.mp hjk).resolve_left (Ne.symm hij)))

theorem descend (hi : i ∉ W) :
    (next F U i \ W).biUnion (ends F U (insert i W) n) ⊆ ends F U W (n+1) i := by
  intro z h
  obtain ⟨j,hj,hz⟩ := mem_biUnion.mp h
  obtain ⟨hl,hw⟩ := mem_sdiff.mp hj
  obtain ⟨_,hij,y,hy⟩ := mem_filter.mp hl
  obtain ⟨S,hS⟩ := (mem_filter.mp hz).2
  exact mem_filter.mpr ⟨mem_univ _,_,hS.step hy hij hi hw⟩

theorem breadth (hf : IsolatesSmall F a) (ha : 2*t ≤ a)
    (hd : ∀ i ∈ U, D+t ≤ (next F U i).card) (hu : i ∈ U) (hi : i ∉ W)
    (hw : W.card + n ≤ t) : (D+1)^n ≤ (ends F U W n i).card := by
  induction n generalizing i W with
  | zero =>
    rw [pow_zero]
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,∅,PathSet.nil hu⟩⟩
  | succ n ih =>
    apply le_trans _ (card_le_card (descend hi))
    rw [card_biUnion (branches hi hf (by omega : 2*(n+1) ≤ a))]
    let T := next F U i \ W
    have hc : D+1 ≤ T.card := by
      have hh := hd i hu
      have hs : (next F U i).card ≤ T.card + W.card :=
        (card_le_card (show next F U i ⊆ T ∪ W from by intro j hj; by_cases h : j ∈ W <;> simp [T,h,hj])).trans
          (card_union_le _ _)
      omega
    rw [pow_succ']
    refine (Nat.mul_le_mul_right ((D+1)^n) hc).trans ?_
    rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro j hj
    obtain ⟨hl,hw'⟩ := mem_sdiff.mp hj
    obtain ⟨hu',hne,_⟩ := mem_filter.mp hl
    exact ih hu' (by simp [hw',Ne.symm hne]) (by rw [card_insert_of_notMem hi];omega)

end

end Mettapedia.Combinatorics.WitnessRigidity.BoundedSelection
