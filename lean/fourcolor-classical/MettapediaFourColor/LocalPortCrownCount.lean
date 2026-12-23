import MettapediaFourColor.WingCoverage
import MettapediaFourColor.CurvatureSixStarSupply

/-!
# Overlap of defect neighbourhoods

Begin with all high vertices. Whenever a five touches a centre already
used, its closed star adds at most two vertices. When this stops, the
unused fives touch only one another among the defects. The paired-star
bound applies to this entire remainder without choosing a matching.
-/
namespace FourColor.Augment.Local.Port.Dual.Crown
open SimpleGraph WingCoverage CurvatureSixStarSupply

noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem overlap_bound (L H : Finset V) (wing : FaceSaturation.Wings G)
    (low : ∀ x ∈ L, G.degree x = 5)
    (live : ∀ x ∈ L, ∃ y ∈ L ∪ H, G.Adj x y) :
    ∃ T ⊆ L, (∀ x ∈ L, ∀ y ∈ T ∪ H, G.Adj x y → x ∈ T) ∧
      (region G (L ∪ H)).card ≤
        (region G H).card + 2 * L.card + 4 * ((L \ T).card / 2) := by
  let P (T : Finset V) :=
    (region G (T ∪ H)).card ≤ (region G H).card + 2 * T.card
  obtain ⟨T,mem,best⟩ := (L.powerset.filter P).exists_max_image Finset.card (by
    exact ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      by simp [P]⟩⟩)
  obtain ⟨sub,ok⟩ := Finset.mem_filter.mp mem
  have inside := Finset.mem_powerset.mp sub
  have closed (x) (hx : x ∈ L) (y) (hy : y ∈ T ∪ H) (edge : G.Adj x y) : x ∈ T := by
    by_contra fresh
    have pay := extend G wing (T ∪ H) hy edge.symm (d := 2) (low x hx)
    have better : P (insert x T) := by
      unfold P at ok ⊢
      rw [Finset.insert_union,Finset.card_insert_of_notMem fresh]
      omega
    have large := best _ (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx inside),better⟩)
    rw [Finset.card_insert_of_notMem fresh] at large
    omega
  have pair (x) (hx : x ∈ L \ T) : ∃ y ∈ L \ T, G.Adj x y := by
    obtain ⟨l,t⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨y,h,e⟩ := live x l
    have no : y ∉ T ∪ H := fun b => t (closed x l y b e)
    have nh := not_or.mp (mt Finset.mem_union.mpr no)
    exact ⟨y,Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp h).resolve_right nh.2,nh.1⟩,e⟩
  have rest := paired G (d := 2) wing (fun x hx => low x (Finset.mem_sdiff.mp hx).1) pair
  have cover : region G (L ∪ H) ⊆ region G (T ∪ H) ∪ region G (L \ T) := by
    intro v h
    obtain ⟨x,hx,a⟩ := Finset.mem_biUnion.mp h
    by_cases b : x ∈ T ∪ H
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨x,b,a⟩)
    have n := not_or.mp (mt Finset.mem_union.mpr b)
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨x,Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hx).resolve_right n.2,n.1⟩,a⟩)
  refine ⟨T,inside,closed,?_⟩
  have card := Finset.card_sdiff_add_card_eq_card inside
  have enough := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  unfold P at ok
  omega

variable [G.LocallyFinite]

def attached : Finset V := by
  classical
  exact (fives G).filter (fun x => ∃ y ∈ high G, G.Adj x y)

omit [DecidableEq V] in
/-- Only fives outside the high neighbourhood can start a fresh component. -/
theorem components (wing : FaceSaturation.Wings G) (minimum : ∀ v, 5 ≤ G.degree v)
    (balance : (∑ v : V, (6 - (G.degree v : ℤ))) = 12)
    (live : ∀ x, G.degree x = 5 → ∃ y, G.Adj x y ∧ G.degree y ≠ 6)
    (absent : ¬ SixStarCounting.AllSixStar G) :
    Fintype.card V ≤ 24 + 3 * negativeCurvature G + 7 * highCount G +
      4 * ((12 + negativeCurvature G - (attached G).card) / 2) := by
  classical
  have split := defects_eq_union G minimum
  have low (x) (hx : x ∈ fives G) : G.degree x = 5 := (Finset.mem_filter.mp hx).2
  obtain ⟨T,inside,closed,bound⟩ := overlap_bound G (fives G) (high G) wing (by
    intro x hx
    exact (SimpleGraph.degree_instance_independent x _ _).trans (low x hx)) (by
    intro x hx
    obtain ⟨y,e,b⟩ := live x (low x hx)
    exact ⟨y,by rw [← split]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩,e⟩)
  have hits : attached G ⊆ T := by
    intro x hx
    obtain ⟨l,y,h,e⟩ := Finset.mem_filter.mp hx
    exact closed x l y (Finset.mem_union_right _ h) e
  have cost : (region G (high G)).card ≤ negativeCurvature G + 7 * highCount G := by
    calc
      _ ≤ ∑ v ∈ high G, (star G v).card := Finset.card_biUnion_le
      _ = ∑ v ∈ high G, ((G.degree v - 6) + 7) := by
        apply Finset.sum_congr rfl
        intro v hv
        have h : 7 ≤ G.degree v := (Finset.mem_filter.mp hv).2
        have same : (star G v).card = G.degree v + 1 :=
          (size G v).trans (congrArg (· + 1) (degree_instance_independent v _ _))
        rw [same]
        omega
      _ = _ := by simp [Finset.sum_add_distrib,negativeCurvature,highCount,Nat.mul_comm]
  have covers : (Finset.univ : Finset V) ⊆ region G (SixStarCounting.defects G) :=
    fun v hv => by
      obtain ⟨x,hx,e⟩ := Finset.mem_biUnion.mp (SixStarCounting.cover G absent hv)
      refine Finset.mem_biUnion.mpr ⟨x,hx,(mem_star G x v).mpr ?_⟩
      exact (Finset.mem_insert.mp e).imp_right (G.mem_neighborFinset x v).mp
  rw [split] at covers
  have size := (Finset.card_le_card covers).trans bound
  rw [Finset.card_univ] at size
  have more := Finset.card_le_card hits
  have diff := Finset.card_sdiff_add_card_eq_card inside
  have total := fives_eq_of_curvature G minimum balance
  omega

end
end FourColor.Augment.Local.Port.Dual.Crown
