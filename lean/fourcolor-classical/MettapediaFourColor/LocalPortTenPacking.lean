import MettapediaFourColor.LocalPortTenRegion

/-!
# Four reachable sixes per missed destination
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {s : Finset W} {p : W → Ink} [G.LocallyFinite] [Finite W]

def missed (G : SimpleGraph W) (s : Finset W) (p : W → Ink) :=
  s.filter (fun y => ¬Arrives G s p y)

def visitedSix (G : SimpleGraph W) [G.LocallyFinite] (s : Finset W) (p : W → Ink) :=
  s.filter (fun y => Arrives G s p y ∧ G.degree y = 6)

theorem Visits.packing (h : Visits G s p) (low : Low G s)
    (out : OneOutside G s) (d : Triple.Atlas R) :
    4 * (missed G s p).card + ((missed G s p).filter (fun y => G.degree y = 6)).card ≤
      (visitedSix G s p).card ∧ 5 * (missed G s p).card ≤ s.card := by
  classical
  let m := missed G s p
  let f (y) := G.neighborFinset y ∩ s
  have detail (y) (my : y ∈ m) (x) (hx : x ∈ f y) :
      x ∈ s ∧ G.Adj x y ∧ Arrives G s p x ∧ G.degree x = 6 := by
    obtain ⟨hy,a⟩ := Finset.mem_filter.mp my
    obtain ⟨adj,mx⟩ := Finset.mem_inter.mp hx
    have e := ((mem_neighborFinset _ _ _).mp adj).symm
    exact ⟨mx,e,h.neighbour low d mx hy e a⟩
  have split : (↑m : Set W).PairwiseDisjoint f := by
    intro y my u mu ne
    obtain ⟨hy,a⟩ := Finset.mem_filter.mp my
    obtain ⟨hu,b⟩ := Finset.mem_filter.mp mu
    apply Finset.disjoint_left.mpr
    intro x hx ex
    obtain ⟨mx,e,_⟩ := detail y my x hx
    exact (h.spacing low d hy hu ne a b).2 x mx e (detail u mu x ex).2.1
  have sub : m.biUnion f ⊆ visitedSix G s p := by
    intro x e
    obtain ⟨y,my,hx⟩ := Finset.mem_biUnion.mp e
    obtain ⟨mx,_,g⟩ := detail y my x hx
    exact Finset.mem_filter.mpr ⟨mx,g⟩
  have per (y) (my : y ∈ m) : 4 + (if G.degree y = 6 then 1 else 0) ≤ (f y).card := by
    have hy := (Finset.mem_filter.mp my).1
    have rest : (G.neighborFinset y \ s).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i mi j mj
      obtain ⟨a,b⟩ := Finset.mem_sdiff.mp mi
      obtain ⟨c,e⟩ := Finset.mem_sdiff.mp mj
      exact out y hy i ((mem_neighborFinset _ _ _).mp a) b j ((mem_neighborFinset _ _ _).mp c) e
    have total := Finset.card_sdiff_add_card_inter (G.neighborFinset y) s
    rw [card_neighborFinset_eq_degree] at total
    have := low _ hy
    unfold f
    split <;> omega
  have bound := Finset.card_le_card sub
  rw [Finset.card_biUnion split] at bound
  have sum := (Finset.sum_le_sum per).trans bound
  rw [Finset.sum_add_distrib,← Finset.sum_filter, Finset.sum_const,Finset.sum_const,
    smul_eq_mul, smul_eq_mul,mul_one,mul_comm _ 4] at sum
  refine ⟨sum,?_⟩
  have le : m ∪ visitedSix G s p ⊆ s :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have no : Disjoint m (visitedSix G s p) :=
    Finset.disjoint_left.mpr fun _ a b => (Finset.mem_filter.mp a).2 (Finset.mem_filter.mp b).2.1
  have c := Finset.card_le_card le
  rw [Finset.card_union_of_disjoint no] at c
  change 5 * m.card ≤ _
  omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads
