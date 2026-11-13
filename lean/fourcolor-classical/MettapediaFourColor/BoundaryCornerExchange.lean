import MettapediaFourColor.BoundaryForcedRelease

/-!
# Recolouring an exterior corner after an independent release

An exterior vertex can take another one of the three source colours after
all its neighbours of that colour have been released to colour four. Those
neighbours are independent in the common source field. If the vertex has
at most `2*k+1` exterior neighbours, some alternate colour needs at most
`k` releases.

This supplies an actual exterior operation without an interior colouring.
Compatibility with an interior field remains an additional obligation.
-/
namespace FourColor.BoundaryCornerExchange
open SimpleGraph
noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
  (region : Set V) (c : V → Fin 3) (v : V)

def outsideNeighbours : Finset V :=
  (G.neighborFinset v).filter fun u => u ∉ region

def cut (a : Fin 3) : Finset V :=
  (outsideNeighbours G region v).filter fun u => c u = a

theorem mem_cut (a : Fin 3) (u : V) :
    u ∈ cut G region c v a ↔ G.Adj v u ∧ u ∉ region ∧ c u = a := by
  simp [cut,outsideNeighbours,and_assoc]

private theorem alternatives : ∀ q : Fin 3, ∃ a b : Fin 3,
    a ≠ q ∧ b ≠ q ∧ a ≠ b ∧ ∀ d : Fin 3, d ≠ q → d = a ∨ d = b := by
  decide +kernel

/-- The target colour and a small common release set are supplied by a
degree bound, independently of any interior extension. -/
theorem supplied_target
    (proper : ∀ x ∉ region, ∀ y ∉ region, G.Adj x y → c x ≠ c y)
    (outside : v ∉ region) (k : ℕ)
    (bound : (outsideNeighbours G region v).card ≤ 2 * k + 1) :
    ∃ a : Fin 3, a ≠ c v ∧ (cut G region c v a).card ≤ k := by
  classical
  obtain ⟨a,b,ha,hb,different,all⟩ := alternatives (c v)
  have disjoint : Disjoint (cut G region c v a) (cut G region c v b) := by
    apply Finset.disjoint_left.mpr
    intro u left right
    exact different (((mem_cut G region c v a u).mp left).2.2.symm.trans
      ((mem_cut G region c v b u).mp right).2.2)
  have cover : cut G region c v a ∪ cut G region c v b =
      outsideNeighbours G region v := by
    ext u
    constructor
    · intro member
      rcases Finset.mem_union.mp member with left | right
      · exact (Finset.mem_filter.mp left).1
      · exact (Finset.mem_filter.mp right).1
    · intro member
      have facts := Finset.mem_filter.mp member
      have edge : G.Adj v u := by simpa using facts.1
      have other := proper u facts.2 v outside edge.symm
      rcases all (c u) other with left | right
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨member,left⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨member,right⟩)
  have total := Finset.card_union_of_disjoint disjoint
  rw [cover] at total
  by_cases small : (cut G region c v a).card ≤ k
  · exact ⟨a,ha,small⟩
  · exact ⟨b,hb,by omega⟩

def field (a : Fin 3) (x : V) : Fin 4 :=
  if x = v then a.castSucc
  else if x ∈ cut G region c v a then 3 else (c x).castSucc

theorem independent
    (proper : ∀ x ∉ region, ∀ y ∉ region, G.Adj x y → c x ≠ c y)
    (a : Fin 3) :
    ∀ x ∈ cut G region c v a, ∀ y ∈ cut G region c v a, ¬ G.Adj x y := by
  intro x hx y hy edge
  have left := (mem_cut G region c v a x).mp hx
  have right := (mem_cut G region c v a y).mp hy
  exact proper x left.2.1 y right.2.1 edge (left.2.2.trans right.2.2.symm)

/-- The operation preserves every edge of the literal exterior. -/
theorem proper
    (source : ∀ x ∉ region, ∀ y ∉ region, G.Adj x y → c x ≠ c y)
    (a : Fin 3) :
    ∀ x ∉ region, ∀ y ∉ region, G.Adj x y →
      field G region c v a x ≠ field G region c v a y := by
  have adjacent (y : V) (hy : y ∉ region) (edge : G.Adj v y) :
      field G region c v a v ≠ field G region c v a y := by
    have different : y ≠ v := edge.ne.symm
    by_cases member : y ∈ cut G region c v a
    · simpa [field,different,member] using BoundaryForcedRelease.lower_ne_fourth a
    · have colour : c y ≠ a := by
        intro same
        exact member ((mem_cut G region c v a y).mpr ⟨edge,hy,same⟩)
      intro eq
      have clean : a.castSucc = (c y).castSucc := by
        simpa [field,different,member] using eq
      exact colour (Fin.ext (congrArg (fun z : Fin 4 => z.val) clean.symm))
  intro x hx y hy edge
  by_cases xv : x = v
  · subst x
    exact adjacent y hy edge
  by_cases yv : y = v
  · subst y
    exact (adjacent x hx edge.symm).symm
  by_cases rx : x ∈ cut G region c v a
  · by_cases ry : y ∈ cut G region c v a
    · exact (independent G region c v source a x rx y ry edge).elim
    · simpa [field,xv,yv,rx,ry] using
        (BoundaryForcedRelease.lower_ne_fourth (c y)).symm
  · by_cases ry : y ∈ cut G region c v a
    · simpa [field,xv,yv,rx,ry] using BoundaryForcedRelease.lower_ne_fourth (c x)
    · simp only [field,ite_eq_right xv,ite_eq_right yv,ite_eq_right rx,ite_eq_right ry]
      exact fun eq => source x hx y hy edge
        (Fin.ext (congrArg (fun z : Fin 4 => z.val) eq))

theorem unchanged (a : Fin 3) {x : V} (different : x ≠ v)
    (kept : x ∉ cut G region c v a) :
    field G region c v a x = (c x).castSucc := by simp [field,different,kept]

end
end FourColor.BoundaryCornerExchange
