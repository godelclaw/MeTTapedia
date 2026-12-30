import MettapediaFourColor.HexTurnAllCharts

/-!
# The pair of opposite contacts belonging to a marked vertex
-/
namespace FourColor.HexTurn
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {V : Type} {G : SimpleGraph V} {D : V → Prop}
  {x y z a b c i j k : V} {l : V → F2}

def group (G : SimpleGraph V) (D : V → Prop) (x : V) : Set V :=
  {u | u = x ∨ G.Adj x u ∧ D u}

theorem Tile.group (h : Tile G D x y z a b c i j k) :
    HexTurn.group G D x = {x,y,z} := by
  ext u
  change u = x ∨ G.Adj x u ∧ D u ↔ u = x ∨ u = y ∨ u = z
  rw [h.first.rim]
  have dy := h.second.inside
  have dz := h.third.inside
  have na := h.first.one
  have nj := h.first.north
  have nk := h.first.south
  grind

theorem Tile.together (h : Tile G D x y z a b c i j k) :
    HexTurn.group G D y = HexTurn.group G D x := by
  rw [h.group,h.next.group]
  ext w
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  tauto

theorem Tile.single_eq (h : Tile G D x y z a b c i j k)
    {w : V} (out : ¬ D w) (adj : G.Adj x w) (one : tick G D x w = 1) :
    w = a := by
  rcases (h.first.rim w).mp adj with rfl|rfl|e|rfl|rfl
  · exact (out h.second.inside).elim
  · exact (out h.third.inside).elim
  · exact e
  · exact (zero_ne_one (α := F2) (h.edges.2.1.symm.trans one)).elim
  exact (zero_ne_one (α := F2) (h.edges.2.2.symm.trans one)).elim

theorem Tile.contacts (h : Tile G D x y z a b c i j k)
    (link : ∀ w, D w → Link G w)
    {u v d e f r s t : V} (other : Tile G D x u v d e f r s t) :
    d = a ∧ r = i := by
  refine ⟨h.single_eq other.first.one other.first.adj.2.2.1 other.first.single,?_⟩
  have touch (w : V) (wm : w ∈ HexTurn.group G D x) (ne : x ≠ w) : G.Adj w r := by
    rw [other.group] at wm
    rcases (show w = x ∨ w = u ∨ w = v from wm) with e|e|e
    · exact (ne e.symm).elim
    · exact e.symm ▸ other.second.adj.2.2.2.2
    exact e.symm ▸ other.third.adj.2.2.2.1
  have yr := touch y (.inr ⟨h.first.adj.1,h.second.inside⟩) h.first.adj.1.ne
  have zr := touch z (.inr ⟨h.first.adj.2.1,h.third.inside⟩) h.first.adj.2.1.ne
  have ne : x ≠ i := fun e => h.second.south (e ▸ h.first.inside)
  exact ((link y h.second.inside).two h.second.adj.1 h.first.adj.1.symm
    h.third.adj.1 h.second.adj.2.2.2.2 h.third.adj.2.2.2.1 ne yr zr).resolve_left
    (fun e => other.second.south (e.symm ▸ h.first.inside))

/-- The two remaining neighbours of the private edge are forced. -/
theorem Tile.flanks (h : Tile G D x y z a b c i j k) (link : Link G x) :
    G.Adj a j ∧ G.Adj a k ∧ j ≠ k := by
  have only (w : V) (xw : G.Adj x w) (aw : G.Adj a w) : w = j ∨ w = k := by
    rcases (h.first.rim w).mp xw with rfl|rfl|rfl|e
    · exact (h.first.free aw.symm).elim
    · exact (h.first.far aw.symm).elim
    · exact (aw.ne rfl).elim
    exact e
  obtain ⟨u,v,ne,p⟩ := link h.first.adj.2.2.1
  obtain ⟨xu,au⟩ := (p u).mpr (.inl rfl)
  obtain ⟨xv,av⟩ := (p v).mpr (.inr rfl)
  have := only u xu au
  have := only v xv av
  grind

theorem Tile.exterior (h : Tile G D x y z a b c i j k)
    {p q : V} (xp : G.Adj x p) (xq : G.Adj x q)
    (np : ¬ D p) (nq : ¬ D q) (pq : G.Adj p q) :
    (p = a ∧ (q = j ∨ q = k)) ∨ (q = a ∧ (p = j ∨ p = k)) := by
  have opts (w) (d : ¬ D w) (e : G.Adj x w) : w = a ∨ w = j ∨ w = k :=
    ((h.first.rim w).mp e).resolve_left (fun eq => d (eq.symm ▸ h.second.inside))
      |>.resolve_left (fun eq => d (eq.symm ▸ h.third.inside))
  have := opts p np xp
  have := opts q nq xq
  have := h.first.apart
  have := pq.ne
  have := pq.symm
  grind

end
end FourColor.HexTurn
