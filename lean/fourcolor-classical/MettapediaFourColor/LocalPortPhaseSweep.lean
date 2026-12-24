import MettapediaFourColor.LocalPortPushCut

/-!
# Changing a binary choice on one side of a bridge

For each edge whose ends still agree, delete it and flip the bit
on the entire component through its first endpoint. If this edge
is a bridge, only its own comparison changes. The other bridges
can therefore be repaired in any order.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {W : Type} {G H : SimpleGraph W} {p q : W → Ink} {x y i j : W} {s b t : W → F2}

def flip (H : SimpleGraph W) (x y : W) (s : W → F2) (i : W) :=
  if (H.deleteEdges {s(x, y)}).Reachable x i then s i + 1 else s i

def Step (H : SimpleGraph W) (s t : W → F2) : Prop :=
  ∃ x y, H.Adj x y ∧ s x = s y ∧ H.IsBridge s(x, y) ∧ t = flip H x y s

abbrev Sweep (H : SimpleGraph W) := Relation.ReflTransGen (Step H)

def Valid (H : SimpleGraph W) (s : W → F2) :=
  ∀ ⦃i j⦄, H.Adj i j → s i ≠ s j

theorem flip_at (b : H.IsBridge s(x, y)) (same : s x = s y) :
    flip H x y s x ≠ flip H x y s y := by
  rw [flip,flip,ite_eq_left Reachable.rfl,ite_eq_right (isBridge_iff.mp b),same]
  exact (show ∀ z : F2, z+1 ≠ z by decide +kernel) _

theorem off (e : H.Adj i j) (ne : s(i, j) ≠ s(x, y)) :
    flip H x y s i = flip H x y s j ↔ s i = s j := by
  have adj : (H.deleteEdges {s(x, y)}).Adj i j :=
    deleteEdges_adj.mpr ⟨e,ne⟩
  have r : (H.deleteEdges {s(x, y)}).Reachable x i ↔
      (H.deleteEdges {s(x, y)}).Reachable x j :=
    ⟨fun h => h.trans adj.reachable,fun h => h.trans adj.symm.reachable⟩
  unfold flip
  rw [r]
  split <;> simp

theorem preserves (h : Step H s t) (e : H.Adj i j) (eq : t i = t j) : s i = s j := by
  obtain ⟨x,y,_,same,_,rfl⟩ := h
  by_cases ne : s(i, j) = s(x, y)
  · rcases Sym2.eq_iff.mp ne with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    exacts [same,same.symm]
  exact (off e ne).mp eq

theorem intact (h : Sweep H s t) (e : H.Adj i j) (ne : s i ≠ s j) : t i ≠ t j := by
  induction h with
  | refl => exact ne
  | tail _ a ih => exact fun m => ih (preserves a e m)

variable [Fintype W]

def bad (H : SimpleGraph W) (s : W → F2) :=
  (Finset.univ : Finset (W × W)).filter fun e => H.Adj e.1 e.2 ∧ s e.1 = s e.2

theorem decrease (h : Step H s t) : (bad H t).card < (bad H s).card := by
  apply Finset.card_lt_card
  constructor
  · intro z hz
    obtain ⟨m,e,r⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨m,e,preserves h e r⟩
  intro sub
  obtain ⟨x,y,e,same,b,rfl⟩ := h
  exact flip_at b same (Finset.mem_filter.mp
    (sub (show (x,y) ∈ bad H s from Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,e,same⟩))).2.2

omit [Fintype W] in
theorem sweep [Finite W] (s : W → F2)
    (ready : ∀ ⦃i j⦄, H.Adj i j → s i = s j → H.IsBridge s(i, j)) :
    ∃ t, Sweep H s t ∧ Valid H t := by
  by_cases ok : Valid H s
  · exact ⟨s,.refl,ok⟩
  unfold Valid at ok
  push Not at ok
  obtain ⟨i,j,e,same⟩ := ok
  have step : Step H s (flip H i j s) := ⟨i,j,e,same,ready e same,rfl⟩
  have dec := @decrease W H s (flip H i j s) (Fintype.ofFinite W) step
  obtain ⟨u,h,k⟩ := sweep (flip H i j s)
    (fun _ _ a eq => ready a (preserves step a eq))
  exact ⟨u,.head step h,k⟩
termination_by letI := Fintype.ofFinite W; (bad H s).card
decreasing_by exact dec

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase
