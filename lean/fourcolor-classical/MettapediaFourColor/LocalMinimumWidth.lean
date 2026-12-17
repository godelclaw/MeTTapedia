import MettapediaFourColor.LocalTurnover
import MettapediaFourColor.LocalStitch

/-!
# When the original matching has to survive a whole history

A strict move of width two or a non-worsening move of width one
can only add edges. A unit ball of a connected triangle-free graph
is a star, so a change in it can touch at most two matching edges.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G M N : SimpleGraph V} {k : ℕ}

private def pool [Fintype V] (M : SimpleGraph V) := M.edgeFinset
private theorem width_mem [Fintype V] {i j : V} : s(i,j) ∈ pool M ↔ M.Adj i j := mem_edgeFinset

theorem edit_count [Fintype V] : Edits k M N ↔ size (M \ N) + size (N \ M) ≤ k := by
  let E := pool (M \ N) ∪ pool (N \ M)
  have read (x y : V) : s(x,y) ∈ E ↔ Change M N x y := by
    simp only [E,Finset.mem_union,width_mem,sdiff_adj,Change]
  have sep : Disjoint (pool (M \ N)) (pool (N \ M)) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨x,y⟩ a b
    exact (width_mem.mp a).2 (width_mem.mp b).1
  have card : E.card = size (M \ N) + size (N \ M) := Finset.card_union_of_disjoint sep
  rw [← card]
  constructor
  · rintro ⟨F,u,v⟩
    refine le_trans (Finset.card_le_card ?_) u
    rintro ⟨x,y⟩ a
    exact v _ _ ((read x y).mp a)
  exact fun h => ⟨E,h,fun _ _ => (read _ _).mpr⟩

theorem change_size [Fintype V] (a b : Actual G) (l : Leg (Width k) a b)
    (gain : value b ≤ value a)
    (bound : k ≤ 1 ∨ (k ≤ 2 ∧ value b < value a)) : a.val.1 ≤ b.val.1 := by
  have n := count (G := G) (M := a.val.1) ⟨a.property.sub,a.property.unique⟩
  have m := count (G := G) (M := b.val.1) ⟨b.property.sub,b.property.unique⟩
  have d := delta a.val.1 b.val.1
  have q := edit_count.mp l
  intro i j e
  by_contra no
  have t : 0 < size (a.val.1 \ b.val.1) :=
    Finset.card_pos.mpr ⟨s(i,j),width_mem.mpr ⟨e,no⟩⟩
  unfold value at *
  omega

variable {a b : Actual G}

theorem Leg.star [Fintype V] [DecidableRel G.Adj] (g : Geometry G) (l : Leg (Radius G 1) a b) :
    Leg (Width 2) a b := by
  obtain ⟨E,⟨c,h⟩,s⟩ := l
  have hit (x y : V) (e : G.Adj x y) (m : s(x,y) ∈ E) : c = x ∨ c = y := by
    obtain ⟨i,j⟩ := h x y m
    by_cases u : c = x
    · exact .inl u
    by_cases v : c = y
    · exact .inr v
    have d := mt g.conn.dist_eq_zero_iff.mp u
    have t := mt g.conn.dist_eq_zero_iff.mp v
    have cx : G.Adj c x := dist_eq_one_iff_adj.mp (by omega)
    have cy : G.Adj c y := dist_eq_one_iff_adj.mp (by omega)
    exact (g.triangle cx e cy.symm).elim
  have one (t : Actual G) : ∃ z, ∀ x y, t.val.1.Adj x y → s(x,y) ∈ E → s(x,y) = s(c,z) := by
    by_cases b : Free t.val.1 c
    · refine ⟨c,fun x y e m => ?_⟩
      rcases hit x y (t.property.sub e) m with rfl|rfl
      · exact (b _ e).elim
      · exact (b _ e.symm).elim
    obtain ⟨z,f⟩ := not_forall_not.mp b
    refine ⟨z,fun x y e m => ?_⟩
    rcases hit x y (t.property.sub e) m with rfl|rfl
    · rw [t.property.unique e f]
    · rw [t.property.unique e.symm f,Sym2.eq_swap]
  obtain ⟨u,i⟩ := one a
  obtain ⟨v,j⟩ := one b
  refine ⟨{s(c,u),s(c,v)},(Finset.card_insert_le _ _).trans (by simp),?_⟩
  intro x y r
  simp only [Finset.mem_insert,Finset.mem_singleton]
  exact r.imp (fun t => i _ _ t.1 (s _ _ r)) fun t => j _ _ t.1 (s _ _ r)

variable [Fintype V]

theorem StrictPath.keep (l : StrictPath (Width 2) a b) : a.val.1 ≤ b.val.1 := by
  induction l with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans (change_size _ _ h.1 h.2.le (.inr ⟨le_rfl,h.2⟩))

theorem StrictPath.star [DecidableRel G.Adj] (g : Geometry G) (l : StrictPath (Radius G 1) a b) :
    StrictPath (Width 2) a b := by
  induction l with
  | refl => exact .refl
  | tail _ h ih => exact .tail ih ⟨Leg.star g h.1,h.2⟩

theorem NeutralPath.keep (l : NeutralPath (Width 1) a b) : a.val.1 ≤ b.val.1 := by
  induction l with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans (change_size _ _ h.1 h.2 (.inl le_rfl))

end
end FourColor.Augment.Local
