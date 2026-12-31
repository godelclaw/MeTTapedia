import MettapediaFourColor.LocalPortConfluenceTree

/-!
# A branching transfer orders pentagons
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling.Confluence
open SimpleGraph Mettapedia.GraphTheory.FourColor Moment
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096


variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {S : W → Prop} {P : (W → Ink) → Prop}

/-- At least one additional input besides the edge at x. -/
def Feeds (R : Data G) (x y : W) :=
  ∃ (S : W → Prop) (u v : W) (l r : List (W × W)),
    Tree R S (y,v) (l ++ (x,u) :: r) ∧ l ++ r ≠ []

theorem sector_feeds (tri : Triangular R) {h : W} {b : Fin 7 → W} (rim : RimAt R h b)
    (dx : G.degree (b 0) = 5) (dy : G.degree (b 1) = 6)
    (dm : G.degree (b 2) = 6) (dz : G.degree (b 3) = 5) :
    Feeds R (b 0) (b 5) ∧ Feeds R (b 3) (b 5) := by
  have t : Tree R (inner (centres h b)) (b 5,h) [(b 0,h),(b 1,b 2),(b 3,h)] :=
    .turn (.join rim dx dy dm dz (fun _ m => m)
      (.turn (.leaf (rim.spoke 0).symm)) (.leaf (rim.edge tri 1))
      (.turn (.leaf (rim.spoke 3).symm)))
  exact ⟨⟨_,h,h,[],[(b 1,b 2),(b 3,h)],t,by simp⟩,
    ⟨_,h,h,[(b 0,h),(b 1,b 2)],[],t,by simp⟩⟩

variable [Fintype W] [DecidableEq W]

theorem Tree.more {e a : W × W} {l r : List (W × W)} (t : Tree R S e (l ++ a :: r))
    (same : Triple.Blocked R S P) (bal : Balanced R S P)
    (pos : ∀ ⦃x y⦄, G.Adj x y → 0 < Moment.count P G x y) (extra : l ++ r ≠ []) :
    G.Adj a.1 a.2 ∧ atEdge P G a < atEdge P G e := by
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ extra
  have hadj : G.Adj v.1 v.2 := t.adj v (by
    simp only [List.mem_append,List.mem_cons] at hv ⊢
    exact hv.imp_right Or.inr)
  have pay : 0 < atEdge P G v := pos hadj
  have grow := sum_pos hv pay
  have eq := t.sum same bal
  rw [List.map_append,List.map_cons,List.sum_append,List.sum_cons] at eq
  rw [List.map_append,List.sum_append] at grow
  exact ⟨t.adj a (by simp),by omega⟩

omit [Fintype W] [DecidableEq W] in
theorem Tree.root_adj {e : W × W} {l} (t : Tree R S e l) : G.Adj e.1 e.2 := by
  induction t with
  | leaf a => exact a
  | turn _ ih => exact ih.symm
  | swing _ _ _ a _ _ => exact a
  | join rim _ _ _ _ _ _ _ _ _ _ _ => exact rim.spoke 5

end FourColor.Augment.Local.Port.Dual.Rolling.Confluence
