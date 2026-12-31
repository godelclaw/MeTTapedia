import MettapediaFourColor.LocalPortTripleAtlas
import MettapediaFourColor.LocalPortConfluenceReal
import MettapediaFourColor.LocalPortConfluenceAssemble

/-!
# Adding openings through networks of overlapping disks
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling.Confluence
open SimpleGraph Mettapedia.GraphTheory.FourColor Moment
open SimpleGraphDartRotation ExceptionalCoreOrientation
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096


variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {S : W → Prop} {P : (W → Ink) → Prop}

/-- Ordered leaves distinguish two uses of the same edge. S is
one set containing all vertices restored in the construction. -/
inductive Tree (R : Data G) (S : W → Prop) : W × W → List (W × W) → Prop where
  | leaf {x y : W} : G.Adj x y → Tree R S (x,y) [(x,y)]
  | turn {x y : W} {l} : Tree R S (x,y) l → Tree R S (y,x) l
  | swing {x y t : W} {l} : S x → G.degree x = 5 → G.Adj x y → G.Adj x t →
      Tree R S (x,y) l → Tree R S (x,t) l
  | join {h : W} {b : Fin 7 → W} {l m n} :
      RimAt R h b → G.degree (b 0) = 5 → G.degree (b 1) = 6 →
      G.degree (b 2) = 6 → G.degree (b 3) = 5 →
      (∀ ⦃v⦄, inner (centres h b) v → S v) →
      Tree R S (h,b 0) l → Tree R S (b 1,b 2) m → Tree R S (h,b 3) n →
      Tree R S (h,b 5) (l ++ m ++ n)

variable [Fintype W] [DecidableEq W]

noncomputable def atEdge (P : (W → Ink) → Prop) (G : SimpleGraph W) (e : W × W) :=
  Moment.count P G e.1 e.2

/-- All sectors are read in the very same exterior class. -/
def Balanced (R : Data G) (S : W → Prop) (P : (W → Ink) → Prop) :=
  ∀ ⦃h : W⦄ ⦃b : Fin 7 → W⦄, RimAt R h b → G.degree (b 0) = 5 → G.degree (b 1) = 6 →
    G.degree (b 2) = 6 → G.degree (b 3) = 5 → (∀ ⦃v⦄, inner (centres h b) v → S v) →
    Moment.count P G h (b 5) = Moment.count P G h (b 0) + Moment.count P G (b 1) (b 2) +
      Moment.count P G h (b 3)

theorem Tree.sum {e : W × W} {l : List (W × W)} (t : Tree R S e l)
    (same : Triple.Blocked R S P) (bal : Balanced R S P) :
    atEdge P G e = (l.map (atEdge P G)).sum := by
  induction t with
  | leaf _ => simp
  | @turn x y _ _ ih => exact (Moment.symmetric P G y x).trans ih
  | swing sx deg a b _ ih => exact (same.pentagon sx deg b a).trans ih
  | join rim dx dy dm dz cover _ _ _ a b c =>
    rw [List.map_append,List.map_append,List.sum_append,List.sum_append,←a,←b,←c]
    exact bal rim dx dy dm dz cover

omit [Fintype W] [DecidableEq W] in
theorem Tree.adj {e : W × W} {l : List (W × W)} (t : Tree R S e l)
    (v : W × W) (mem : v ∈ l) : G.Adj v.1 v.2 := by
  induction t with
  | leaf a => rw [List.mem_singleton] at mem; exact mem.symm ▸ a
  | turn _ ih => exact ih mem
  | swing _ _ _ _ _ ih => exact ih mem
  | join _ _ _ _ _ _ _ _ _ a b c =>
    simp only [List.mem_append] at mem
    exact mem.elim (fun h => h.elim a b) c

theorem sum_nonneg (P : (W → Ink) → Prop) (G : SimpleGraph W) (l : List (W × W)) :
    0 ≤ (l.map (atEdge P G)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => exact add_nonneg Moment.nonneg ih

omit [G.LocallyFinite] in
theorem sum_pos {l : List (W × W)} {a : W × W} (m : a ∈ l) (h : 0 < atEdge P G a) :
    0 < (l.map (atEdge P G)).sum := by
  obtain ⟨u,v,rfl⟩ := List.append_of_mem m
  rw [List.map_append,List.map_cons,List.sum_append,List.sum_cons]
  exact add_pos_of_nonneg_of_pos (sum_nonneg _ _ _) (add_pos_of_pos_of_nonneg h (sum_nonneg _ _ _))

/-- The extra input can be anywhere among the leaves, even on a
second copy of the output edge. No positivity on the loop is assumed. -/
theorem Tree.no_extra {e a : W × W} {l r : List (W × W)}
    (t : Tree R S e (l ++ e :: r))
    (same : Triple.Blocked R S P) (bal : Balanced R S P)
    (ha : a ∈ l ++ r) : ¬ 0 < atEdge P G a := by
  intro h
  have eq := t.sum same bal
  have grow := sum_pos ha h
  rw [List.map_append,List.map_cons,List.sum_append,List.sum_cons] at eq
  rw [List.map_append,List.sum_append] at grow
  omega

end FourColor.Augment.Local.Port.Dual.Rolling.Confluence
