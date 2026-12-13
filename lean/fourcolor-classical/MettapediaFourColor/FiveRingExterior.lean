import MettapediaFourColor.FiveRingThreshold

/-!
# Replacing an attached annulus without changing any exterior colour

Two labelled five-rings in a common exterior are joined by n interior
rows, hence n + 1 bands. Both ends are read from the same exterior
colouring. The exterior can contain further paths between the rings.
-/
namespace FourColor.FiveRingReturn
open FiveCylinder FiveBandPalette

structure Ports (E : Type*) where
  left : Column ↪ E
  right : Column ↪ E
  apart : ∀ i j, left i ≠ right j

namespace Ports
variable {E : Type*} (p : Ports E) (G : SimpleGraph E)

abbrev Vertex (E : Type*) (n : ℕ) := E ⊕ Fin n × Column

def site {n : ℕ} (r : Fin (n + 2)) (i : Column) : Vertex E n :=
  if _h : r.val = 0 then .inl (p.left i)
  else if _h : r.val = n + 1 then .inl (p.right i)
  else .inr (⟨r.val-1,by omega⟩,i)

variable {n : ℕ}

private theorem separate {r s : Fin (n + 2)} {i j : Column}
    (eq : p.site r i = p.site s j) : r = s ∧ i = j := by
  unfold site at eq
  split_ifs at eq <;> simp only [Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,
    p.left.injective.eq_iff,p.right.injective.eq_iff,Fin.ext_iff] at eq
  all_goals first | contradiction | exact absurd eq (p.apart _ _) |
    exact absurd eq.symm (p.apart _ _) | constructor <;> apply Fin.ext <;> omega

inductive Edge (n : ℕ) : Vertex E n → Vertex E n → Prop where
  | outside (x y : E) (adj : G.Adj x y) : Edge n (.inl x) (.inl y)
  | around (r : Fin (n + 2)) (i : Column) : Edge n (p.site r i) (p.site r (i+1))
  | across (r : Fin (n + 1)) (i j : Column) (offset : j = i ∨ j = i+1) :
      Edge n (p.site r.succ i) (p.site r.castSucc j)

def graph (n : ℕ) : SimpleGraph (Vertex E n) := SimpleGraph.fromRel (p.Edge G n)

private theorem adjacent {x y : Vertex E n} (e : p.Edge G n x y) :
    (p.graph G n).Adj x y := by
  refine ⟨?_,Or.inl e⟩
  cases e with
  | outside _ _ h => exact fun eq => h.ne (Sum.inl.inj eq)
  | around _ i =>
    exact fun eq => (by decide : ∀ j : Column, j ≠ j+1) i (p.separate eq).2
  | across r _ _ _ =>
    intro eq
    have := congrArg Fin.val (p.separate eq).1
    simp at this

def Extends (n : ℕ) (c : G.Coloring Colour) : Prop :=
  ∃ C : (p.graph G n).Coloring Colour, ∀ x : E, C (.inl x) = c x

private def fill (c : E → Colour) (f : Fin (n + 2) → Word) : Vertex E n → Colour
  | .inl x => c x
  | .inr (r,i) => f r.succ.castSucc i

private theorem read_fill {c : E → Colour} {f : Fin (n + 2) → Word}
    (l : f 0 = c ∘ p.left) (r : f (Fin.last (n + 1)) = c ∘ p.right)
    (j : Fin (n + 2)) (i : Column) : fill c f (p.site j i) = f j i := by
  unfold site
  split
  · have eq : j = 0 := Fin.ext (by assumption)
    rw [eq,l]; rfl
  · split
    · have eq : j = Fin.last (n + 1) := Fin.ext (by assumption)
      rw [eq,r]; rfl
    · simp only [fill]
      congr 2
      apply Fin.ext
      simp only [Fin.val_castSucc,Fin.val_succ]
      omega

theorem readback (c : G.Coloring Colour) :
    p.Extends G n c ↔ Run (n + 1) (c ∘ p.left) (c ∘ p.right) := by
  rw [row_chain]
  constructor
  · rintro ⟨C,agree⟩
    let f : Fin (n + 2) → Word := fun r i => C (p.site r i)
    have around : ∀ r, rim (f r) :=
      fun r i => C.valid (p.adjacent G (.around r i))
    refine ⟨f,?_,?_,around,fun r => ⟨around _,around _,fun i => ⟨?_,?_⟩⟩⟩
    · funext i; simp [f,site,agree]
    · funext i; simp [f,site,agree]
    · exact C.valid (p.adjacent G (.across r i i (Or.inl rfl)))
    · exact C.valid (p.adjacent G (.across r i (i+1) (Or.inr rfl)))
  · rintro ⟨f,l,r,rings,bands⟩
    have ok : ∀ {x y : Vertex E n}, p.Edge G n x y → fill c f x ≠ fill c f y := by
      intro x y edge
      cases edge with
      | outside _ _ h => exact c.valid h
      | around j i =>
        rw [p.read_fill l r,p.read_fill l r]
        exact rings j i
      | across j i k offset =>
        rw [p.read_fill l r,p.read_fill l r]
        rcases offset with rfl | rfl
        · exact ((bands j).2.2 _).1
        · exact ((bands j).2.2 _).2
    refine ⟨.mk (fill c f) ?_,fun _ => rfl⟩
    rintro x y ⟨_,e|e⟩
    · exact ok e
    · exact (ok e).symm

theorem interface (c : G.Coloring Colour) (size : 6 ≤ n) :
    p.Extends G n c ↔ rim (c ∘ p.left) ∧ rim (c ∘ p.right) ∧
      ∃ k, Mark k (c ∘ p.left) ∧ Mark k (c ∘ p.right) := by
  rw [readback,classify (by omega)]

theorem replace {m : ℕ} (c : G.Coloring Colour) (hn : 6 ≤ n) (hm : 6 ≤ m) :
    p.Extends G n c ↔ p.Extends G m c := by rw [interface _ _ _ hn,interface _ _ _ hm]

/-- Every colouring of the shorter graph lifts with the same exterior. -/
theorem lift (C : (p.graph G 6).Coloring Colour) (size : 6 ≤ n) :
    ∃ D : (p.graph G n).Coloring Colour, ∀ x : E, D (.inl x) = C (.inl x) := by
  let c : G.Coloring Colour :=
    .mk (fun x => C (.inl x)) (fun {x y} h => C.valid (p.adjacent G (.outside x y h)))
  exact (p.replace G c size le_rfl).mpr ⟨C,fun _ => rfl⟩

theorem descent [Fintype E] (size : 6 < n) :
    Fintype.card (Vertex E 6) + 5*(n-6) = Fintype.card (Vertex E n) ∧
    Fintype.card (Vertex E 6) < Fintype.card (Vertex E n) := by
  simp only [Vertex,Column,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  omega

end Ports
end FourColor.FiveRingReturn
