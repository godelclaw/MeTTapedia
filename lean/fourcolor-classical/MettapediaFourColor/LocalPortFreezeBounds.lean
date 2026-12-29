import MettapediaFourColor.LocalPortFreezeSharp

/-!
# Spherical single-defect inputs with unbounded optimal move size
-/
namespace FourColor.Augment.Local.Port.Vertex.Freeze
open SimpleGraph Relation Equiv Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Circle
variable {I : Type} [Fintype I] [DecidableEq I] {c : Circle I} {h : ℕ}
open Node
local notation "V" => Node c h

open SimpleGraphDartRotation Equiv.Perm

/-- Only one edge is missing. In the full graph every legal
destination separates its two ends. -/
theorem one_removed {i : I} (d : c.marked = {i}) (m : i ∈ c.marked)
    (u v : V) :
    (c.opened h).Adj u v ↔ (c.mesh h).Adj u v ∧
      ¬((u = centre false i m ∧ v = centre true i m) ∨
        (u = centre true i m ∧ v = centre false i m)) := by
  constructor
  · intro t
    refine ⟨t.1,?_⟩
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> exact t.2.elim id id
  rintro ⟨e,n⟩
  refine ⟨e,?_⟩
  cases u <;> cases v <;> try exact .inl trivial
  all_goals try exact .inr trivial
  rename_i a j p b k q
  rw [d,Finset.mem_singleton] at p q
  subst j k
  cases a <;> cases b <;> simp_all

structure Challenge {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (D : Data G) (H : SimpleGraph W) (x y : W) (p : W → Ink) (k : ℕ) :
    Prop where
  spherical : SphericalSixStarSupply.Sphere G D
  at_least : ∀ z, 5 ≤ G.degree z
  contact : G.Adj x y
  first : G.degree x = 5
  second : G.degree y = 5
  omitted : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ ¬((u = x ∧ v = y) ∨ (u = y ∧ v = x))
  legal : Proper H p
  conflict : p x = p y
  reach : ∃ q, Proper G q ∧ Pick H (k + 2) p q
  split : ∃ r q, Proper G q ∧ Pick H (k + 1) p r ∧ Pick H 1 r q
  nearest : ∀ n, (∃ q, Proper G q ∧ Budget H n p q) ↔ k + 2 ≤ n
  peak : ∀ n, (∃ q, Proper G q ∧ ReflTransGen (Budget H n) p q) ↔ k + 1 ≤ n
  kempe : ∀ n, (∃ q, Proper G q ∧ ReflTransGen (Pick H n) p q) ↔ k + 1 ≤ n

theorem challenge {i : I} (single : c.marked = {i}) (m : i ∈ c.marked) (high : 0 < h)
    (wide : 3 ≤ Fintype.card I) :
    Challenge (c.mesh h) (c.drawing h) (c.opened h)
      (centre false i m) (centre true i m) (c.initial.paint h) h := by
  have width : c.Pinned h := .inr ⟨c.turn false i,by simp [single]⟩
  have t := threshold (c := c) ⟨i,m⟩ width
  refine ⟨c.sphere h,min_five high wide,pair _ _ _,?_,?_,one_removed single m,
    c.initial.prepared h,rfl,single_left single _,single_right single _,
    distance single width,fun n => (t n).1,fun n => (t n).2⟩
  · convert pentagon (h := h) false i m using 2
  convert pentagon (h := h) true i m using 2

def exampleCycle (k : ℕ) (marks : Finset (Fin (k + 4))) : Circle (Fin (k + 4)) where
  spin := finRotate (k + 4)
  root := 0
  different := by intro i; simp
  connected := fun i j => isCycle_finRotate.sameCycle (by simp) (by simp)
  marked := marks

def specimen := exampleCycle 0 {0}

theorem unbounded (k : ℕ) (positive : 0 < k) :
    let a := specimen
    Fintype.card (Node a k) = 16 * (k + 1) + 4 ∧
    ∃ x y, Challenge (a.mesh k) (a.drawing k) (a.opened k) x y (a.initial.paint k) k := by
  dsimp only
  constructor
  · rw [size]
    simp only [specimen,exampleCycle,Finset.card_singleton,Fintype.card_fin]
    ring
  exact ⟨_,_,challenge (c := specimen) (i := 0) rfl (Finset.mem_singleton_self _)
    positive (by decide)⟩

end Circle

end
end FourColor.Augment.Local.Port.Vertex.Freeze
