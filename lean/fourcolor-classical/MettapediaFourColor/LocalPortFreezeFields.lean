import MettapediaFourColor.LocalPortFreezeSkin

/-!
# Exact joint completion condition on the array of sectors
-/
namespace FourColor.Augment.Local.Port.Vertex.Freeze
open SimpleGraph Relation Equiv Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Circle
variable {I : Type} [Fintype I] [DecidableEq I] {c : Circle I} {h : ℕ}
open Node
local notation "V" => Node c h

namespace Plan
variable (a : Plan c)

theorem incident {v : Node c h} (s : Bool) (i : I) (m : i ∈ c.marked)
    (e : (c.mesh h).Adj (centre s i m) v) (same : a.paint h (centre s i m) = a.paint h v) :
    v = centre (!s) i m ∧ a.swap false i = a.lift i := by
  obtain ⟨l,r,t⟩ := a.neighbours (h := h) s i
  simp only [adj,star,List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact (l same).elim
  · exact (r same).elim
  · refine ⟨rfl,?_⟩
    have d : ∀ s b f : Bool, endInk (if s then f else b) =
        endInk (if !s then f else b) → b = f := by decide +kernel
    exact d s _ _ same
  · exact (t same).elim
  exact (r same).elim

theorem bad {u v : Node c h} (e : (c.mesh h).Adj u v) (same : a.paint h u = a.paint h v) :
    ∃ s i, ∃ m : i ∈ c.marked, u = centre s i m ∧ v = centre (!s) i m ∧
      a.swap false i = a.lift i := by
  have middle (j : V) (x : exposed j) (d : (c.mesh h).Adj u j)
      (z : a.paint h u = a.paint h j) : False := by
    cases u with
    | pole s =>
      obtain ⟨w,rfl⟩ := (cap_mem s _).mp d
      exact a.to_pole s w z.symm
    | ring s l w => exact a.on_row s l w d x z
    | centre s i m =>
      have f := (a.incident s i m d z).1
      subst j
      exact x
  cases v with
  | pole s => exact (middle (pole s) trivial e same).elim
  | ring s j i => exact (middle (ring s j i) trivial e same).elim
  | centre s i m =>
    obtain ⟨rfl,w⟩ := a.incident s i m e.symm same.symm
    exact ⟨!s,i,m,rfl,by rw [Bool.not_not],w⟩

theorem prepared (h : ℕ) : Proper (c.opened h) (a.paint h) := by
  intro u v e same
  obtain ⟨s,i,m,rfl,rfl,_⟩ := a.bad e.1 same
  exact e.2.elim id id

theorem closed (h : ℕ) :
    Proper (c.mesh h) (a.paint h) ↔ ∀ i ∈ c.marked, a.swap false i ≠ a.lift i := by
  constructor
  · intro ok i m e
    apply ok (pair false i m)
    change endInk (a.swap false i) = endInk (a.lift i)
    rw [e]
  intro good u v e same
  obtain ⟨s,i,m,_,_,d⟩ := a.bad e same
  exact good i m d

end Plan

def initial (c : Circle I) : Plan c where
  swap _ _ := false
  lift _ := false
  selected := by simp
  ready := by simp

/-- Each marked sector may choose its own side, even when sectors
share vertices. -/
def chooseSide (c : Circle I) (f : I → Bool) : Plan c where
  swap s i := decide (i ∈ c.marked ∧ f i = s)
  lift i := decide (i ∈ c.marked ∧ f i = true)
  selected := by simp; grind
  ready := by simp

theorem paint_all (c : Circle I) (h : ℕ) (f : I → Bool) :
    Proper (c.mesh h) ((c.chooseSide f).paint h) := by
  rw [Plan.closed]
  intro i e
  cases a : f i <;> simp [chooseSide,e,a]

theorem start_bad {u v : V} (e : (c.mesh h).Adj u v) :
    c.initial.paint h u = c.initial.paint h v ↔
      ∃ s i, ∃ m : i ∈ c.marked, u = centre s i m ∧ v = centre (!s) i m := by
  constructor
  · intro same
    obtain ⟨s,i,m,f,g,_⟩ := c.initial.bad e same
    exact ⟨s,i,m,f,g⟩
  rintro ⟨s,i,m,rfl,rfl⟩
  cases s <;> rfl

end Circle

end
end FourColor.Augment.Local.Port.Vertex.Freeze
