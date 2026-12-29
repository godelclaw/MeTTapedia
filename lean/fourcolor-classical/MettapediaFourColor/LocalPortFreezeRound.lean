import MettapediaFourColor.LocalPortFreezeReach

/-!
# In a fully marked belt the first ring is an entire Kempe component
-/
namespace FourColor.Augment.Local.Port.Vertex.Freeze
open SimpleGraph Relation Equiv Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Circle
variable {I : Type} [Fintype I] [DecidableEq I] {c : Circle I} {h : ℕ}
open Node
local notation "V" => Node c h

def rim (x : V) := ∃ v, x = ring false 0 v
def line : Ink := (0,1)

omit [Fintype I] [DecidableEq I] in
theorem switch_rim (v : I × Bool) :
    c.initial.paint h (ring false 0 v) + c.initial.paint h (ring false 0 (c.roll false v)) =
      line := by
  rw [stripe,along_next]
  exact (show ∀ b : Bool, shade false false b false + shade false false (!b) false = line by
    decide +kernel) _

theorem reaches_rim (v w : I × Bool) :
    (chains (c.opened h) (c.initial.paint h) line).Reachable
      (ring false 0 v) (ring false 0 w) := by
  induction advance (c.one false v w) with
  | refl => exact .rfl
  | @tail a b _ e ih =>
    change c.roll false a = b at e
    subst b
    apply ih.trans
    exact Adj.reachable ⟨⟨horizontal _ _ _,.inl trivial⟩,switch_rim a⟩

omit [Fintype I] [DecidableEq I] in
theorem stays_out {v : I × Bool} {x : V} (e : x ∈ c.outward false 0 v) :
    c.initial.paint h x ≠ 0 ∧ c.initial.paint h x ≠ line := by
  unfold outward at e
  split at e
  · rw [List.mem_cons,List.mem_singleton] at e
    have d : ∀ b, shade false true b false ≠ 0 ∧ shade false true b false ≠ line := by
      decide +kernel
    rcases e with rfl|rfl <;> exact d _
  next le =>
    rw [List.mem_singleton] at e
    subst x
    have q : h = 0 := by simp at le; omega
    subst h
    change ((1,0) : Ink) ≠ 0 ∧ ((1,0) : Ink) ≠ line
    decide +kernel

omit [Fintype I] in
theorem stays_in (all : ∀ i, i ∈ c.marked) {v : I × Bool} {x : V}
    (e : x ∈ c.inner h false v) :
    c.initial.paint h x ≠ 0 ∧ c.initial.paint h x ≠ line := by
  rcases v with ⟨i,_|_⟩
  · simp only [inner,fromLeft,toRight,dite_eq_left (all _),List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,or_false] at e
    have d : ∀ s i, ∀ m : i ∈ c.marked, c.initial.paint h (centre s i m) ≠ 0 ∧
        c.initial.paint h (centre s i m) ≠ line := by
      intro s i m
      cases s <;> change ((1,1) : Ink) ≠ 0 ∧ ((1,1) : Ink) ≠ line <;> decide +kernel
    rcases e with rfl|rfl|rfl|rfl
    · exact d _ _ _
    · change ((1,0) : Ink) ≠ 0 ∧ ((1,0) : Ink) ≠ line
      decide +kernel
    · exact d _ _ _
    exact d _ _ _
  · simp only [inner,dite_eq_left (all _),List.mem_singleton] at e
    subst x
    change ((1,1) : Ink) ≠ 0 ∧ ((1,1) : Ink) ≠ line
    decide +kernel

theorem confined (all : ∀ i, i ∈ c.marked) {v : I × Bool} {x : V}
    (e : (chains (c.opened h) (c.initial.paint h) line).Adj (ring false 0 v) x) :
    rim x := by
  have t := e.1.1
  have pair : c.initial.paint h x = 0 ∨ c.initial.paint h x = line := by
    have eq := e.2
    rw [stripe,Fin.val_zero,parity_zero] at eq
    exact (show ∀ b : Bool, ∀ u : Ink, shade false false b false + u = line →
      u = 0 ∨ u = line by decide +kernel) _ _ eq
  rw [adj,star,List.mem_cons,List.mem_append,List.mem_cons,inward_origin] at t
  rcases t with rfl|d|rfl|d
  · exact ⟨_,rfl⟩
  · exact (pair.elim (stays_out d).1 (stays_out d).2).elim
  · exact ⟨_,rfl⟩
  exact (pair.elim (stays_in all d).1 (stays_in all d).2).elim

theorem round_iff (all : ∀ i, i ∈ c.marked) (x : V) :
    (chains (c.opened h) (c.initial.paint h) line).Reachable (top false c.root) x ↔ rim x := by
  constructor
  · rw [reachable_iff_reflTransGen]
    intro t
    induction t with
    | refl => exact ⟨_,rfl⟩
    | tail _ e ih =>
      obtain ⟨v,rfl⟩ := ih
      exact confined all e
  rintro ⟨v,rfl⟩
  exact reaches_rim _ _

end Circle

end
end FourColor.Augment.Local.Port.Vertex.Freeze
