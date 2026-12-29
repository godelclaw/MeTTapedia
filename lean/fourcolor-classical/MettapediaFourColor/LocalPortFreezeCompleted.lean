import MettapediaFourColor.LocalPortFreezeFill

/-!
# Reconstruct the full ring one site at a time
-/
namespace FourColor.Augment.Local.Port.Vertex.Freeze
open SimpleGraph Relation Equiv Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Circle
variable {I : Type} [Fintype I] [DecidableEq I] {c : Circle I} {h : ℕ}
open Node
local notation "V" => Node c h

variable (all : ∀ i, i ∈ c.marked)
include all

theorem done (h : ℕ) : Proper (c.mesh h) (paintMore Finset.univ) := by
  intro u v e
  by_cases t : exposed u ∨ exposed v
  · exact raise_ok all Finset.univ h (show (c.opened h).Adj u v from ⟨e,t⟩)
  have f : c.initial.paint h u = c.initial.paint h v := by
    cases u <;> cases v <;> try exact (t (.inl trivial)).elim
    all_goals try exact (t (.inr trivial)).elim
    rename_i a i m b j n
    cases a <;> cases b <;> rfl
  obtain ⟨s,i,m,rfl,rfl⟩ := (start_bad e).mp f
  cases s
  · exact (fill_at all Finset.univ i m (Finset.mem_univ _) e.symm).symm
  exact fill_at all Finset.univ i m (Finset.mem_univ _) e

theorem paint_one (t : Finset I) (i : I) (e : i ∉ t) (h : ℕ) :
    Pick (c.opened h) 1 (paintMore t) (paintMore (insert i t)) := by
  apply single (raise_ok all _ _) (x := centre true i (all i))
  · rw [paintMore,paintMore,ite_eq_right e,ite_eq_left (Finset.mem_insert_self _ _),
      still all]
    decide +kernel
  intro x diff
  cases x with
  | pole _ => exact (diff rfl).elim
  | ring _ _ _ => exact (diff rfl).elim
  | centre s j m =>
    cases s
    · exact (diff rfl).elim
    by_cases q : j = i
    · subst j; rfl
    exact (diff (by simp [paintMore,q])).elim

theorem dense_repair (t : Finset I) (h : ℕ) :
    ReflTransGen (Pick (c.opened h) (Fintype.card I * 2)) (c.initial.paint h) (paintMore t) := by
  induction t using Finset.induction_on with
  | empty =>
    have e : paintMore (c := c) (h := h) ∅ = c.spun h := by
      funext x
      cases x with
      | centre s i m => cases s <;> simp [paintMore]
      | _ => rfl
    rw [e]
    exact .single (spin_once all h)
  | @insert i t m ih =>
    have count : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨c.root⟩
    exact ih.tail (widen (paint_one all t i m h) (by omega))

theorem ring_cost (n : ℕ) (fits : Fintype.card I * 2 ≤ n) :
    ∃ p, Proper (c.mesh h) p ∧
      ReflTransGen (Pick (c.opened h) n) (c.initial.paint h) p := by
  exact ⟨_,done all h,ReflTransGen.mono (fun _ _ d => widen d fits) _ _
    (dense_repair all Finset.univ h)⟩

end Circle

end
end FourColor.Augment.Local.Port.Vertex.Freeze
