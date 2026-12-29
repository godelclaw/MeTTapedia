import MettapediaFourColor.LocalPortFreezePalette

/-!
# Checking the colours along and between rings
-/
namespace FourColor.Augment.Local.Port.Vertex.Freeze
open SimpleGraph Relation Equiv Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Circle
variable {I : Type} [Fintype I] [DecidableEq I] {c : Circle I} {h : ℕ}
open Node
local notation "V" => Node c h

def exposed : V → Prop
  | centre _ _ _ => False
  | _ => True

/-- Only the edges between the two new centres of a sector are omitted. -/
def opened (c : Circle I) (h : ℕ) : SimpleGraph (Node c h) where
  Adj u v := (c.mesh h).Adj u v ∧ (exposed u ∨ exposed v)
  symm := ⟨fun _ _ d => ⟨d.1.symm,d.2.symm⟩⟩
  loopless := ⟨fun _ e => e.1.ne rfl⟩

namespace Plan
variable (a : Plan c)

omit [Fintype I] [DecidableEq I] in
theorem lateral (s : Bool) (j : Fin (h + 1)) (v : I × Bool) :
    a.paint h (ring s j v) ≠ a.paint h (ring s j (c.roll s v)) := by
  rcases v with ⟨i,_|_⟩
  · exact sides _ _ false _ _
  exact sides _ _ true _ _

omit [Fintype I] [DecidableEq I] in
theorem up (s : Bool) (j : Fin h) (v : I × Bool) :
    a.paint h (ring s j.castSucc v) ≠ a.paint h (ring s j.succ v) ∧
    a.paint h (ring s j.castSucc v) ≠ a.paint h (ring s j.succ (c.roll s v)) := by
  simp only [paint,Fin.val_castSucc,Fin.val_succ,parity_succ]
  refine ⟨upright _ _ _ _,?_⟩
  have t : ∀ s t b u d, shade s t b u ≠ shade s (!t) (!b) d := by decide +kernel
  rcases v with ⟨i,_|_⟩
  · exact t _ _ false _ _
  exact t _ _ true _ _

omit [Fintype I] [DecidableEq I] in
theorem to_pole (s : Bool) (v : I × Bool) :
    a.paint h (ring s (Fin.last h) v) ≠ a.paint h (pole s) :=
  (show ∀ s t b u, shade s t b u ≠ light s (!t) by decide +kernel) _ _ _ _

omit [Fintype I] [DecidableEq I] in
theorem leaving (s : Bool) (j : Fin (h + 1)) (v : I × Bool)
    {w : V} (e : w ∈ c.outward s j v) : a.paint h (ring s j v) ≠ a.paint h w := by
  cases j using Fin.lastCases with
  | last =>
    rw [outward_end,List.mem_singleton] at e
    subst w
    exact a.to_pole _ _
  | cast j =>
    rw [outward_up,List.mem_cons,List.mem_singleton] at e
    rcases e with rfl|rfl
    · exact (a.up s j v).2
    exact (a.up s j v).1

omit [Fintype I] in
theorem across (s : Bool) (v : I × Bool)
    {w : V} (e : w ∈ c.inner h s v) (u : exposed w) :
    a.paint h (ring s 0 v) ≠ a.paint h w := by
  have ne : ∀ r, light r false ≠ light (!r) false := by decide +kernel
  have nz : ∀ r, light r false ≠ 0 := by decide +kernel
  rcases v with ⟨i,_|_⟩
  · rw [inner,List.mem_append,List.mem_cons] at e
    rcases e with d|rfl|d
    · unfold fromLeft at d
      split at d
      · rw [List.mem_singleton] at d
        subst w
        exact False.elim u
      next m =>
        rw [List.mem_cons,List.mem_singleton] at d
        rcases d with rfl|rfl
        · exact ne s
        rw [a.tip_clear _ m]
        exact nz s
    · exact ne s
    unfold toRight at d
    split at d
    · rw [List.mem_cons,List.mem_singleton] at d
      rcases d with rfl|rfl <;> exact False.elim u
    simp at d
  rw [inner] at e
  split at e
  · rw [List.mem_singleton] at e
    subst w
    exact False.elim u
  next m =>
    rw [List.mem_singleton] at e
    subst w
    change a.paint h (tip s i) ≠ _
    rw [a.tip_clear s m]
    exact (nz _).symm

theorem on_row (s : Bool) (j : Fin (h + 1)) (v : I × Bool)
    {w : V} (e : (c.mesh h).Adj (ring s j v) w) (u : exposed w) :
    a.paint h (ring s j v) ≠ a.paint h w := by
  rw [adj,star,List.mem_cons,List.mem_append,List.mem_cons] at e
  rcases e with rfl|d|rfl|d
  · exact a.lateral _ _ _
  · exact a.leaving _ _ _ d
  · simpa only [Equiv.apply_symm_apply] using (a.lateral s j ((c.roll s).symm v)).symm
  cases j using Fin.cases with
  | zero =>
    rw [inward_origin] at d
    exact a.across _ _ d u
  | succ j =>
    rw [inward_down,List.mem_cons,List.mem_singleton] at d
    rcases d with rfl|rfl
    · simpa only [Equiv.apply_symm_apply] using
        (a.up s j ((c.roll s).symm v)).2.symm
    exact (a.up s j v).1.symm

end Plan

end Circle

end
end FourColor.Augment.Local.Port.Vertex.Freeze
