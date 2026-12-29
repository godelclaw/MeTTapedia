import MettapediaFourColor.LocalPortFreezeFields

/-!
# Change propagation survives arbitrary operations off the rings
-/
namespace FourColor.Augment.Local.Port.Vertex.Freeze
open SimpleGraph Relation Equiv Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Circle
variable {I : Type} [Fintype I] [DecidableEq I] {c : Circle I} {h : ℕ}
open Node
local notation "V" => Node c h

def successive (j k : Fin (h + 1)) :=
  ∃ i : Fin h, (j = i.castSucc ∧ k = i.succ) ∨ (k = i.castSucc ∧ j = i.succ)

theorem by_levels (j k : Fin (h + 1)) : ReflTransGen successive j k := by
  have t (r : Fin (h + 1)) : ReflTransGen successive r 0 ∧ ReflTransGen successive 0 r := by
    induction r using Fin.induction with
    | zero => exact ⟨.refl,.refl⟩
    | succ i ih =>
      exact ⟨.head ⟨i,.inr ⟨rfl,rfl⟩⟩ ih.1,.tail ih.2 ⟨i,.inl ⟨rfl,rfl⟩⟩⟩
  exact (t j).1.trans (t k).2

/-- All edge requirements are internal to the selected sleeve. -/
structure Retains (c : Circle I) (h : ℕ) (H : SimpleGraph (Node c h)) (s : Bool) : Prop where
  row : ∀ j v, H.Adj (ring s j v) (ring s j (c.roll s v))
  straight : ∀ (j : Fin h) v, H.Adj (ring s j.castSucc v) (ring s j.succ v)
  across : ∀ (j : Fin h) v, H.Adj (ring s j.castSucc v) (ring s j.succ (c.roll s v))

theorem keep (c : Circle I) (h : ℕ) (s : Bool) : c.Retains h (c.opened h) s :=
  ⟨fun _ _ => ⟨horizontal _ _ _,.inl trivial⟩,
    fun _ _ => ⟨vertical _ _ _,.inl trivial⟩,fun _ _ => ⟨diagonal _ _ _,.inl trivial⟩⟩

omit [Fintype I] [DecidableEq I] in
theorem stripe (s : Bool) (j : Fin (h + 1)) (v : I × Bool) :
    c.initial.paint h (ring s j v) = shade s (parity j.val) v.2 false := rfl

omit [Fintype I] [DecidableEq I] in
theorem along_next (s : Bool) (j : Fin (h + 1)) (v : I × Bool) :
    c.initial.paint h (ring s j (c.roll s v)) = shade s (parity j.val) (!v.2) false := by
  rcases v with ⟨i,_|_⟩ <;> rfl

omit [Fintype I] [DecidableEq I] in
theorem along_prev (s : Bool) (j : Fin (h + 1)) (v : I × Bool) :
    c.initial.paint h (ring s j ((c.roll s).symm v)) = shade s (parity j.val) (!v.2) false := by
  rcases v with ⟨i,_|_⟩ <;> rfl

omit [Fintype I] [DecidableEq I] in
theorem across_row {j k : Fin (h + 1)}
    (e : successive j k) : parity k.val = !(parity j.val) := by
  rcases e with ⟨r,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;> simp

variable {H : SimpleGraph (Node c h)} {s : Bool}

omit [Fintype I] in
omit [DecidableEq I] in
theorem guarded [Finite I] (t : c.Retains h H s) :
    Array H (c.initial.paint h) (ring s) (c.roll s) successive := by
  refine ⟨fun _ _ _ _ d => (ring.inj d).2,fun i j => advance (c.one s i j),
    by_levels,t.row,?_⟩
  intro j k e v x diff
  have turn := across_row e
  rcases covers s _ _ x (show x ≠ shade s (parity j.val) v.2 false from diff) with z|z|z
  · exact .inl ((along_next (c := c) s j v).symm ▸ z)
  · refine .inr ⟨v,?_,by rw [stripe,turn,z]⟩
    rcases e with ⟨r,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact t.straight _ _
    exact (t.straight _ _).symm
  rcases e with ⟨r,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact .inr ⟨_,t.across r v,by rw [along_next,turn,z]⟩
  refine .inr ⟨(c.roll s).symm v,?_,by rw [along_prev,turn,z]⟩
  simpa only [Equiv.apply_symm_apply] using (t.across r ((c.roll s).symm v)).symm

omit [DecidableEq I] in
theorem frozen {p : Node c h → Ink} (t : c.Retains h H s) (width : h < Fintype.card I * 2)
    (steps : ReflTransGen (Budget H h) (c.initial.paint h) p) :
    Same (ring s) (c.initial.paint h) p :=
  history (guarded t) (by simpa using width) (by simp) (fun _ _ => rfl) steps

end Circle

end
end FourColor.Augment.Local.Port.Vertex.Freeze
