import MettapediaFourColor.LocalPortFreezeDrawing

/-!
# Paths to the central sectors and a lower bound on every degree
-/
namespace FourColor.Augment.Local.Port.Vertex.Freeze
open SimpleGraph Relation Equiv Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Circle
variable {I : Type} [Fintype I] [DecidableEq I] {c : Circle I} {h : ℕ}
open Node
local notation "V" => Node c h

theorem climb (s : Bool) (v : I × Bool) (j : Fin (h + 1)) :
    (c.mesh h).Reachable (ring s 0 v) (ring s j v) := by
  induction j using Fin.induction with
  | zero => exact .rfl
  | succ j ih => exact ih.trans (vertical _ _ _).reachable

theorem along_row (s : Bool) (j : Fin (h + 1)) (u v : I × Bool) :
    (c.mesh h).Reachable (ring s j u) (ring s j v) := by
  induction advance (c.one s u v) with
  | refl => exact .rfl
  | @tail a b _ e ih =>
    change c.roll s a = b at e
    subst b
    exact ih.trans (horizontal _ _ _).reachable

theorem reaches (s : Bool) (u : I × Bool) (j : Fin (h + 1)) :
    (c.mesh h).Reachable (top false c.root) (ring s j u) := by
  cases s
  · exact (along_row _ _ _ u).trans (climb _ _ j)
  exact (tie false c.root).reachable.trans ((along_row _ _ _ u).trans (climb _ _ j))

theorem linked (v : V) : (c.mesh h).Reachable (top false c.root) v := by
  cases v with
  | ring s j i => exact reaches _ _ _
  | pole s =>
    exact (reaches s (c.root,false) (Fin.last h)).trans (outer_edge _ _).symm.reachable
  | centre s i m => exact (reaches s (i,true) 0).trans (meets _ _ m).symm.reachable

theorem connected_graph (c : Circle I) (h : ℕ) : (c.mesh h).Connected :=
  by
    have : Nonempty (Node c h) := ⟨pole false⟩
    exact ⟨fun _ _ => (linked _).symm.trans (linked _)⟩

theorem pentagon (s : Bool) (i : I) (m : i ∈ c.marked) :
    (c.mesh h).degree (centre s i m) = 5 := by rw [degree]; rfl

omit [Fintype I] in
theorem lower_length (s : Bool) (j : Fin (h + 1)) (v : I × Bool) :
    1 ≤ (c.inward s j v).length := by
  rcases v with ⟨i,_|_⟩ <;> simp only [inward,inner] <;> split_ifs <;> simp; omega

theorem min_five (height : 0 < h) (wide : 3 ≤ Fintype.card I) (u : V) :
    5 ≤ (c.mesh h).degree u := by
  cases u with
  | pole s =>
    rw [degree,star,cap,List.length_map,length]
    omega
  | centre s i m => exact le_of_eq (pentagon _ _ m).symm
  | ring s j v =>
    rw [degree,star,List.length_cons,List.length_append,List.length_cons]
    cases j using Fin.lastCases with
    | last =>
      rw [outward_end,inward,dite_eq_left (show 0 < (Fin.last h).val from height)]
      simp
    | cast j =>
      have t := lower_length (c := c) s j.castSucc v
      rw [outward_up]
      simp only [List.length_cons,List.length_nil]
      omega

end Circle

end
end FourColor.Augment.Local.Port.Vertex.Freeze
