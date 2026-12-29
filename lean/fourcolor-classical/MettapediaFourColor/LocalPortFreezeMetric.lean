import MettapediaFourColor.LocalPortFreezeBounds
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Vertical paths realize distance in the closed sphere
-/
namespace FourColor.Augment.Local.Port.Vertex.Freeze
open SimpleGraph Relation Equiv Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Circle
variable {I : Type} [Fintype I] [DecidableEq I] {c : Circle I} {h : ℕ}
open Node
local notation "V" => Node c h

def level : V → ℕ
  | ring _ j _ => j.val
  | pole _ => h
  | centre _ _ _ => 0

theorem rising {u v : V} (e : (c.mesh h).Adj u v) : level u ≤ level v + 1 := by
  cases u with
  | pole s =>
    obtain ⟨i,rfl⟩ := (cap_mem s _).mp e
    simp [level]
  | centre s i m => exact Nat.zero_le _
  | ring s j i =>
    change j.val ≤ _
    rw [adj,star,List.mem_cons,List.mem_append,List.mem_cons] at e
    rcases e with rfl|e|rfl|e
    · simp [level]
    · unfold outward at e
      split at e
      · rw [List.mem_cons,List.mem_singleton] at e
        rcases e with rfl|rfl <;> simp [level] <;> omega
      rw [List.mem_singleton] at e
      subst v
      rw [level]
      exact j.isLt.le
    · simp [level]
    unfold inward at e
    split at e
    · rw [List.mem_cons,List.mem_singleton] at e
      rcases e with rfl|rfl <;> simp only [level] <;> omega
    omega

theorem dist_lower (u v : V) : level u ≤ level v + (c.mesh h).dist u v := by
  obtain ⟨p,e⟩ := (c.connected_graph h).exists_walk_length_eq_dist u v
  rw [← e]
  clear e
  induction p with
  | nil => simp
  | cons d p ih =>
    rw [SimpleGraph.Walk.length_cons]
    have a := rising d
    omega

theorem far (s : Bool) (v w : I × Bool) :
    h ≤ (c.mesh h).dist (ring s (Fin.last h) w) (ring s 0 v) := by
  have t := dist_lower (c := c) (h := h) (ring s (Fin.last h) w) (ring s 0 v)
  simpa only [level,Fin.val_last,Fin.val_zero,Nat.zero_add] using t

theorem dist_up (s : Bool) (v : I × Bool) (j k : Fin (h + 1)) (e : j ≤ k) :
    (c.mesh h).dist (ring s j v) (ring s k v) ≤ k.val - j.val := by
  induction k using Fin.induction with
  | zero =>
    have r : j = 0 := le_antisymm e (Fin.zero_le _)
    simp [r]
  | succ k ih =>
    by_cases q : j = k.succ
    · simp [q]
    have m := Fin.lt_def.mp (lt_of_le_of_ne e q)
    rw [Fin.val_succ] at m
    have t := ih (Fin.le_iff_val_le_val.mpr (by rw [Fin.val_castSucc]; omega))
    rw [Fin.val_castSucc] at t
    rw [Fin.val_succ]
    have l := (c.connected_graph h).dist_triangle (u := ring s j v)
      (v := ring s k.castSucc v) (w := ring s k.succ v)
    rw [dist_eq_one_iff_adj.mpr (vertical s k v)] at l
    omega

theorem middle (s : Bool) (v : I × Bool) (j : Fin (h + 1))
    {r : ℕ} (limit : h ≤ 2 * r) :
    let k : Fin (h + 1) := ⟨h/2,by omega⟩
    (c.mesh h).dist (ring s k v) (ring s j v) ≤ r := by
  intro k
  rcases le_total k j with l|l
  · exact (dist_up s v k j l).trans (by dsimp [k]; omega)
  rw [dist_comm]
  exact (dist_up s v j k l).trans (by dsimp [k]; omega)

theorem at_most_nine (width : Fintype.card I ≤ 4) (v : V) : (c.mesh h).degree v ≤ 9 := by
  rw [degree]
  cases v with
  | pole s => rw [star,cap,List.length_map,length]; omega
  | centre s i m => change 5 ≤ 9; decide
  | ring s j v =>
    have a : (c.outward s j v).length ≤ 2 := by unfold outward; split <;> simp
    have d : (c.inward s j v).length ≤ 5 := by
      unfold inward
      split
      · simp
      rcases v with ⟨i,_|_⟩ <;> simp only [inner,fromLeft,toRight] <;> split_ifs <;> simp
    rw [star,List.length_cons,List.length_append,List.length_cons]
    omega

end Circle

end
end FourColor.Augment.Local.Port.Vertex.Freeze
