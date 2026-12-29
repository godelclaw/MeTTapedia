import MettapediaFourColor.LocalPortFreezeConnect

/-!
# Counting the darts contributed by one sleeve
-/
namespace FourColor.Augment.Local.Port.Vertex.Freeze
open SimpleGraph Relation Equiv Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Circle
variable {I : Type} [Fintype I] [DecidableEq I] {c : Circle I} {h : ℕ}
open Node
local notation "V" => Node c h

omit [Fintype I] in
theorem left_right (s : Bool) (i : I) :
    (c.fromLeft h s i).length + (c.toRight h s i).length =
      2 + if i ∈ c.marked then 1 else 0 := by
  by_cases e : i ∈ c.marked <;> simp [fromLeft,toRight,e]

theorem seam_count (c : Circle I) (h : ℕ) (s : Bool) :
    ∑ v, (c.inner h s v).length = 4 * Fintype.card I + c.marked.card := by
  have t (i : I) : (c.inner h s (i,true)).length = 1 := by
    by_cases g : i ∈ c.marked <;> simp [inner,g]
  have e : (∑ i, (c.fromLeft h s (c.turn (!s) i)).length) =
      ∑ i, (c.fromLeft h s i).length :=
    Equiv.sum_comp (c.turn (!s)) (fun j => (c.fromLeft h s j).length)
  have both := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => left_right (c := c) (h := h) s i)
  simp only [Finset.sum_add_distrib,Finset.sum_boole,Finset.sum_const,
    Finset.card_univ,smul_eq_mul] at both
  have m : (Finset.univ.filter (fun i => i ∈ c.marked)) = c.marked := by ext; simp
  simp only [m,Nat.cast_id] at both
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,t]
  simp only [inner,List.length_append,List.length_cons,Finset.sum_add_distrib,e,
    Finset.sum_const,Finset.card_univ,smul_eq_mul]
  omega

theorem inbound (c : Circle I) (s : Bool) (j : Fin (h + 1)) :
    ∑ v, (c.inward s j v).length =
      4 * Fintype.card I + if j = 0 then c.marked.card else 0 := by
  cases j using Fin.cases with
  | zero => simp [inward_origin,seam_count]
  | succ i =>
    simp [inward_down]
    ring

theorem star_count (s : Bool) (j : Fin (h + 1)) (v : I × Bool) :
    (c.star h (ring s j v)).length + (if j = Fin.last h then 1 else 0) =
      4 + (c.inward s j v).length := by
  cases j using Fin.lastCases with
  | last => simp [star,outward_end]; omega
  | cast j => simp [star,outward_up]; omega

theorem level_count (c : Circle I) (s : Bool) (j : Fin (h + 1)) :
    (∑ v, (c.star h (ring s j v)).length) +
      (if j = Fin.last h then 2 * Fintype.card I else 0) =
      12 * Fintype.card I + if j = 0 then c.marked.card else 0 := by
  have e := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun v _ => star_count (c := c) s j v)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,
    Fintype.card_prod,Fintype.card_bool,inbound] at e
  split_ifs at * <;> omega

theorem sleeve_count (c : Circle I) (h : ℕ) (s : Bool) :
    (∑ j, ∑ v, (c.star h (ring s j v)).length) + (c.star h (pole s)).length =
      (h + 1) * (12 * Fintype.card I) + c.marked.card := by
  have e := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun j _ => level_count (h := h) c s j)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at e
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_const,
    Finset.card_univ,smul_eq_mul,Fintype.card_fin] at e
  rw [star,cap,List.length_map,length]
  omega

end Circle

end
end FourColor.Augment.Local.Port.Vertex.Freeze
