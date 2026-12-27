import MettapediaFourColor.LocalPortLevelingOrder

/-!
# Equal totals and uniform prefixes from one edge-colouring
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Leveling
open Zigzag Rails

variable {k j : ℕ} {w : Rails.Word (Fin k)}

theorem same_size (b : Rails.Balanced w) :
    (readBank w true).Perm ((readBank w false).rotate j) :=
  (List.perm_iff_count.mpr fun d => by rw [read_count,read_count,b]).trans
    ((readBank w false).rotate_perm _).symm

theorem second_uniform (b : Rails.Balanced w) (u : ∀ z, Control (loop k j) w z 9) :
    Uniform ((readBank w false).rotate j) := by
  intro n d
  let L := bank k true
  let R := (bank k false).rotate j
  have right (i) (v : i ∈ R) : i.1 = false :=
    (on_bank false _).mp (List.mem_rotate.mp v)
  have both : score (loop k j) w d = 0 := by
    have e : score (loop k j) w d = score L w d + score R w d := by
      change score (L ++ R.reverse) w d = _
      simp [score,List.map_reverse]
    rw [e,evaluate w d true (l := L) (fun i => (on_bank true i).mp),evaluate w d false right]
    have perm : (L.map w).Perm (R.map w) := by
      dsimp [L,R]
      rw [List.map_rotate,opening,opening]
      exact same_size b
    simp only [ite_true, Bool.false_eq_true,ite_false,error,perm.count_eq d,
      perm.length_eq,add_neg_cancel]
  let T := L ++ (R.drop n).reverse
  have split : loop k j = T ++ (R.take n).reverse := by
    dsimp [T]
    rw [List.append_assoc,← List.reverse_append,List.take_append_drop]
    rfl
  have h := u d T _ split
  have e : score (loop k j) w d = score T w d + score (R.take n) w d := by
    rw [split]; simp [score,List.map_reverse]
  rw [both,evaluate w d false (l := R.take n) (fun i t => right i (List.mem_of_mem_take t)),
    List.map_take] at e
  simp only [R,List.map_rotate,opening,Bool.false_eq_true,ite_false] at e
  omega

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {C : Frame G (Fin k)}

/-- Any common frame works. Paths from one bank to the other are
allowed since the positions on both banks are levelled together. -/
theorem supply (g : Geometry G) (start : Rails.Open C) (j : ℕ) :
    ∃ w, Supplies C w ∧ (readBank w true).Perm ((readBank w false).rotate j) ∧
      Uniform (readBank w true) ∧ Uniform ((readBank w false).rotate j) := by
  obtain ⟨w,h,b⟩ := normalize g start
  obtain ⟨p,q⟩ := numbering k j
  obtain ⟨v,u,d,t⟩ := settle g p q h b (finite _ _ 0)
  exact ⟨v,u,same_size d,first_uniform t,second_uniform d t⟩

end Leveling

end
end FourColor.Augment.Local.Port.Height
