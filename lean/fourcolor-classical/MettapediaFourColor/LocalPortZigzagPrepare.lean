import MettapediaFourColor.LocalPortZigzagBalance

/-!
# One joint choice of cap colourings at any width from five on
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Zigzag
open Rails

variable {V : Type} {G : SimpleGraph V} {k : ℕ} {C : Frame G (Fin k)}
  {w : Rails.Word (Fin k)} {a b : Colour}

def readBank (w : Rails.Word (Fin k)) (s : Bool) : Ribbon := List.ofFn fun i => w (s,i)

theorem read_count (w : Rails.Word (Fin k)) (s : Bool) (d : Colour) :
    (readBank w s).count d = number w s d := by
  have count (m : ℕ) (u : Fin m → Colour) :
      (List.ofFn u).count d = ∑ i, if u i = d then 1 else 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.ofFn_succ,List.count_cons,Fin.sum_univ_succ,ih,add_comm]
      simp only [beq_iff_eq]
  rw [number,Finset.card_filter]
  exact count _ _

variable [Fintype V] [DecidableRel G.Adj]

theorem prepare (g : Geometry G) (p : Apart C) (width : 5 ≤ k) (start : Rails.Open C) :
    ∃ w, Supplies C w ∧ Rails.Balanced w ∧ Rich (readBank w true) := by
  classical
  let A := Finset.univ.filter fun v => Supplies C v ∧ Rails.Balanced v
  obtain ⟨w,h,b⟩ := normalize g start
  obtain ⟨v,u,opt⟩ := A.exists_max_image (fun v => (palette v).card)
    ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,b⟩⟩
  obtain ⟨s,t⟩ := (Finset.mem_filter.mp u).2
  refine ⟨v,s,t,?_⟩
  intro d
  rw [← List.count_pos_iff,read_count]
  by_contra! no
  have lo := Nat.eq_zero_of_le_zero no
  obtain ⟨a,hi⟩ := surplus width lo
  obtain ⟨r,j,l,z⟩ := improve g p s t hi lo
  exact (Finset.card_lt_card z).not_ge (opt r (Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,l⟩))

theorem cross (g : Geometry G) (p : Apart C) (width : 5 ≤ k) (start : Rails.Open C)
    (n : ℕ) (layers : k * (k - 1) ≤ n) :
    ∃ w, Supplies C w ∧ Passage n (readBank w true) (readBank w false) := by
  obtain ⟨v,h,b,s⟩ := prepare g p width start
  refine ⟨v,h,mixing s (List.perm_iff_count.mpr fun d => ?_) ?_⟩
  · rw [read_count,read_count,b]
  simpa only [readBank,List.length_ofFn]

end Zigzag

end
end FourColor.Augment.Local.Port.Height
