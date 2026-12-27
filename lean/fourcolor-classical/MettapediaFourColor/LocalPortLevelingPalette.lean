import MettapediaFourColor.LocalPortLevelingUpdate

/-!
# Full support on interdependent caps at every width from five
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Leveling
open Zigzag Rails

variable {k : ℕ} {a b : Colour} {w : Rails.Word (Fin k)}
  {U : Bool → Finset (Fin k)}

theorem updated_counts (h : ∀ s, sample w a s (U s)) (s : Bool) (d : Colour) :
    number (update b w U) s d + (if a = d then (U s).card else 0) =
    number w s d + (if b = d then (U s).card else 0) := by
  have count (x : Colour) : (if x = d then (U s).card else 0) =
      ∑ i : Fin k, (if i ∈ U s ∧ x = d then 1 else 0) := by
    by_cases q : x = d <;> simp [q]
  rw [count,count,number,number,Finset.card_filter,Finset.card_filter,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases u : i ∈ U s
  · have t : w (s,i) = a := (Finset.mem_filter.mp ((h s).1 u)).2
    simp [update,u,t,add_comm]
  simp [update,u]

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {C : Frame G (Fin k)}

theorem improve (g : Geometry G) (s : Supplies C w) (bal : Rails.Balanced w)
    (hi : 3 ≤ number w true a) (lo : number w true b = 0) :
    ∃ v, Supplies C v ∧ Rails.Balanced v ∧ palette w ⊂ palette v := by
  classical
  obtain ⟨f,h,r⟩ := s
  obtain ⟨L,R,u,v,e,t⟩ := select g h r bal hi lo
  let T (s : Bool) := if s then L else R
  have size : (T true).card = (T false).card := e
  have sub : ∀ s, sample w a s (T s) := by
    rintro (_|_)
    · exact v
    exact u
  have n : a ≠ b := by rintro rfl; omega
  let l := active a b w (loop k 0)
  obtain ⟨p,q⟩ := numbering k 0
  have nd : l.Nodup := p.filter _
  have mem (i) : i ∈ l ↔ InPair a b w i := by simp [l,active,InPair,q i]
  have change := realize g h r nd mem (update_tally sub t nd mem)
  rw [read_update n sub] at change
  refine ⟨_,change,fun d => ?_,?_,?_⟩
  · have j := updated_counts (b := b) sub true d
    rw [size,bal] at j
    exact Nat.add_right_cancel (j.trans (updated_counts sub false d).symm)
  · intro d z
    simp only [palette,Finset.mem_filter] at z ⊢
    have j := updated_counts (b := b) sub true d
    refine ⟨z.1,?_⟩
    have pos := z.2
    have v := (sub true).2.2
    by_cases eq : a = d
    · subst d; rw [ite_eq_left rfl] at j; omega
    rw [ite_eq_right eq] at j
    omega
  intro back
  have add := updated_counts (b := b) sub true b
  rw [ite_eq_right n,ite_eq_left rfl,lo] at add
  have v := (sub true).2.1
  have b_in : b ∈ palette (update b w T) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
  exact (Nat.not_lt_of_ge lo.le) (Finset.mem_filter.mp (back b_in)).2

theorem rich (g : Geometry G) (width : 5 ≤ k) (start : Rails.Open C) :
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
  obtain ⟨r,j,l,z⟩ := improve g s t hi lo
  exact (Finset.card_lt_card z).not_ge (opt r (Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,l⟩))

end Leveling

end
end FourColor.Augment.Local.Port.Height
