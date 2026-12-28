import MettapediaFourColor.LocalPortTernaryRepair
import MettapediaFourColor.LocalPortRimTransport

/-!
# Substitution at a moving rim position in ternary coordinates
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {k : ℕ} [NeZero k]

namespace Ternary

open RimStep

/-- Transpose both halves on the single site j. Its old colour differs
from its replacement by the chosen nonzero palette element. -/
def recolour (j : Fin (k+1)) (s : Axis) (m : ℕ) :=
  turn s.1 (j-1) &&& turn s.1 j &&&
    pass s (j-1) j 0 s.1 (pass s (j-1) j s.2.1 s.2.2 m)

def moved (j : Fin (k+1)) (m : ℕ) := someOf axes (fun s => recolour j s m)

variable {j : Fin (k+1)} {w : Word (k+1)} {s : Axis}

omit [NeZero k] in
theorem one_position (lo : j ≠ 0) (x) : Dual.between (j-1) j x ↔ x = j := by
  have pos : 0 < j.val := by
    have := mt (@Fin.ext (k+1) j 0) lo
    simpa using Nat.pos_of_ne_zero this
  have r : j-1 = (⟨j.val-1,by omega⟩ : Fin (k+1)) := by
    apply add_right_cancel (b := (1 : Fin (k+1)))
    rw [sub_add_cancel]
    apply Fin.ext
    rw [Fin.val_add_one_of_lt (by simp [Fin.lt_def]; omega)]
    simp [Nat.sub_add_cancel pos]
  rw [r]
  simp only [Dual.between,Fin.lt_def,Fin.le_def,Fin.ext_iff]
  omega

omit [NeZero k] in
theorem changed_ink (mem : s ∈ axes) (b : Ink) :
    tau s.2.1 s.2.2 (tau 0 s.1 b) ≠ b := by
  simp only [axes,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl <;> revert b <;> decide +kernel

omit [NeZero k] in
theorem single_swap (lo : j ≠ 0) (hi : j ≠ Fin.last k) (w : Word (k+1)) (a b : Ink) :
    Fixed.onArc (j-1) j a b w = put j (tau a b (w j)) w := by
  funext x
  by_cases eq : x = j <;>
    simp [Fixed.onArc,Fixed.op,Fixed.shore,one_position lo,hi.symm,put,eq]

theorem moved_sound {P : Word (k+1) → Prop} {m : ℕ}
    (lo : j ≠ 0) (hi : j ≠ Fin.last k) (prior : Sound P m) :
    Sound (Lift j (Reaches P)) (moved j m) := by
  intro w hw ok yes
  rw [moved,seen_some] at yes
  obtain ⟨s,mem,take⟩ := yes
  have nz := (pairs s mem).1
  rw [recolour,seen_and,seen_and,seen_turn w hw ok _ nz,seen_turn w hw ok _ nz] at take
  obtain ⟨⟨u,v⟩,bits⟩ := take
  have safe : ¬ Dual.between (j-1) j (Fin.last k) := mt (one_position lo _).mp hi.symm
  have low : Half s 0 s.1 := ⟨mem,.inl ⟨rfl,rfl⟩⟩
  have high : Half s s.2.1 s.2.2 := ⟨mem,.inr ⟨rfl,rfl⟩⟩
  let t := Fixed.onArc (j-1) j 0 s.1 w
  have ht : Fixed.Anchored t := Fixed.keep hw _ _ _ _ (.inl safe)
  obtain ⟨proper,eq⟩ := onArc_proper low ok u v
  have first : Turn t s.1 (j-1) := by unfold t; rw [Turn,eq,eq]; exact u
  have next : Turn t s.1 j := by unfold t; rw [Turn,eq,eq]; exact v
  rw [read_pass low hw.1 ok u v,read_pass high ht.1 proper first next] at bits
  have hp := (onArc_proper high proper first next).1
  have done : Reaches P (Fixed.onArc (j-1) j s.2.1 s.2.2 t) :=
    prior _ (Fixed.keep ht _ _ _ _ (.inl safe)) hp bits
  have change : Fixed.onArc (j-1) j s.2.1 s.2.2 t =
      put j (tau s.2.1 s.2.2 (tau 0 s.1 (w j))) w := by
    unfold t
    rw [single_swap lo hi,single_swap lo hi]
    funext x
    by_cases h : x = j <;> simp [put,h]
  apply stop
  refine ⟨_,changed_ink mem _,?_⟩
  rw [← change]
  exact ⟨hp,done⟩

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
