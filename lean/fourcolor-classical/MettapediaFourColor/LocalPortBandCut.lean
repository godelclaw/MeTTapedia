import MettapediaFourColor.LocalPortBandSeam

/-!
# A single cut determines both replies on a pointed ring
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

namespace Band


variable {s : Axis} {i : Fin (k + 1)} {w : Word (k + 1)}

omit [NeZero k] in
theorem cross_member (hs : s ∈ axes) : ∀ a b : Ink, bit s.1 a ≠ bit s.1 b →
    member s.2.1 s.2.2 a = member 0 s.1 b := by
  simp only [axes,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl <;> decide +kernel

omit [NeZero k] in
theorem join_cut (s : Axis) (l : ℕ) (u : Bool) (x : Word k) :
    patch s 0 (right l u) (patch s (left l u) k x) =
    patch s 0 k (patch s l (l+1) x) := by
  funext t
  cases u <;> simp only [left,right,Bool.false_eq_true,↓reduceIte,patch] <;>
    split_ifs <;> first | rfl | apply twice | exact (twice s _).symm | omega

def cut (s : Axis) (i m : ℕ) (u : Bool) (k : ℕ) [NeZero k] :=
  pull k s 0 m (right i u) ||| pull k s (left i u) m k |||
    pull k s i (pull k s 0 m k) (i+1)

theorem read_cut (hw : Fixed.Anchored w) (ok : Proper w) (hs : s ∈ axes)
    (lt : i < Fin.last k) (hi : Turn w s.1 i) (hj : Turn w s.1 (Fin.last k))
    (m : ℕ) :
    Seen (cut s i.val m (member 0 s.1 (w (i+1))) k) w ↔
      Seen (answer s i (Fin.last k) m) w := by
  have lo : Half s 0 s.1 := ⟨hs,.inl ⟨rfl,rfl⟩⟩
  have up : Half s s.2.1 s.2.2 := ⟨hs,.inr ⟨rfl,rfl⟩⟩
  have tags : member 0 s.1 (ink 1) = false ∧ member s.2.1 s.2.2 (ink 1) = true := by
    rw [Turn,Fin.last_add_one,hw.1,hw.2] at hj
    simp only [axes,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl
    · exact False.elim (hj (by decide +kernel))
    all_goals decide +kernel
  have anchor := Fixed.keep hw i _ _ _ (Fixed.safe_pairs hw s hs hi hj).1
  obtain ⟨ok',e⟩ := onArc_proper lo ok hi hj
  have hi' : Turn (Fixed.onArc i (Fin.last k) 0 s.1 w) s.1 i := by rw [Turn,e,e]; exact hi
  have hj' : Turn (Fixed.onArc i (Fin.last k) 0 s.1 w) s.1 (Fin.last k) := by
    rw [Turn,e,e]; exact hj
  rw [answer,seen_or,read_pass up hw.1 ok hi hj,read_pass lo hw.1 ok hi hj,
    seen_or,read_pass up anchor.1 ok' hi' hj',cut,seen_or,seen_or]
  have good := proper_steps ok
  unfold Seen
  rw [read_pull hs _ _ _ _ good,read_pull hs _ _ _ _ good,read_pull hs _ _ _ _ good,
    read_pull hs _ _ _ _ (unchanged hs _ _ _ good),on_seam up ok' lt hi' hj',
    on_seam up ok lt hi hj,on_seam lo ok lt hi hj]
  simp only [tags.1,tags.2,Bool.false_eq_true,↓reduceIte,cross_member hs _ _ hi,
    cross_member hs _ _ hi',on_axis hs _ _ (e _),join_cut]
  tauto

def seam (s : Axis) (i : Fin (k + 1)) (m : ℕ) :=
  (halfMask s (i+1) &&& cut s i.val m true k) |||
    (away k (halfMask s (i+1)) &&& cut s i.val m false k)

theorem read_seam (hw : Fixed.Anchored w) (ok : Proper w) (hs : s ∈ axes)
    (lt : i < Fin.last k) (hi : Turn w s.1 i) (hj : Turn w s.1 (Fin.last k))
    (m : ℕ) :
    Seen (seam s i m) w ↔ Seen (answer s i (Fin.last k) m) w := by
  rw [← read_cut hw ok hs lt hi hj,seam,seen_or,seen_and,seen_and,seen_away,read_half hw ok]
  cases member 0 s.1 (w (i+1)) <;> simp

end Band
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
