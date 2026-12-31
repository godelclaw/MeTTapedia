import MettapediaFourColor.LocalPortBandCut
import MettapediaFourColor.LocalPortGapReturn

/-!
# Only the joint endpoint change is required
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

namespace Returning

variable {s : Axis} {i j : Fin (k + 1)} {w : Word (k + 1)}

/-- With opposite turn directions there are only two choices.
Change the entire middle or keep it. Independently change both ends
or keep both. The unchanged word belongs to the previous round. -/
def sorted (s : Axis) (i j : Fin (k + 1)) (m : ℕ) :=
  if j.val < k then select s i.val j.val m false false k else cut s i.val m false k

theorem read_sorted (hw : Fixed.Anchored w) (ok : Proper w) (hs : s ∈ axes)
    (lt : i < j) (hi : Turn w s.1 i) (hj : Turn w s.1 j)
    (opp : bit s.1 (w i) ≠ bit s.1 (w j))
    (m : ℕ) : Seen (sorted s i j m) w ↔ Seen (answer s i j m) w := by
  have eq := on_axis hs _ _ ((show ∀ x y z : F2, x ≠ y → x ≠ z → y = z
    by decide +kernel) _ _ _ hi opp)
  unfold sorted
  split
  next b =>
    rw [← read_select hw ok hs lt b hi hj,eq]
    cases member 0 s.1 (w j) <;> simp [select,seen_or]
    tauto
  next b =>
    have e : j = Fin.last k := Fin.ext (by rw [Fin.val_last]; omega)
    subst j
    rw [← read_cut hw ok hs lt hi hj,eq,hw.2]
    have endTag : member 0 s.1 (ink 1) = false := by
      rw [Turn,Fin.last_add_one,hw.1,hw.2] at hj
      simp only [axes,List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl|rfl|rfl
      · exact False.elim (hj (by decide +kernel))
      all_goals decide +kernel
    rw [endTag]

def reply (s : Axis) (i j : Fin (k + 1)) (m : ℕ) :=
  if i < j then sorted s i j m else sorted s j i m

theorem read_reply (hw : Fixed.Anchored w) (ok : Proper w) (hs : s ∈ axes)
    (ne : i ≠ j) (hi : Turn w s.1 i) (hj : Turn w s.1 j)
    (opp : bit s.1 (w i) ≠ bit s.1 (w j))
    (m : ℕ) : Seen (reply s i j m) w ↔ Seen (answer s i j m) w := by
  unfold reply
  split
  next b => exact read_sorted hw ok hs b hi hj opp _
  next b =>
    rw [answer_symm s i j]
    exact read_sorted hw ok hs (lt_of_le_of_ne (le_of_not_gt b) ne.symm) hj hi opp.symm _

def opposite (s : Axis) (i j : Fin (k + 1)) :=
  halfMask s i ^^^ halfMask s j

theorem read_opposite (hw : Fixed.Anchored w) (ok : Proper w) (hs : s ∈ axes) :
    Seen (opposite s i j) w ↔ bit s.1 (w i) ≠ bit s.1 (w j) := by
  have xor (x y : ℕ) : Seen (x ^^^ y) w ↔ ¬ (Seen x w ↔ Seen y w) := by
    unfold Seen Read
    rw [Nat.testBit_xor]
    cases (x.testBit (addr (steps w))) <;> cases (y.testBit (addr (steps w))) <;> decide
  rw [opposite,xor,read_half hw ok,read_half hw ok]
  exact (show ∀ a x y : Ink, a ≠ 0 →
    ((¬ (member 0 a x = true ↔ member 0 a y = true)) ↔ bit a x ≠ bit a y)
    by decide +kernel) _ _ _ (pairs s hs).1

def request (s : Axis) (m : ℕ) (i : Fin (k + 1)) :=
  turn s.1 i &&& allOf k (List.finRange (k + 1)) fun j =>
    if i = j then full k else away k (turn s.1 j &&& opposite s i j) ||| reply s i j m

variable {P : Word (k + 1) → Prop} {m : ℕ}

theorem request_sound (prior : Sound P m) (hw : Fixed.Anchored w) (ok : Proper w)
    (hs : s ∈ axes) (yes : Seen (request s m i) w) : Reaches P w := by
  have nz := (pairs s hs).1
  rw [request,seen_and,seen_turn w hw ok _ nz,seen_all] at yes
  intro W finite H z disk p hp read
  obtain ⟨j,r⟩ := disk.next_visit hp nz (read.symm ▸ ok) (read.symm ▸ yes.1)
  have pick := yes.2 j (List.mem_finRange _)
  have hj : Turn w s.1 j := read ▸ r.turn
  have opp : bit s.1 (w i) ≠ bit s.1 (w j) := by rw [← read]; exact r.opposite
  rw [ite_eq_right r.other.symm,seen_or,seen_away,seen_and,seen_turn w hw ok _ nz,
    read_opposite hw ok hs,read_reply hw ok hs r.other.symm yes.1 hj opp] at pick
  obtain ⟨t,zero,pt,mem,fits⟩ := answer_sound hw ok hs yes.1 hj
    (pick.resolve_left (not_not.mpr ⟨hj,opp⟩))
  obtain ⟨q,path,e⟩ := Dual.realize (t := t) hp nz r.separates r.separates (read.symm ▸ fits)
  obtain ⟨u,last,done⟩ := prior t zero pt mem disk q (Vertex.route_proper hp path) e
  exact ⟨u,path.trans last,done⟩

end Returning

end Band
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
