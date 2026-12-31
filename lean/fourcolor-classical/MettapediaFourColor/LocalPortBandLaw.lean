import MettapediaFourColor.LocalPortBandEnds

/-!
# One interval calculation for both sides of a return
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

variable {s : Axis} {i j : Fin (k + 1)} {w : Word (k + 1)}

omit [NeZero k] in
theorem off_axis (hs : s ∈ axes) : ∀ x : Ink,
    member s.2.1 s.2.2 x = !member 0 s.1 x := by
  simp only [axes,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl <;> decide +kernel

omit [NeZero k] in
theorem on_axis (hs : s ∈ axes) : ∀ x y : Ink, bit s.1 x = bit s.1 y →
    member 0 s.1 x = member 0 s.1 y := by
  simp only [axes,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl <;> decide +kernel

omit [NeZero k] in
theorem both (s : Axis) {l r : ℕ} (lt : l < r) (u v : Bool) (x : Word k) :
    patch s (left l (!u)) (right r (!v)) (patch s (left l u) (right r v) x) =
    patch s r (r+1) (patch s l (l+1) x) := by
  funext t
  cases u <;> cases v <;> simp only [left,right,Bool.not_false,Bool.not_true,patch,
    Bool.false_eq_true,↓reduceIte] <;> split_ifs <;> first | rfl | apply twice | omega

def select (s : Axis) (i j m : ℕ) (u v : Bool) (k : ℕ) [NeZero k] :=
  pull k s (left i u) m (right j v) ||| pull k s (left i (!u)) m (right j (!v)) |||
    pull k s i (pull k s j m (j+1)) (i+1)

theorem read_select (hw : Fixed.Anchored w) (ok : Proper w) (hs : s ∈ axes)
    (lt : i < j) (inside : j.val < k) (hi : Turn w s.1 i) (hj : Turn w s.1 j)
    (m : ℕ) :
    Seen (select s i.val j.val m (member 0 s.1 (w (i+1))) (member 0 s.1 (w j)) k) w ↔
      Seen (answer s i j m) w := by
  have lo : Half s 0 s.1 := ⟨hs,.inl ⟨rfl,rfl⟩⟩
  have up : Half s s.2.1 s.2.2 := ⟨hs,.inr ⟨rfl,rfl⟩⟩
  have anchor := Fixed.keep hw i j _ _ (Fixed.safe_pairs hw s hs hi hj).1
  obtain ⟨ok',e⟩ := onArc_proper lo ok hi hj
  have hi' : Turn (Fixed.onArc i j 0 s.1 w) s.1 i := by rw [Turn,e,e]; exact hi
  have hj' : Turn (Fixed.onArc i j 0 s.1 w) s.1 j := by rw [Turn,e,e]; exact hj
  rw [answer,seen_or,read_pass up hw.1 ok hi hj,read_pass lo hw.1 ok hi hj,
    seen_or,read_pass up anchor.1 ok' hi' hj',select,seen_or,seen_or]
  have good := proper_steps ok
  unfold Seen
  rw [read_pull hs _ _ _ _ good,read_pull hs _ _ _ _ good,read_pull hs _ _ _ _ good,
    read_pull hs _ _ _ _ (unchanged hs _ _ _ good),on_interval up ok' lt inside hi' hj',
    on_interval up ok lt inside hi hj,on_interval lo ok lt inside hi hj]
  simp only [off_axis hs,on_axis hs _ _ (e _),both s (show i.val < j.val from lt)]
  tauto

def halfMask (s : Axis) (i : Fin (k + 1)) := mark i 0 ||| mark i s.1

theorem read_half (hw : Fixed.Anchored w) (ok : Proper w) (s : Axis) (i : Fin (k + 1)) :
    Seen (halfMask s i) w ↔ member 0 s.1 (w i) := by
  simp only [halfMask,seen_or,seen_mark hw ok,member,decide_eq_true_eq]

/-- Test the two possibilities for agreement of the colours at the inner ends.
The third reply transposes only the two cuts. -/
def joint (s : Axis) (i j : Fin (k + 1)) (m : ℕ) :=
  let diff := halfMask s (i+1) ^^^ halfMask s j
  (diff &&& select s i.val j.val m false true k) |||
    (away k diff &&& select s i.val j.val m false false k)

theorem read_joint (hw : Fixed.Anchored w) (ok : Proper w) (hs : s ∈ axes)
    (lt : i < j) (inside : j.val < k) (hi : Turn w s.1 i) (hj : Turn w s.1 j)
    (m : ℕ) : Seen (joint s i j m) w ↔ Seen (answer s i j m) w := by
  have xor (x y : ℕ) : Seen (x ^^^ y) w ↔ ¬ (Seen x w ↔ Seen y w) := by
    unfold Seen Read
    rw [Nat.testBit_xor]
    cases (x.testBit (addr (steps w))) <;> cases (y.testBit (addr (steps w))) <;> decide
  rw [← read_select hw ok hs lt inside hi hj,joint,seen_or,seen_and,seen_and,seen_away,xor,
    read_half hw ok,read_half hw ok]
  cases member 0 s.1 (w (i+1)) <;> cases member 0 s.1 (w j) <;>
    simp [select,seen_or] <;> tauto

end Band
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
