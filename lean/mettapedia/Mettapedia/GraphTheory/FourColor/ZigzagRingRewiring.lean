import Mettapedia.GraphTheory.FourColor.ZigzagRingDynamics
import Mathlib.Data.Fin.VecNotation

/-!
# Exact lifting condition for a one-port row rewiring

Reconnecting input `i` to output `i+1` reads the original output word at
`i-1`. A genuine ring with that boundary exists exactly when the input word
is constant or adjacent cyclic letters are different. The proof is uniform
in the width and constructs actual ring colourings through `accepts_iff`.
Exterior repair may change both words and release the rewiring equality;
universal repair remains a separate obligation.
-/

namespace Mettapedia.GraphTheory.FourColor.ZigzagRing

variable (k : Nat) [NeZero k]

def reverseShift (x : Fin k → Color) : Fin k → Color := fun i => x (i - 1)

def CyclicProper (x : Fin k → Color) : Prop := ∀ i, x i ≠ x (i - 1)

/-- Equal colours at the two ends of every new wire give precisely the
reverse-shift output word, retaining the original ordered coordinates. -/
theorem reverseShift_matching (x y : Fin k → Color) :
    y = reverseShift k x ↔ ∀ i, y (i + 1) = x i := by
  constructor
  · intro h i
    simp only [h, reverseShift, add_sub_cancel_right]
  · intro h
    funext i
    simpa only [reverseShift, sub_add_cancel] using h (i - 1)

private theorem cyclic_constant {A : Type*} (f : Fin k → A)
    (h : ∀ i, f (i + 1) = f i) : ∀ i, f i = f 0 := by
  have walk : ∀ n, f (Fin.ofNat k n) = f 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have cast : Fin.ofNat k (n + 1) = Fin.ofNat k n + 1 := by
        apply Fin.ext
        change (n + 1) % k = (n % k + 1 % k) % k
        exact Nat.add_mod n 1 k
      rw [cast]
      exact (h _).trans ih
  intro i
  simpa using walk i.val

private theorem cancel_tail (p q r : Color) : (p + q + r) + q + r = p := by
  calc
    _ = p + (q + q) + (r + r) := by abel
    _ = p := by simp

private theorem cancel_pair (p q r : Color) : (p + q + r) + (p + q) = r := by
  calc
    _ = (p + p) + (q + q) + r := by abel
    _ = r := by simp

private theorem middle_cancel (p q r : Color) : p + (q + p + r) = q + r := by
  calc
    _ = (p + p) + q + r := by abel
    _ = q + r := by simp

private theorem triple_ne_middle (p q r : Color) :
    p + q + r ≠ q ↔ p ≠ r := by
  revert p q r
  decide +kernel

/-- The unchanged lifting condition retains one common cursor value around
the whole cycle. Both exclusions are required at every original position. -/
theorem reverse_step_iff_cursor (x : Fin k → Color) (hnz : ∀ i, x i ≠ 0) :
    Step k x (reverseShift k x) ↔
      ∃ z : Color, ∀ i, z ≠ x i ∧ z ≠ x i + x (i - 1) := by
  constructor
  · intro step
    obtain ⟨a, ha, hout⟩ := (accepts_iff k _ _).mp step
    let cursor : Fin k → Color := fun i => a i + x i + x (i - 1)
    have constant : ∀ i, cursor i = cursor 0 := by
      apply cyclic_constant k
      intro i
      have out : a i + (x (i + 1) + a (i + 1)) = x (i - 1) :=
        (congrFun hout i).symm
      have pair : a i + x (i - 1) = x (i + 1) + a (i + 1) := by
        rw [← out, ← add_assoc, color_add_self, zero_add]
      dsimp only [cursor]
      rw [add_sub_cancel_right, add_comm (a (i + 1)) (x (i + 1)), ← pair]
      abel
    let z := cursor 0
    have form : ∀ i, a i = z + x i + x (i - 1) := by
      intro i
      calc
        a i = (a i + x i + x (i - 1)) + x i + x (i - 1) :=
          (cancel_tail _ _ _).symm
        _ = z + x i + x (i - 1) := by rw [show a i + x i + x (i - 1) = z from constant i]
    have bform : ∀ i, bColor k x a i = z + x i := by
      intro i
      simp only [bColor, form, add_sub_cancel_right]
      exact middle_cancel _ _ _
    refine ⟨z, fun i => ⟨?_, ?_⟩⟩
    · intro heq
      have := ha.b_ne_zero k i
      rw [bform, heq, color_add_self] at this
      exact this rfl
    · intro heq
      apply ha.a_ne_zero i
      rw [form, heq]
      calc
        _ = (x i + x i) + (x (i - 1) + x (i - 1)) := by abel
        _ = 0 := by simp
  · rintro ⟨z, hz⟩
    let a : Fin k → Color := fun i => z + x i + x (i - 1)
    have bform : ∀ i, bColor k x a i = z + x i := by
      intro i
      simp only [bColor, a, add_sub_cancel_right]
      exact middle_cancel _ _ _
    apply (accepts_iff k _ _).mpr
    refine ⟨a, ⟨hnz, ?_, ?_, ?_⟩, ?_⟩
    · intro i heq
      apply (hz i).2
      apply (add_eq_zero_iff_eq z (x i + x (i - 1))).mp
      simpa only [a, add_assoc] using heq
    · intro i
      exact (triple_ne_middle _ _ _).mpr (hz (i - 1)).1
    · intro i
      rw [bform]
      exact add_ne_left_of_ne_zero (hnz (i - 1))
    · funext i
      change x (i - 1) = a i + bColor k x a i
      rw [bform]
      exact (cancel_pair _ _ _).symm

private theorem other_nonzero (c : Color) : ∃ z : Color, z ≠ 0 ∧ z ≠ c := by
  revert c
  decide +kernel

/-- A one-port rewiring lifts unchanged precisely in these two cases.
The conclusion concerns actual proper ring colourings, at every width. -/
theorem reverse_step_iff (x : Fin k → Color) (hnz : ∀ i, x i ≠ 0) :
    Step k x (reverseShift k x) ↔
      (∃ c : Color, ∀ i, x i = c) ∨ CyclicProper k x := by
  rw [reverse_step_iff_cursor k x hnz]
  constructor
  · rintro ⟨z, hz⟩
    by_cases zero : z = 0
    · right
      intro i heq
      apply (hz i).2
      simp [zero, heq]
    · left
      have adjacent : ∀ i, x i = x (i - 1) := by
        intro i
        by_contra hne
        exact (hz i).2 (third_eq_add (hnz i) (hnz (i - 1)) zero hne
          (hz i).1.symm (hz (i - 1)).1.symm)
      refine ⟨x 0, cyclic_constant k x ?_⟩
      intro i
      simpa only [add_sub_cancel_right] using adjacent (i + 1)
  · rintro (⟨c, hc⟩ | proper)
    · obtain ⟨z, hz, hzc⟩ := other_nonzero c
      refine ⟨z, fun i => ⟨?_, ?_⟩⟩
      · simpa only [hc] using hzc
      · simpa only [hc, color_add_self] using hz
    · refine ⟨0, fun i => ⟨(hnz i).symm, ?_⟩⟩
      exact (add_ne_zero_of_ne (proper i)).symm

/-- A repeated-colour boundary using all three colours is an exact failed
unchanged input. It still leaves exterior repair as a separate possibility. -/
theorem doubled_three_colours_obstruction :
    let x : Fin 6 → Color := ![red, red, blue, blue, purple, purple]
    ¬ Step 6 x (reverseShift 6 x) := by
  dsimp only
  rw [reverse_step_iff 6 _ (by decide +kernel)]
  unfold CyclicProper
  decide +kernel

end Mettapedia.GraphTheory.FourColor.ZigzagRing
