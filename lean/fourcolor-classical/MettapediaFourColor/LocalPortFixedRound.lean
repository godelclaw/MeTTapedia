import MettapediaFourColor.LocalPortFixedJoint

/-!
# Pulling back a complete round with a fixed boundary edge
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {k : ℕ} [NeZero k]

namespace Fixed

def turn (a : Ink) (i : Fin (k + 1)) :=
  (mark i 0 ||| mark i a) ^^^ (mark (i+1) 0 ||| mark (i+1) a)

theorem seen_turn (w : Word (k + 1)) (hw : Anchored w) (a : Ink) (ha : a ≠ 0) (i : Fin (k + 1)) :
    Seen (turn a i) w ↔ Turn w a i := by
  have xb (s t : ℕ) : Seen (s ^^^ t) w ↔ ¬ (Seen s w ↔ Seen t w) := by
    unfold Seen Read
    rw [Nat.testBit_xor]
    cases (s.testBit (addr (front w))) <;> cases (t.testBit (addr (front w))) <;> decide
  simp only [turn,xb,seen_or,seen_mark hw,Turn]
  exact (show ∀ x y a : Ink, a ≠ 0 → ((¬ (x = 0 ∨ x = a ↔ y = 0 ∨ y = a)) ↔
    bit a x ≠ bit a y) by decide +kernel) _ _ _ ha

def ask (s : Axis) (m : ℕ) (i : Fin (k + 1)) :=
  turn s.1 i &&& allOf k (List.finRange (k + 1)) fun j =>
    if i = j then full k else away k (turn s.1 j) ||| answer s i j m

def expand (k m : ℕ) [NeZero k] :=
  m ||| someOf axes (fun s => someOf (List.finRange (k + 1)) (ask s m))

def grow (k m : ℕ) [NeZero k] : ℕ → ℕ
  | 0 => m
  | n+1 => expand k (grow k m n)

def Sound (P : Word (k + 1) → Prop) (m : ℕ) :=
  ∀ w, Anchored w → Seen m w → Reaches P w

variable {P : Word (k + 1) → Prop} {m : ℕ}

theorem ask_sound (prior : Sound P m) (w : Word (k + 1)) (hw : Anchored w)
    {s : Axis} (h : s ∈ axes) {i : Fin (k + 1)} (yes : Seen (ask s m i) w) : Reaches P w := by
  have nz := (pairs s h).1
  rw [ask,seen_and,seen_turn w hw _ nz,seen_all] at yes
  intro W finite H z disk p hp read
  obtain ⟨j,ne,y,b⟩ := disk p s.1 i (read.symm ▸ yes.1)
  have pick := yes.2 j (List.mem_finRange _)
  rw [ite_eq_right ne.symm,seen_or,seen_away,seen_turn w hw _ nz] at pick
  have at_j : Turn w s.1 j := read ▸ y
  obtain ⟨t,zero,mem,fits⟩ := answer_sound hw h yes.1 at_j (pick.resolve_left (not_not.mpr at_j))
  obtain ⟨q,r,e⟩ := Dual.realize (t := t) hp nz b b (read.symm ▸ fits)
  obtain ⟨u,path,done⟩ := prior t zero mem disk q (Vertex.route_proper hp r) e
  exact ⟨u,r.trans path,done⟩

theorem grow_sound (prior : Sound P m) (n) : Sound P (grow k m n) := by
  induction n with
  | zero => exact prior
  | succ n ih =>
    intro w hw r
    rw [grow,expand,seen_or,seen_some] at r
    rcases r with r|⟨s,h,yes⟩
    · exact ih _ hw r
    obtain ⟨i,_,v⟩ := (seen_some _ _ _).mp yes
    exact ask_sound ih _ hw h v

end Fixed

end
end FourColor.Augment.Local.Port.Wheel.Parallel
