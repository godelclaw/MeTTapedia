import MettapediaFourColor.LocalPortFixedLegal

/-!
# A path of petals remembers the first and next colours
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

open Fin.NatCast
variable {n : ℕ} (L : Layout n (k + 1))

def petalMask (i : Fin (n + 5)) (b : Ink) :=
  away k (someOf (List.finRange (L.width i+1)) fun j => mark (L.slot i j.val) b)

/-- A segment of length m starts at a. Its next petal would have colour b. -/
def segment (c a : Ink) : ℕ → Ink → ℕ
  | 0, b => if b = a then full k else 0
  | m + 1, b => someOf (next c b) fun t =>
      segment c a m t &&& petalMask L (m : Fin (n + 5)) t

def fitting :=
  someOf palette fun c =>
  someOf (next c c) fun a => segment L c a (n + 5) a

def Chain (w : Word (k + 1)) (c a : Ink) (m : ℕ) (b : Ink) :=
  ∃ x : ℕ → Ink, x 0 = a ∧ x m = b ∧ ∀ i : ℕ, i < m →
    x i ≠ c ∧ x i ≠ x (i+1) ∧
    ∀ t : Fin (L.width (i : Fin (n + 5)) + 1), x i ≠ w (L.slot (i : Fin (n + 5)) t.val)

theorem read_petal {w : Word (k + 1)} (hw : Anchored w)
    (i : Fin (n + 5)) (b : Ink) :
    Seen (petalMask L i b) w ↔ ∀ r : Fin (L.width i+1), b ≠ w (L.slot i r.val) := by
  simp [petalMask,seen_away,seen_some,seen_mark hw,ne_eq,eq_comm]

theorem read_segment {w : Word (k + 1)} (hw : Anchored w) (c a : Ink) (m : ℕ) (b : Ink) :
    Seen (segment L c a m b) w → Chain L w c a m b := by
  induction m generalizing b with
  | zero =>
    intro h
    by_cases t : b = a
    · exact ⟨fun _ => a,rfl,t.symm,fun _ e => (Nat.not_lt_zero _ e).elim⟩
    simp [segment,t,Seen,Read] at h
  | succ m ih =>
    simp only [segment,seen_some,next,List.mem_filter,decide_eq_true_eq,contains,true_and,
      seen_and,read_petal L hw]
    rintro ⟨t,⟨hc,hb⟩,s,d⟩
    obtain ⟨x,l,r,e⟩ := ih t s
    let y := fun i => if i = m + 1 then b else x i
    have old {i} (h : i ≤ m) : y i = x i := ite_eq_right (by omega)
    have last : y (m+1) = b := ite_eq_left rfl
    refine ⟨y,(old (Nat.zero_le _)).trans l,last,?_⟩
    intro i hi
    rw [old (by omega)]
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|u
    · rw [r,last]
      exact ⟨hc,hb,d⟩
    rw [old (by omega)]
    exact e i u

end Fixed

end
end FourColor.Augment.Local.Port.Wheel.Parallel
