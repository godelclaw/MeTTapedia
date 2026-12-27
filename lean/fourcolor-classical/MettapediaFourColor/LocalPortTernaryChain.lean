import MettapediaFourColor.LocalPortTernarySweep

/-!
# Petal chains in the new coordinates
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

open Fin.NatCast
variable {n : ℕ} (L : Layout n (k + 1))

def petalMask (i : Fin (n + 5)) (b : Ink) :=
  away k (someOf (List.finRange (L.width i+1)) fun j => mark (L.slot i j.val) b)

/-- A segment of length m starts at a. Its next petal would have colour b. -/
def segment (c a : Ink) : ℕ → Ink → ℕ
  | 0, b => if b = a then full k else 0
  | m + 1, b => someOf (Parallel.next c b) fun t =>
      segment c a m t &&& petalMask L (m : Fin (n + 5)) t

def fitting :=
  someOf palette fun c =>
  someOf (Parallel.next c c) fun a => segment L c a (n + 5) a

theorem read_petal {w : Word (k + 1)} (hw : Fixed.Anchored w) (ok : Proper w)
    (i : Fin (n + 5)) (b : Ink) :
    Seen (petalMask L i b) w ↔ ∀ r : Fin (L.width i+1), b ≠ w (L.slot i r.val) := by
  simp [petalMask,seen_away,seen_some,seen_mark hw ok,ne_eq,eq_comm]

theorem read_segment {w : Word (k + 1)} (hw : Fixed.Anchored w) (ok : Proper w)
    (c a : Ink) (m : ℕ) (b : Ink) :
    Seen (segment L c a m b) w → Fixed.Chain L w c a m b := by
  induction m generalizing b with
  | zero =>
    intro h
    by_cases t : b = a
    · exact ⟨fun _ => a,rfl,t.symm,fun _ e => (Nat.not_lt_zero _ e).elim⟩
    simp [segment,t,Seen,Read] at h
  | succ m ih =>
    simp only [segment,seen_some,Parallel.next,List.mem_filter,decide_eq_true_eq,contains,true_and,
      seen_and,read_petal L hw ok]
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

theorem fitting_sound : Sound L.Ready (fitting L) := by
  intro w hw ok h
  simp only [fitting,seen_some] at h
  obtain ⟨c,_,a,_,path⟩ := h
  exact stop (Fixed.close_chain L (read_segment L hw ok c a (n + 5) a path))

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
