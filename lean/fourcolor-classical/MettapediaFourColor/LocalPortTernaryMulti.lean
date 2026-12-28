import MettapediaFourColor.LocalPortTernaryRepair
import MettapediaFourColor.LocalPortMultiArcRestore

/-!
# Exact colour requirements along the boundary of several openings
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
variable {n : ℕ} (keep : Fin (n+5) → Bool) (L : Layout n (k + 1))

def choice (i : Fin (n+5)) (b : Ink) :=
  if keep i then mark (MultiArc.pin keep L i) b else petalMask L i b

def allowed (w : Word (k+1)) (i : Fin (n+5)) (b : Ink) :=
  (keep i → b = w (MultiArc.pin keep L i)) ∧
  (keep i = false → ∀ r : Fin (L.width i+1), b ≠ w (L.slot i r.val))

theorem read_choice {w : Word (k+1)} (hw : Fixed.Anchored w) (ok : Proper w)
    (i : Fin (n+5)) (b : Ink) : Seen (choice keep L i b) w ↔ allowed keep L w i b := by
  cases h : keep i <;> simp [choice,allowed,h,read_petal L hw ok,seen_mark hw ok,eq_comm]

def MixedChain (w : Word (k + 1)) (c a : Ink) (m : ℕ) (b : Ink) :=
  ∃ x : ℕ → Ink, x 0 = a ∧ x m = b ∧ ∀ i : ℕ, i < m →
    x i ≠ c ∧ x i ≠ x (i+1) ∧ allowed keep L w i (x i)

def mixed (c a : Ink) : ℕ → Ink → ℕ
  | 0, b => if b = a then full k else 0
  | m + 1, b => someOf (Parallel.next c b) fun t =>
      mixed c a m t &&& choice keep L (m : Fin (n + 5)) t

def touching :=
  someOf palette fun c =>
  someOf (Parallel.next c c) fun a => mixed keep L c a (n + 5) a

theorem read_mixed {w : Word (k + 1)} (hw : Fixed.Anchored w) (ok : Proper w)
    (c a : Ink) (m : ℕ) (b : Ink) :
    Seen (mixed keep L c a m b) w → MixedChain keep L w c a m b := by
  induction m generalizing b with
  | zero =>
    intro h
    by_cases t : b = a
    · exact ⟨fun _ => a,rfl,t.symm,fun _ e => (Nat.not_lt_zero _ e).elim⟩
    simp [mixed,t,Seen,Read] at h
  | succ m ih =>
    simp only [mixed,seen_some,Parallel.next,List.mem_filter,decide_eq_true_eq,contains,true_and,
      seen_and,read_choice keep L hw ok]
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

omit [NeZero k] in
theorem close_mixed {w : Word (k + 1)} {a c : Ink}
    (chain : MixedChain keep L w c a (n + 5) a) : MultiArc.Ready keep L w := by
  obtain ⟨x,left,right,h⟩ := chain
  refine ⟨c,fun i => x i.val,?_⟩
  intro i
  obtain ⟨u,v,z⟩ := h i.val i.isLt
  have t : (i.val : Fin (n+5)) = i := by simp
  rw [t] at z
  have link : x (i+1).val = x (i.val + 1) := by
    rw [Fin.val_add_one]
    split
    · rename_i e
      rw [left]
      have r : i.val + 1 = n + 5 := by rw [e,Fin.val_last]
      rw [r,right]
    rfl
  exact ⟨u,fun e => v (e.trans link),z⟩

theorem touching_sound : Sound (MultiArc.Ready keep L) (touching keep L) := by
  intro w hw ok h
  simp only [touching,seen_some] at h
  obtain ⟨c,_,a,_,path⟩ := h
  exact stop (close_mixed keep L (read_mixed keep L hw ok c a (n + 5) a path))

theorem touching_repair (l : List ℕ)
    (test : check k (sweep k (touching keep L) l) = 0) : MultiArc.Solves keep L :=
  route (sweep_sound l (touching_sound keep L)) test

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
