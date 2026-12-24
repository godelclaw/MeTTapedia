import MettapediaFourColor.LocalPortRibbonRepair
import MettapediaFourColor.LocalPortRow

/-!
# Recognizing the path from the ordered degrees

Start with a five and a six. Read each remaining six as a block
of width two, and read two consecutive fives as another such
block. A six must start at an odd position and the final length
must be odd. These parity tests say exactly that no unmatched
five is left in the remaining runs.
-/
namespace FourColor.Augment.Local.Port.Wheel.Ribbon
open Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {n k : ℕ} [NeZero k]
open Fin.NatCast
open EvenWheelBoundaryReading (Index)
open Row

def marks (k : ℕ) : Set (Fin k) := {i | i.val = 0 ∨ (3 ≤ i.val ∧ i.val % 2 = 1)}

theorem spaced (wide : 4 ≤ k) (odd : k % 2 = 1) : Layout.Spaced (marks k) := by
  intro i hi h
  change i.val = 0 ∨ (3 ≤ i.val ∧ i.val % 2 = 1) at hi
  change (i+1).val = 0 ∨ (3 ≤ (i+1).val ∧ (i+1).val % 2 = 1) at h
  have two : 1 < k := by omega
  rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt two] at h
  by_cases wrap : i.val + 1 = k
  · omega
  rw [Nat.mod_eq_of_lt (by omega)] at h
  omega

structure Shape (u : Index n → ℕ) (k : ℕ) : Prop where
  fits : Row.Fits u k
  odd : k % 2 = 1
  five : u 0 = 1
  six : u 1 = 2
  blocks : ∀ i : Index n, 2 ≤ i.val → (u i = 1 ∨ (u i = 2 ∧ Row.count u i.val % 2 = 1))

structure Profile (u : Index n → ℕ) (k : ℕ) : Prop extends Shape u k where
  even : (n + 3) % 2 = 0

variable {u : Index n → ℕ} (p : Shape u k)

def pick (u : Index n → ℕ) (k : ℕ) [NeZero k] (i : ℕ) : Fin k :=
  if hi : i < n + 3 then
    ((Row.count u (index i hi).val + Row.count u (index i hi).val % 2 : ℕ) : Fin k)
  else 0

omit [NeZero k] in
include p in
theorem starts : Row.count u 1 = 1 ∧ Row.count u 2 = 3 ∧ 4 ≤ k := by
  have one : Row.count u 1 = 1 := by
    simpa only [Fin.val_zero,Row.first,p.five] using Row.next u 0
  have two : Row.count u 2 = 3 := by
    have eq := Row.next u 1
    rw [Fin.val_one',Nat.mod_eq_of_lt (by omega),one,p.six] at eq
    exact eq
  have near := p.fits.room (index 0 (by omega))
  change Row.count u 2 + _ ≤ k at near
  have large := p.fits.pos (index 0 (by omega))
  exact ⟨one,two,by omega⟩

include p in
theorem position (i : ℕ) (hi : i < n + 3) :
    let j := index i hi
    let a := Row.count u j.val
    3 ≤ a ∧ (pick u k i).val = a + a % 2 := by
  let j := index i hi
  have lo : 2 ≤ j.val := by simp [j]
  have early : 3 ≤ Row.count u j.val := (starts p).2.1 ▸ Row.mono u lo
  have room := p.fits.room j
  have pos := p.fits.pos j
  have odd := p.odd
  refine ⟨early,?_⟩
  rw [pick,dite_eq_left hi]
  exact Nat.mod_eq_of_lt (by change Row.count u j.val + Row.count u j.val % 2 < k; omega)

include p in
theorem mark_slots (i : ℕ) (hi : i < n + 3) (l : Fin k)
    (h : (shell u k).Joined (index i hi) l) : l = pick u k i ∨ l ∈ marks k := by
  let j := index i hi
  obtain ⟨a,rfl⟩ := h
  have lo : 2 ≤ j.val := by simp [j]
  have bound : a.val ≤ u j := Nat.le_of_lt_succ a.isLt
  have room := p.fits.room j
  have cases := p.blocks j lo
  obtain ⟨early,read⟩ := position p i hi
  change 3 ≤ Row.count u j.val at early
  change (pick u k i).val = Row.count u j.val + Row.count u j.val % 2 at read
  rw [Row.slot]
  change ((Row.count u j.val + a.val : ℕ) : Fin k) = _ ∨ _
  by_cases wrap : Row.count u j.val + a.val = k
  · right
    exact Or.inl (show (Row.count u j.val + a.val) % k = 0 by rw [wrap,Nat.mod_self])
  have atSlot : (((Row.count u j.val + a.val : ℕ) : Fin k)).val = Row.count u j.val + a.val :=
    Nat.mod_eq_of_lt (by omega)
  by_cases even : (Row.count u j.val + a.val) % 2 = 0
  · left; apply Fin.ext; rw [atSlot,read]; omega
  right
  exact Or.inr (by rw [atSlot]; omega)

include p in
theorem read_arch : Arch (shell u k) (marks k) (pick u k) := by
  obtain ⟨one,_,len⟩ := starts p
  have val1 : (1 : Fin k).val = 1 := by rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)]
  have val2 : (2 : Fin k).val = 2 := Nat.mod_eq_of_lt (show 2 < k by omega)
  have val3 : (3 : Fin k).val = 3 := Nat.mod_eq_of_lt (show 3 < k by omega)
  refine ⟨len,?_,?_,?_,?_,?_,mark_slots p,?_⟩
  · have atMark (i : Fin k) : i ∈ marks k ↔ i.val = 0 ∨ (3 ≤ i.val ∧ i.val % 2 = 1) := Iff.rfl
    simp only [atMark, Fin.val_zero,val1,val2,val3]
    decide +kernel
  · rintro l ⟨a,rfl⟩
    have small : a.val < u 0 + 1 := a.isLt
    rw [p.five] at small
    rw [Row.slot,Fin.val_zero,Row.first,zero_add]
    rcases (show a.val = 0 ∨ a.val = 1 by omega) with eq|eq <;> simp [eq]
  · rintro l ⟨a,rfl⟩
    have small : a.val < u 1 + 1 := a.isLt
    rw [p.six] at small
    rw [Row.slot,Fin.val_one',Nat.mod_eq_of_lt (by omega),one]
    rcases (show a.val = 0 ∨ a.val = 1 ∨ a.val = 2 by omega) with eq|eq|eq <;>
      rw [eq] <;> norm_num
  · intro i hi
    obtain ⟨lo,read⟩ := position p i hi
    omega
  · intro i hi
    obtain ⟨lo,read⟩ := position p i hi
    change ¬ ((pick u k i).val = 0 ∨
      (3 ≤ (pick u k i).val ∧ (pick u k i).val % 2 = 1))
    rw [read]
    omega
  rintro i hi l ⟨a,rfl⟩ t it ht
  have cmp : index i hi < index t ht := by
    change i+2 < t+2
    omega
  have bound := Row.before (u := u) cmp
  have room := p.fits.room (index t ht)
  have pos := p.fits.pos (index t ht)
  have cover : a.val ≤ u (index i hi) := Nat.le_of_lt_succ a.isLt
  have early := (position p i hi).1
  have later := (position p t ht).2
  rw [Row.slot]
  have eq : (((Row.count u (index i hi).val + a.val : ℕ) : Fin k)).val =
      Row.count u (index i hi).val + a.val := Nat.mod_eq_of_lt (by omega)
  omega

theorem read_band (q : Profile u k) : Band (shell u k) (marks k) (pick u k) :=
  ⟨read_arch q.toShape,q.even⟩

end
end FourColor.Augment.Local.Port.Wheel.Ribbon
