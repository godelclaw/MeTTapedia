import MettapediaFourColor.LocalPortTwoRead

/-!
# The two regions of the quotient

One interval joins the two inner pins, the hub joins all the
remaining pinned slots. The region that begins on 656 has no
initial petal on the hub side. Its left endpoint uses the last
petal of the tail instead.
-/
namespace FourColor.Augment.Local.Port.Wheel.TwoRuns
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
set_option maxSynthPendingDepth 10

variable {n a b : ℕ}

def low (a : ℕ) := if a = 0 then 0 else 1
def high (a : ℕ) := if a = 0 then 2 else a

def label (a t : ℕ) : Bool := decide (low a ≤ t ∧ t ≤ high a)

def pin (m t : ℕ) : Option Bool :=
  if t = 1 ∨ t + 1 = m then some true else
  if t = 0 ∨ m ≤ t ∧ (t - m) % 2 = 0 then some false else none

def regions (n a : ℕ) : Partition n (n + 7) Bool :=
  ⟨false,fun i => label a i.val,fun j => pin (offset a) j.val⟩

private theorem pin_true {m : ℕ} (t : ℕ) :
    pin m t = some true ↔ t = 1 ∨ t + 1 = m := by
  unfold pin
  split_ifs <;> simp_all

private theorem pin_false {m : ℕ} (size : 4 ≤ m) (t : ℕ) :
    pin m t = some false ↔ t = 0 ∨ m ≤ t ∧ (t - m) % 2 = 0 := by
  unfold pin
  split_ifs <;> simp_all
  omega

variable (h : Shape (n + 5) a b)
include h

theorem limits :
    low a ≤ high a ∧ high a ≤ 3 ∧
    start a b (low a) ≤ 1 ∧ 1 ≤ start a b (low a + 1) ∧
    start a b (high a) ≤ offset a - 1 ∧ offset a - 1 ≤ start a b (high a + 1) ∧
    start a b (high a + 1) ≤ offset a := by
  obtain ⟨ab,_,e,_⟩ := h.range
  rcases e with rfl|rfl|rfl <;> norm_num [low,high,start,offset] <;> split_ifs <;> omega

theorem supportA (j : Fin (n + 7)) (p : (regions n a).pin j = some false) :
    ∃ i, (regions n a).petal i = false ∧ (shell n a b).Joined i j := by
  obtain ⟨lh,hr,_,_,_,_,lim⟩ := limits h
  rcases (pin_false h.range.2.2.2.1 j.val).mp p with e|⟨step,_⟩
  · let i : Index n := ⟨n + 4,by omega⟩
    refine ⟨i,?_,?_⟩
    · change label a (n + 4) = false
      simp [label,show ¬ n + 4 ≤ high a by omega]
    have eq : (start a b (n + 5) : Fin (n + 7)) = j := by
      apply Fin.ext
      rw [Fin.val_natCast,end_slot h,Nat.mod_self,e]
    rw [← eq]
    apply joins h
    · have step := advance h i
      change start a b (n + 4 + 1) = start a b i.val + _ at step
      exact (Nat.le_add_right _ (width a b i)).trans_eq step.symm
    exact le_rfl
  obtain ⟨i,t,ht,e⟩ := (Row.ordered (fits h)).covers j
  change t < width a b i at ht
  change (shell n a b).slot i t = j at e
  have large : high a < i.val := by
    by_contra! le
    have lt : start a b i.val + t < start a b (high a + 1) := by
      have mono := Row.mono (width (n := n) a b) (show i.val + 1 ≤ high a + 1 by omega)
      rw [count h _ (by omega),count h _ (by omega),advance h] at mono
      omega
    rw [slot h] at e
    have bound := h.range
    have v := congrArg Fin.val e
    rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)] at v
    omega
  exact ⟨i,show label a i.val = false by simp [label,large.not_ge],
    ⟨⟨t,by exact Nat.lt_succ_of_lt ht⟩,e⟩⟩

theorem supportB (j : Fin (n + 7)) (p : (regions n a).pin j = some true) :
    ∃ i, (regions n a).petal i = true ∧ (shell n a b).Joined i j := by
  obtain ⟨lh,hr,lo,hi,lo',hi',_⟩ := limits h
  have eq : (j.val : Fin (n + 7)) = j := by simp
  rcases (pin_true (m := offset a) j.val).mp p with e|e
  · refine ⟨⟨low a,by omega⟩,show label a (low a) = true by simp [label,lh],?_⟩
    rw [← eq,e]
    exact joins h _ _ lo hi
  refine ⟨⟨high a,by omega⟩,show label a (high a) = true by simp [label,lh],?_⟩
  rw [← eq,show j.val = offset a - 1 by omega]
  exact joins h _ _ lo' hi'

theorem valid : (regions n a).Valid (shell n a b) := by
  obtain ⟨_,_,_,size,sz,par⟩ := h.range
  obtain ⟨lh,hr,_⟩ := limits h
  refine ⟨?_,?_,?_,⟨0,false,(pin_false size _).mpr (.inl rfl)⟩⟩
  · intro j c p q
    have step : (j + 1).val = j.val + 1 ∨ ((j + 1).val = 0 ∧ j.val = n + 6) := by
      rw [Fin.val_add,Fin.val_one',Nat.add_mod_mod]
      by_cases last : j.val + 1 < n + 7
      · exact .inl (Nat.mod_eq_of_lt last)
      right
      rw [show j.val + 1 = n + 7 by omega,Nat.mod_self]
      exact ⟨rfl,by omega⟩
    cases c
    · have l := (pin_false size j.val).mp p
      have r := (pin_false size (j + 1).val).mp q
      omega
    have l := (pin_true (m := offset a) j.val).mp p
    have r := (pin_true (m := offset a) (j + 1).val).mp q
    omega
  · intro j c p
    cases c
    · exact supportA h j p
    exact supportB h j p
  · intro c ne
    cases c
    · exact (ne rfl).elim
    refine ⟨⟨⟨low a,by omega⟩,show label a (low a) = true by simp [label,lh],?_⟩,
      ⟨⟨4,by omega⟩,show label a 4 ≠ true by simp [label,show ¬ 4 ≤ high a by omega]⟩⟩
    intro i atB ne
    change label a i.val = true at atB
    simp only [label,decide_eq_true_eq] at atB
    have diff : i.val ≠ low a := fun e => ne (Fin.ext e)
    have pos : 0 < i.val := by omega
    refine ⟨pos,?_⟩
    change label a (i - 1).val = true
    rw [Fin.val_sub_one_of_ne_zero (show i ≠ 0 from fun e => by simp [e] at pos)]
    simp only [label,decide_eq_true_eq]
    omega

theorem solve : (regions n a).Solves (shell n a b) := by
  intro w proper entry
  apply FourColor.Augment.Local.Port.Dual.stop
  apply ready h
  obtain ⟨_,_,_,size,sz,_⟩ := h.range
  apply Shape.paint h
  · intro j
    rw [Nat.cast_add,Nat.cast_one]
    exact proper _
  · apply entry _ _ true
    · change pin (offset a) ((_ : ℕ) : Fin (n + 7)).val = _
      rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
      exact (pin_true _).mpr (.inr (by omega))
    change pin (offset a) ((1 : ℕ) : Fin (n + 7)).val = _
    rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
    exact (pin_true _).mpr (.inl rfl)
  intro j lo hi even
  by_cases e : j = n + 7
  · simp [e]
  apply entry _ _ false
  · change pin (offset a) (j : Fin (n + 7)).val = _
    rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
    exact (pin_false size _).mpr (.inr ⟨lo,even⟩)
  exact (pin_false size _).mpr (.inl rfl)

end
end FourColor.Augment.Local.Port.Wheel.TwoRuns
