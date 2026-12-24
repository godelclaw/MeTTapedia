import MettapediaFourColor.LocalPortRibbonCut

/-!
# Installing a path into the wheel

Petal zero is the unpaired five. Petal one is the following six.
The remaining n + 3 petals each have one free position. A pair of
fives can use the same free position. The order condition says
that every slot of one petal precedes or coincides with the free
position of every later petal. The last petal can wrap to zero.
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

abbrev index (i : ℕ) (hi : i < n + 3) : Index n := ⟨i + 2, by omega⟩

structure Arch (L : Layout n k) (T : Set (Fin k)) (r : ℕ → Fin k) : Prop where
  length : 4 ≤ k
  marks : (0 : Fin k) ∈ T ∧ (1 : Fin k) ∉ T ∧ (2 : Fin k) ∉ T ∧ (3 : Fin k) ∈ T
  first : ∀ l, L.Joined 0 l → l = 0 ∨ l = 1
  second : ∀ l, L.Joined 1 l → l = 1 ∨ l = 2 ∨ l = 3
  later : ∀ i < n + 3, (3 : Fin k) < r i
  open_slot : ∀ i < n + 3, r i ∉ T
  slots : ∀ (i) (hi : i < n + 3) l, L.Joined (index i hi) l → l = r i ∨ l ∈ T
  order : ∀ (i) (hi : i < n + 3) l, L.Joined (index i hi) l →
    ∀ t, i < t → t < n + 3 → 1 < l ∧ l ≤ r t

structure Band (L : Layout n k) (T : Set (Fin k)) (r : ℕ → Fin k) : Prop
    extends Arch L T r where
  even : (n + 3) % 2 = 0

variable {L : Layout n k} {T : Set (Fin k)} {r : ℕ → Fin k} {w : Word k}
  {a x : ℕ → Ink} {u v : Ink}

theorem install (b : Arch L T r) (path : Run (n + 3) a x)
    (link : u ≠ x 0) (last : x (n + 3) ≠ u) (live : u ≠ 0)
    (small : u ≠ w 0 ∧ u ≠ w 1)
    (large : x 0 ≠ w 1 ∧ x 0 ≠ w 2 ∧ x 0 ≠ w 3)
    (off : ∀ i (hi : i < n + 3) l, L.Joined (index i hi) l → x (i + 1) ≠ w l) : L.Ready w := by
  let c := fun j : Index n => if j.val = 0 then u else x (j.val-1)
  have read (i : ℕ) (h : i + 1 < n+5) : c ⟨i + 1,h⟩ = x i := by simp [c]
  have zero : c 0 = u := by simp [c]
  have one : c 1 = x 0 := read 0 (by omega)
  refine ⟨0,c,?_⟩
  intro j
  by_cases z : j.val = 0
  · have eq : j = 0 := Fin.ext z
    subst j
    rw [zero,zero_add,one]
    refine ⟨live,link,fun l => ?_⟩
    rcases b.first _ ⟨l,rfl⟩ with e|e
    · rw [e]; exact small.1
    rw [e]; exact small.2
  by_cases z1 : j.val = 1
  · have eq : j = 1 := Fin.ext (by rw [Fin.val_one',Nat.mod_eq_of_lt (by omega),z1])
    subst j
    have pos : c (1+1) = x 1 := by
      have t : (1 : Index n) + 1 = ⟨1+1,by omega⟩ := by
        apply Fin.ext
        simp only [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < n+5 by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      rw [t,read]
    rw [one,pos]
    refine ⟨path.live 0 (by omega),path.next 0 (by omega),fun l => ?_⟩
    rcases b.second _ ⟨l,rfl⟩ with e|e|e
    · rw [e]; exact large.1
    · rw [e]; exact large.2.1
    rw [e]; exact large.2.2
  let i := j.val-2
  have hi : i < n + 3 := by unfold i; omega
  have eq : j = index i hi := Fin.ext (by simp only [i]; omega)
  have cur : c j = x (i + 1) := by
    rw [eq]
    exact read (i + 1) (by omega)
  rw [cur]
  refine ⟨path.live _ hi,?_,?_⟩
  · by_cases final : i + 1 = n + 3
    · have wrap : j+1 = 0 := by
        apply Fin.ext
        rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < n+5 by omega),
          show j.val + 1 = n+5 by unfold i at final; omega,Nat.mod_self,Fin.val_zero]
      rw [wrap,zero,final]; exact last
    have step : j+1 = ⟨i + 2 + 1,by omega⟩ := by
      apply Fin.ext
      rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < n+5 by omega),
        Nat.mod_eq_of_lt (by unfold i at *; omega)]
      unfold i; simp only; omega
    rw [step,read]
    exact path.next _ (by omega)
  intro l
  exact off i hi _ (eq ▸ show L.Joined j (L.slot j l.val) from ⟨l,rfl⟩)

end
end FourColor.Augment.Local.Port.Wheel.Ribbon
