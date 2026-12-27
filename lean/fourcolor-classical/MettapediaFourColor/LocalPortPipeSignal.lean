import MettapediaFourColor.LocalFourPort

/-!
# Propagation on a cylindrical strip

Open the spoke between positions zero on the 5- and 11-cycles. The
remaining four spokes meet even positions on the 11-cycle. Six wires
leave the other positions, including the consecutive pair 9 and 10.
Each intervening 12-cycle has two edges per column. The last six wires
meet a 6-cycle. Edge names include both arms of each open end.

Conservation at every surviving vertex suffices for the propagation
argument. There is no restriction on the intermediate port words.
-/
namespace FourColor.Augment.Local.Port.Pipe
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

abbrev Column := Fin 6
abbrev Mouth := Fin 4

def intake (i : Mouth) : Fin 11 := ⟨2*i.val+2, by omega⟩
def outlet (i : Column) : Fin 11 := ⟨min (2*i.val+1) 10, by omega⟩

structure Rows (n : ℕ) (X : Type) where
  pent : Fin 5 → X
  link : Mouth → X
  turn : Fin 11 → X
  wire : Fin (n + 1) → Column → X
  right : Fin n → Column → X
  left : Fin n → Column → X
  top : Column → X

abbrev Field (n : ℕ) := Rows n Ink

structure Fork (x y z : Ink) : Prop where
  live : x ≠ 0
  back : y ≠ 0
  next : z ≠ 0
  sum : x + (y + z) = 0

variable {n : ℕ} {f g : Field n} {a b c d : Ink}

theorem Fork.eq (t : Fork a b c) : a = b + c :=
  (ink_zero _ _).mp t.sum

theorem Fork.first (t : Fork a b c) : b ≠ a := by
  intro h
  have z := t.sum
  rw [h,← add_assoc,ink_twice,zero_add] at z
  exact t.next z

theorem Fork.last (t : Fork a b c) : c ≠ a := by
  intro h
  have z := t.sum
  rw [add_comm b,h,← add_assoc,ink_twice,zero_add] at z
  exact t.back z

theorem Fork.missing (t : Fork a b c) (hd : d ≠ 0) (hb : b ≠ d) (hc : c ≠ d) :
    a = d := by
  rw [t.eq]
  exact (show ∀ y z w : Ink, y + z ≠ 0 → y ≠ 0 → z ≠ 0 → w ≠ 0 → y ≠ w →
    z ≠ w → y + z = w by decide +kernel) _ _ _ (t.eq ▸ t.live) t.back t.next hd hb hc

structure Legal (f : Field n) : Prop where
  inner : ∀ i : Fin 4, Fork (f.link i) (f.pent i.castSucc) (f.pent i.succ)
  front : ∀ i, Fork (f.link i) (f.turn (intake i - 1)) (f.turn (intake i))
  outer : ∀ i, Fork (f.wire 0 i) (f.turn (outlet i - 1)) (f.turn (outlet i))
  down : ∀ j : Fin n, ∀ i, Fork (f.wire j.castSucc i) (f.left j (i-1)) (f.right j i)
  up : ∀ j : Fin n, ∀ i, Fork (f.wire j.succ i) (f.right j i) (f.left j i)
  cap : ∀ i, Fork (f.wire (Fin.last n) i) (f.top (i-1)) (f.top i)

def Solid (f : Field n) (a : Ink) := ∀ j i, f.wire j i = a

def Exit (f : Field n) := f.pent 0 ≠ f.pent 4 ∧ f.turn 0 ≠ f.turn 10

theorem Legal.pass (h : Legal f) (j : Fin n) :
    (∀ i, f.wire j.castSucc i = a) ↔ (∀ i, f.wire j.succ i = a) := by
  constructor
  · intro w i
    have l := h.down j (i+1)
    rw [add_sub_cancel_right] at l
    exact (h.up j i).missing (w i ▸ (h.down j i).live)
      ((w i) ▸ (h.down j i).last) ((w (i+1)) ▸ l.first)
  intro w i
  exact (h.down j i).missing (w i ▸ (h.up j i).live)
    ((w (i-1)) ▸ (h.up j (i-1)).last) ((w i) ▸ (h.up j i).first)

theorem Legal.propagate (h : Legal f) (j : Fin (n + 1)) (w : ∀ i, f.wire j i = a) :
    Solid f a := by
  have all (r : Fin (n + 1)) : (∀ i, f.wire r i = a) ↔ ∀ i, f.wire 0 i = a := by
    induction r using Fin.induction with
    | zero => rfl
    | succ k ih => exact (h.pass k).symm.trans ih
  exact fun r => (all r).mpr ((all j).mp w)

theorem Legal.links (h : Legal f) (s : Solid f a) : ∀ i, f.link i = a := by
  have u (i) := (h.outer i).first
  have v (i) := (h.outer i).last
  simp only [s 0] at u v
  intro i
  apply (h.front i).missing (s 0 0 ▸ (h.outer 0).live)
  · exact (show ∀ i : Mouth, outlet ⟨i.val,by omega⟩ = intake i - 1 by
      decide +kernel) i ▸ v ⟨i.val,by omega⟩
  have e : outlet ⟨i.val+1,by omega⟩ - 1 = intake i :=
    (show ∀ i : Mouth, outlet ⟨i.val+1,by omega⟩ - 1 = intake i by decide +kernel) i
  rw [← e]
  exact u _

theorem Legal.closed (h : Legal f) (s : ∀ i, f.link i = a) :
    f.pent 0 = f.pent 4 := by
  have t (i : Fin 4) : f.pent i.castSucc = a + f.pent i.succ := by
    have u := (h.inner i).sum
    rw [s,add_comm (f.pent i.castSucc),← add_assoc,ink_zero] at u
    exact u.symm
  calc
    _ = a + f.pent 1 := t 0
    _ = a + (a + f.pent 2) := by rw [show f.pent 1 = a + f.pent 2 from t 1]
    _ = f.pent 2 := by rw [← add_assoc,ink_twice,zero_add]
    _ = a + f.pent 3 := t 2
    _ = a + (a + f.pent 4) := by rw [show f.pent 3 = a + f.pent 4 from t 3]
    _ = f.pent 4 := by rw [← add_assoc,ink_twice,zero_add]

theorem Legal.no_exit (h : Legal f) (s : Solid f a) : ¬Exit f :=
  fun e => e.1 (h.closed (h.links s))

end
end FourColor.Augment.Local.Port.Pipe
