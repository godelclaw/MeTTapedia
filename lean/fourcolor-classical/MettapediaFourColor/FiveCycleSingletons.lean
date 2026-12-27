import MettapediaFourColor.KempeChromogramMatching
import MettapediaFourColor.KempeBoundaryFan

/-!
# A pentagonal trace as a pair of singleton positions
-/
namespace FourColor.FiveCycleChoice

open Color KempeBoundarySplit KempeMatchingChromogram
open Fin.NatCast Fin.CommRing

/-- The two singleton differences have been named 1 and 2.
The other three differences are all 3. -/
def paint (i j k : Fin 5) : Color :=
  if k = i then c1 else if k = j then c2 else c3

def word (i j : Fin 5) := List.ofFn (paint i j)

def A (P : List Color → Prop) (i : Fin 5) : Prop := P (word (i-1) i)
def B (P : List Color → Prop) (i : Fin 5) : Prop := P (word (i-2) (i+1))

theorem reverse_pair {P : List Color → Prop} (closed : KempeClosed P)
    {i j : Fin 5} (ne : i ≠ j) : P (word i j) ↔ P (word j i) := by
  have swap : ∀ a b : Fin 5, a ≠ b → (word a b).map EdgePerm.e213 = word b a := by decide
  constructor
  · intro h
    exact (swap i j ne) ▸ (closed _ h).1 EdgePerm.e213
  · intro h
    exact (swap j i ne.symm) ▸ (closed _ h).1 EdgePerm.e213

theorem translate (P : List Color → Prop) (i j : Fin 5) :
    KempeBoundaryFan.Rotate P i.val (word 0 j) ↔ P (word i (i+j)) := by
  have shift : ∀ a b : Fin 5, (word a (a+b)).rotate a.val = word 0 b := by decide
  constructor
  · rintro ⟨es,eq,h⟩
    rwa [List.rotate_injective i.val (eq.trans (shift i j).symm)] at h
  · exact fun h => ⟨_,shift i j,h⟩

private theorem forced (m : Fin 5 → Fin 5) (inv : Function.Involutive m)
    (fixed : ∀ x, m x = x ↔ x = 0) {a b c d : Fin 5}
    (other : ∀ x, x = 0 ∨ x = a ∨ x = b ∨ x = c ∨ x = d)
    (ca : c ≠ a) (cb : c ≠ b) (nz : c ≠ 0) (ab : m a = b) : m c = d := by
  rcases other (m c) with zero | x | x | x | x
  · exact (nz (inv.injective (zero.trans ((fixed 0).mpr rfl).symm))).elim
  · have eq := inv c
    rw [x,ab] at eq
    exact (cb eq.symm).elim
  · exact (ca (inv.injective (x.trans ab.symm))).elim
  · exact (nz ((fixed c).mp x)).elim
  exact x

/-- After fixing position zero, the four other positions are matched
across the odd/even partition. The two opposite chords would cross. -/
theorem parity (m : Fin 5 → Fin 5) (inv : Function.Involutive m)
    (planar : Noncrossing m) (fixed : ∀ x, m x = x ↔ x = 0) :
    (m 1 = 2 ∨ m 1 = 4) ∧ (m 2 = 1 ∨ m 2 = 3) ∧
    (m 3 = 2 ∨ m 3 = 4) ∧ (m 4 = 1 ∨ m 4 = 3) := by
  have free : m 1 ≠ 1 := fun h => (by decide : (1 : Fin 5) ≠ 0) ((fixed 1).mp h)
  have nonzero : m 1 ≠ 0 := fun h => (by decide : (1 : Fin 5) ≠ 0)
    (inv.injective (h.trans ((fixed 0).mpr rfl).symm))
  have choices : ∀ i : Fin 5, i ≠ 0 → i ≠ 1 → i = 2 ∨ i = 3 ∨ i = 4 := by decide
  rcases choices _ nonzero free with x | x | x
  · have y : m 3 = 4 := forced m inv fixed (by decide) (by decide) (by decide) (by decide) x
    exact ⟨.inl x,.inl (x ▸ inv 1),.inr y,.inr (y ▸ inv 3)⟩
  · have y : m 2 = 4 := forced m inv fixed (by decide) (by decide) (by decide) (by decide) x
    have cross := planar 1 2
    rw [x,y] at cross
    exact (cross (by decide)).elim
  · have y : m 2 = 3 := forced m inv fixed (by decide) (by decide) (by decide) (by decide) x
    exact ⟨.inr x,.inr y,.inl (y ▸ inv 2),.inl (x ▸ inv 1)⟩

end FourColor.FiveCycleChoice
