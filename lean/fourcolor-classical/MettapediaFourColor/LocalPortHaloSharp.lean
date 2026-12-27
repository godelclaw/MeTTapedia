import MettapediaFourColor.LocalPortHaloDeficit

/-!
# Sharpness of the obstruction

When the rim length is divisible by three, the increasing
three-letter word closes. Both poles can have colour zero and
the disk lift then gives the optimum on every block.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Halo
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Ring
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open LowFaces EndPiece
variable {I : Type} {s : Equiv.Perm I} {i j : I}

open Place
variable {k : ℕ}

open FiniteAntiprism

def phase (a : ℕ) : Ink := LowFaces.palette ⟨a % 3,by omega⟩

theorem phase_ne {a b : ℕ} (h : a % 3 ≠ b % 3) : phase a ≠ phase b :=
  fun eq => h (congrArg Fin.val (LowFaces.distinct _ _ eq))

def word (n : ℕ) (b : Bool) (i : Fin (n + 5)) :=
  phase (2 * i.val + b.toNat)

theorem aligned (n : ℕ) (lap : (n + 5) % 3 = 0) :
    Belt (cycle n) (word n false) (word n true) := by
  have next (i : Fin (n + 5)) :
      ((cycle n) i).val = i.val + 1 ∨ (i.val + 1 = n + 5 ∧ ((cycle n) i).val = 0) := by
    have eq : ((cycle n) i).val = (i.val+1) % (n+5) := by
      simp [cycle,finRotate_apply,Fin.val_add]
    by_cases h : i.val + 1 = n + 5
    · exact .inr ⟨h,by rw [eq,h,Nat.mod_self]⟩
    exact .inl (eq.trans (Nat.mod_eq_of_lt (by omega)))
  constructor <;> intro i <;> unfold word <;> apply phase_ne <;>
    simp only [Bool.toNat_false,Bool.toNat_true] <;> have := next i <;> omega

theorem spread_zero {w : I → Ink} (h : Star s w 0) (a : Place I) :
    (if spread s w 0 a = 0 then 1 else 0 : ℕ) = center a := by
  cases a with
  | pole | x | r => simp [spread,center]
  | u i | y i | c i => simp [spread,center,h.spoke]
  | q i =>
    have e : spread s w 0 (q i) ≠ 0 := h.fill (.qr i)
    exact ite_eq_right e

theorem achieve (n k : ℕ) (lap : (n + 5) % 3 = 0) :
    ∃ w, Vertex.Proper (chain (cycle n) k) w ∧ onInk w 0 = takeSet := by
  let a := aligned n lap
  have stars (b : Bool) : Star (cycle n) (word n b) 0 :=
    ⟨by cases b <;> [exact a.top; exact a.bottom],
     fun i => by unfold word phase; exact LowFaces.avoids_zero _⟩
  have legal := together (h := fun _ => 0) stars a
  refine ⟨_,repeat_colour (no_fixed n) legal (fun _ _ => rfl) k,?_⟩
  funext v
  exact spread_zero (stars (project v).1) (project v).2

theorem criterion (n k : ℕ) :
    (∃ w, Vertex.Proper (chain (cycle n) k) w ∧
      ∃ d, (∑ v, onInk w d v) = ∑ v : Node k (Fin (n + 5)), takeSet v) ↔
      (n + 5) % 3 = 0 := by
  constructor
  · rintro ⟨w,ok,d,h⟩
    by_contra miss
    have b := deficit ok (no_fixed n) (full_lap n) miss d
    omega
  intro lap
  obtain ⟨w,h,e⟩ := achieve n k lap
  exact ⟨_,h,0,by rw [e]⟩
end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Halo
