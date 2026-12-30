import MettapediaFourColor.LocalPortSpinLadder

/-!
# The five sectors and their rotations
-/
namespace FourColor.Augment.Local.Port.Vertex.Spin
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Cube Loom

def cycle {V : Type} (f g : V → V) (a : ∀ i, g (f i) = i) (b : ∀ i, f (g i) = i) :
    Equiv.Perm V := ⟨f,g,a,b⟩

/-- Each ring consists of five sectors of equal width.
Adding three sectors and adding two are inverse. -/
def sector (offset size amount i : ℕ) :=
  offset + (i - offset) / (5 * size) * (5 * size) +
    ((i - offset) + amount * size) % (5 * size)

def baseShift (a : ℕ) (i : Base) : Base := Fin.ofNat 91
  (if i.val = 0 then 0 else if i.val < 6 then sector 1 1 a i.val
   else if i.val < 16 then sector 6 2 a i.val else sector 16 3 a i.val)
def shift (n : ℕ) [NeZero n] (a : ℕ) (i : Fin n) : Fin n := Fin.ofNat n (sector 0 3 a i.val)

def spinA : Equiv.Perm Base := cycle (baseShift 3) (baseShift 2)
  (by decide +kernel) (by decide +kernel)
def spinB : Equiv.Perm Cellar := cycle (shift 30 3) (shift 30 2)
  (by decide +kernel) (by decide +kernel)
def spinD : Equiv.Perm Band := cycle (shift 45 3) (shift 45 2)
  (by decide +kernel) (by decide +kernel)
def spinS : Equiv.Perm Seam := cycle (shift 15 3) (shift 15 2)
  (by decide +kernel) (by decide +kernel)

theorem spin_base : ∀ i, spinA (baseEnd i) = baseEnd (spinS i) := by decide +kernel
theorem spin_cell : ∀ i, spinB (cellEnd i) = cellEnd (spinS i) := by decide +kernel
theorem spin_start : ∀ i, spinD (start i) = start (spinS i) := by decide +kernel
theorem spin_later : ∀ i, spinD (later i) = later (spinB i) := by decide +kernel

variable {n : ℕ}

def spin (n : ℕ) : Equiv.Perm (Point n) :=
  (spinA.sumCongr ((Equiv.refl (Fin n)).prodCongr spinB)).optionCongr

theorem spin_foot (x : Base) : spin n (foot x) = foot (spinA x) := rfl
theorem spin_pole : spin n pole = pole := rfl
theorem spin_tile (j : Fin n) (x : Cellar) : spin n (tile j x) = tile j (spinB x) := rfl

theorem spin_seam (k : Fin (n + 1)) (x : Seam) :
    spin n (seam k x) = seam k (spinS x) := by
  induction k using Fin.cases with
  | zero => rw [seam_zero,spin_foot,spin_base,seam_zero]
  | succ j => rw [seam_next,spin_tile,spin_cell,seam_next]

theorem spin_window (k : Fin n) (x : Band) :
    spin n (window k x) = window k (spinD x) := by
  rcases split_band x with ⟨x,rfl⟩|⟨x,rfl⟩
  · rw [at_start,spin_start,at_start,spin_seam]
  · rw [at_later,spin_later,at_later,spin_tile]

end
end FourColor.Augment.Local.Port.Vertex.Spin
