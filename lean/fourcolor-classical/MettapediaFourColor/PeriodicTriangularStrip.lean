import MettapediaFourColor.TriangularStripFlux

/-!
# Repeating a jointly checked three-column strip

The certificate includes the diagonal edges between columns and the seam
from the last column to the first. Its literal colouring therefore repeats
to every length, with no new search and no independent boundary choices.
-/
namespace FourColor.PeriodicTriangularStrip
open TriangularColourFlux TriangularStripFlux

def Valid {width : ℕ} (p : Fin 3 → Fin (width+1) → Colour) : Prop :=
  (∀ x (y : Fin width), p x y.castSucc ≠ p x y.succ) ∧
  (∀ x y, p x y ≠ p (x+1) y) ∧
  (∀ x (y : Fin width), p x y.succ ≠ p (x+1) y.castSucc)

def index (x : ℕ) : Fin 3 := ⟨x%3,Nat.mod_lt _ (by decide)⟩

theorem index_succ (x : ℕ) : index (x+1) = index x + 1 := by
  apply Fin.ext
  change (x+1)%3 = (x%3+1)%3
  omega

def value {width : ℕ} (p : Fin 3 → Fin (width+1) → Colour) (x y : ℕ) : Colour :=
  p (index x) ⟨y%(width+1),Nat.mod_lt _ (by omega)⟩

def colouring {width : ℕ} (p : Fin 3 → Fin (width+1) → Colour)
    (checked : Valid p) (length : ℕ) : TriangularStripFlux.Colouring length width where
  value := value p
  vertical := by
    intro x _ y hy
    have left : (⟨y%(width+1),Nat.mod_lt _ (by omega)⟩ : Fin (width+1)) =
        (⟨y,hy⟩ : Fin width).castSucc := by apply Fin.ext; simp [Nat.mod_eq_of_lt (by omega : y < width+1)]
    have right : (⟨(y+1)%(width+1),Nat.mod_lt _ (by omega)⟩ : Fin (width+1)) =
        (⟨y,hy⟩ : Fin width).succ := by apply Fin.ext; simp [Nat.mod_eq_of_lt (by omega : y+1 < width+1)]
    simpa only [value,left,right] using checked.1 (index x) ⟨y,hy⟩
  horizontal := by
    intro x _ y _
    simpa only [value,index_succ] using checked.2.1 (index x) ⟨y%(width+1),Nat.mod_lt _ (by omega)⟩
  diagonal := by
    intro x _ y hy
    have left : (⟨y%(width+1),Nat.mod_lt _ (by omega)⟩ : Fin (width+1)) =
        (⟨y,hy⟩ : Fin width).castSucc := by apply Fin.ext; simp [Nat.mod_eq_of_lt (by omega : y < width+1)]
    have right : (⟨(y+1)%(width+1),Nat.mod_lt _ (by omega)⟩ : Fin (width+1)) =
        (⟨y,hy⟩ : Fin width).succ := by apply Fin.ext; simp [Nat.mod_eq_of_lt (by omega : y+1 < width+1)]
    simpa only [value,index_succ,left,right] using checked.2.2 (index x) ⟨y,hy⟩

end FourColor.PeriodicTriangularStrip
