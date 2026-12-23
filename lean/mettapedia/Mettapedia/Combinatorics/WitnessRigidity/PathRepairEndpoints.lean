import Mettapedia.Combinatorics.WitnessRigidity.PathRepairCapacity
import Mettapedia.Combinatorics.WitnessRigidity.PathRepairIsometry

/-!
# The initial and final retentions agree with both endpoints of the maximal segment
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PathRepair
open Finset
open scoped Classical
open JointTest LayerTransport DiagonalRepair ObservationLaw
variable {n m k b h : ℕ} {u v : DiagonalRepair.State n} {x y : Clock}


theorem per_entry (n : ℕ) (hk : 0 < k) : (k:ℝ) / ↑(entries n*k) = step n := by
  apply (div_eq_iff (size n hk).ne').mpr
  rw [Nat.cast_mul,← mul_assoc,mul_comm (step n),clear,one_mul]

theorem initial (n : ℕ) (hk : 0 < k) : realize n k 0 = segment n 0 := by
  have hp := per_entry n hk
  rw [Nat.cast_mul] at hp
  have hh (a) : inventory k 0 a = keep n a 0 := by
    funext w
    rcases w with ⟨l,c,t⟩
    by_cases hl : l = 0
    · subst l
      rw [low_keep]
      simp [inventory,stock,hp]
    rw [top_keep _ _ hl]
    simp [inventory,stock,hl]
  exact Prod.ext (hh _) (hh _)

theorem final (n : ℕ) (hk : 0 < k) :
    realize n k (full k) = segment n (step n) := by
  have hp := per_entry n hk
  rw [Nat.cast_mul] at hp
  have hh (a) : inventory k (full k) a = keep n a (step n) := by
    funext w
    rcases w with ⟨l,c,t⟩
    by_cases hl : l = 0
    · subst l
      rw [low_keep]
      by_cases he : c = a <;> simp [inventory,stock,full,finish,he,hp]
    rw [top_keep _ _ hl]
    by_cases he : c = a
    · simp only [inventory,stock,hl,he,↓reduceIte,full,finish,Int.cast_mul,Int.cast_natCast,
        Int.cast_pow,Int.cast_ofNat]
      rw [mul_comm,mul_div_assoc,per_entry n hk]
    simp [inventory,stock,hl,he]
  exact Prod.ext (hh _) (hh _)

end Mettapedia.Combinatorics.WitnessRigidity.PathRepair
