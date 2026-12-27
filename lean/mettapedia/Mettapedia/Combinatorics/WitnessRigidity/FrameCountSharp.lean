import Mettapedia.Combinatorics.WitnessRigidity.FrameCountMaximum

/-!
# Maximal support is equivalent to independent tests
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FrameCount
open Finset Submodule Module
open scoped Classical

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [Fintype V] {k n : ℕ}

noncomputable section

theorem sharp (f : Fin k → V →ₗ[K] K) (dim : finrank K V = n) (room : k ≤ n) :
    count f ≤ peak (Fintype.card K) n k ∧
    (count f = peak (Fintype.card K) n k ↔ Free f) := by
  have a : (1:ℚ) < Fintype.card K := by
    exact_mod_cast Fintype.one_lt_card
  induction k generalizing V n with
  | zero =>
    rw [empty,peak]
    exact ⟨le_rfl,iff_of_true rfl (fun _ => ⟨0,fun i => i.elim0⟩)⟩
  | succ k ih =>
    let g := f 0
    let t : Fin k → V →ₗ[K] K := Fin.tail f
    have e : f = Fin.cons g t := (Fin.cons_self_tail f).symm
    rw [e,free_iff]
    by_cases h : g = 0
    · rw [h,zero_first]
      have p := peak_pos a room
      exact ⟨p.le,iff_of_false p.ne (fun b => b.1 rfl)⟩
    have cd : finrank K (LinearMap.ker g) = n - 1 := by
      have u := codim h
      omega
    obtain ⟨x,b⟩ := ih t dim (by omega)
    obtain ⟨y,c⟩ := ih (restrictTo g t) cd (by omega)
    have r := recurrence h t
    rw [Module.card_eq_pow_finrank (K := K) (V := V),dim,Nat.cast_pow] at r
    obtain ⟨bound,s⟩ := peak_step a (show k < n by omega) r x y
    rw [b,c] at s
    exact ⟨bound,s.trans ⟨fun z => ⟨h,z.2⟩,fun z => ⟨((free_iff g t).mpr z).tail,z.2⟩⟩⟩

theorem coordinate_max (K : Type*) [Field K] [Fintype K] (k : ℕ) :
    count (fun i : Fin k => LinearMap.proj i : Fin k → (Fin k → K) →ₗ[K] K) =
      peak (Fintype.card K) k k :=
  (sharp _ (by simp) le_rfl).2.mpr (free_coords K k)

end

end Mettapedia.Combinatorics.WitnessRigidity.FrameCount
