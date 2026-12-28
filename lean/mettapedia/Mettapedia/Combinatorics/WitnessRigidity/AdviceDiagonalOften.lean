import Mathlib.Data.Nat.Pairing
import Mathlib.Order.Monotone.Basic
import Mathlib.Data.Finset.Max

/-!
# Countable catalogues and failures at arbitrarily late lengths
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AdviceDiagonal
open Finset
open scoped Classical

variable {X Y : ℕ → Type*} {H : ∀ n, Y n → X n → Prop}

noncomputable section

def Cover (H : ∀ n, Y n → X n → Prop) (n k : ℕ) :=
  ∃ menu : Fin k → Y n, ∀ x, ∃ i, H n (menu i) x

def Often (H : ∀ n, Y n → X n → Prop) :=
  ∀ (P : ℕ → ∀ n, Y n) (z : ∀ n, X n) (b : ℕ),
    ∃ x : ∀ n, X n, (∀ n < b, x n = z n) ∧
      ∀ p N, ∃ n ≥ N, ¬ H n (P p n) (x n)

theorem one_iff (n : ℕ) : Cover H n 1 ↔ ∃ y, ∀ x, H n y x := by
  constructor
  · rintro ⟨m,hm⟩
    refine ⟨m 0, fun x => ?_⟩
    obtain ⟨i,hi⟩ := hm x
    rwa [Subsingleton.elim i 0] at hi
  rintro ⟨y,h⟩
  exact ⟨fun _ => y, fun x => ⟨0,h x⟩⟩

theorem often_of_gaps (h : ∀ N, ∃ n ≥ N, ¬ Cover H n 1) : Often H := by
  intro P z b
  obtain ⟨φ,hφ,hg⟩ := Nat.exists_strictMono_subsequence
    (P := fun n => ¬ Cover H n 1) (fun N => h (N+1))
  let p := Function.extend φ (fun m => m.unpair.1) (fun _ => 0)
  have he (n) : ∃ x, b ≤ n → ¬ Cover H n 1 → ¬ H n (P (p n) n) x := by
    by_cases hn : Cover H n 1
    · exact ⟨z n,fun _ hi => (hi hn).elim⟩
    have hh := mt (one_iff n).mpr hn
    push Not at hh
    obtain ⟨x,hx⟩ := hh (P (p n) n)
    exact ⟨x,fun _ _ => hx⟩
  choose x hx using he
  refine ⟨fun n => if n < b then z n else x n,fun n hn => ite_eq_left hn,?_⟩
  intro j N
  let m := Nat.pair j (N+b)
  have hl : N+b ≤ φ m := (Nat.right_le_pair _ _).trans (hφ.id_le m)
  have hj : p (φ m) = j := by
    simp [p,hφ.injective.extend_apply,m]
  refine ⟨φ m,by omega,?_⟩
  simpa only [hj,ite_eq_right (show ¬φ m < b by omega)] using hx (φ m) (by omega) (hg m)

variable [∀ n, Nonempty (X n)] [∀ n, Nonempty (Y n)]

theorem often_iff : Often H ↔ ∀ N, ∃ n ≥ N, ¬ Cover H n 1 := by
  refine ⟨?_,often_of_gaps⟩
  intro h N
  by_contra! hh
  have he (n) : ∃ y, N ≤ n → ∀ x, H n y x := by
    by_cases hn : N ≤ n
    · obtain ⟨y,hy⟩ := (one_iff n).mp (hh n hn)
      exact ⟨y,fun _ => hy⟩
    exact ⟨Classical.arbitrary _,fun h => (hn h).elim⟩
  choose y hy using he
  obtain ⟨x,_,hx⟩ := h (fun _ => y) (fun _ => Classical.arbitrary _) 0
  obtain ⟨n,hn,hh⟩ := hx 0 N
  exact hh (hy n hn (x n))

end

end Mettapedia.Combinatorics.WitnessRigidity.AdviceDiagonal
