import Mathlib.Data.Fintype.Basic
import Mettapedia.Combinatorics.WitnessRigidity.AdviceDiagonalOften

/-!
# Defeating each fixed program at every sufficiently large length
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AdviceDiagonal
open Finset
open scoped Classical

variable {X Y : ℕ → Type*} {H : ∀ n, Y n → X n → Prop}

noncomputable section

def Tail (H : ∀ n, Y n → X n → Prop) :=
  ∀ (P : ℕ → ∀ n, Y n) (z : ∀ n, X n) (b : ℕ),
    ∃ x : ∀ n, X n, (∀ n < b, x n = z n) ∧
      ∀ p, ∃ N, ∀ n ≥ N, ¬ H n (P p n) (x n)

theorem Tail.often (h : Tail H) : Often H := by
  intro P z b
  obtain ⟨x,he,hx⟩ := h P z b
  refine ⟨x,he,fun p n => ?_⟩
  obtain ⟨N,hN⟩ := hx p
  exact ⟨max n N,le_max_left _ _,hN _ (le_max_right _ _)⟩

theorem miss {n k : ℕ} (h : ¬ Cover H n k) (p : ℕ → Y n) :
    ∃ x, ∀ j < k, ¬ H n (p j) x := by
  by_contra! hh
  apply h
  refine ⟨fun i => p i,fun x => ?_⟩
  obtain ⟨j,hj,hx⟩ := hh x
  exact ⟨⟨j,hj⟩,hx⟩

theorem tail_of_gaps (h : ∀ k, ∃ N, ∀ n ≥ N, ¬ Cover H n k) : Tail H := by
  intro P z b
  let L (n : ℕ) := (range (n+1)).filter (fun k => ¬ Cover H n k)
  have hl (n : ℕ) : (L n).Nonempty := by
    refine ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩⟩
    rintro ⟨p,hp⟩
    obtain ⟨i,_⟩ := hp (z n)
    exact Fin.elim0 i
  let k (n : ℕ) := (L n).max' (hl n)
  have hk (n : ℕ) : ¬ Cover H n (k n) :=
    (mem_filter.mp ((L n).max'_mem (hl n))).2
  choose x hx using (fun n => miss (hk n) (fun j => P j n))
  refine ⟨fun n => if n < b then z n else x n,fun n hn => ite_eq_left hn,?_⟩
  intro p
  obtain ⟨N,hN⟩ := h (p+1)
  refine ⟨N+b+p+1,fun n hn => ?_⟩
  have hh : p+1 ∈ L n := mem_filter.mpr ⟨mem_range.mpr (by omega),hN n (by omega)⟩
  simp only [ite_eq_right (show ¬ n < b by omega)]
  exact hx n p ((L n).le_max' _ hh)

variable [∀ n, Nonempty (X n)] [∀ n, Nonempty (Y n)]

theorem tail_iff : Tail H ↔ ∀ k, ∃ N, ∀ n ≥ N, ¬ Cover H n k := by
  refine ⟨?_,tail_of_gaps⟩
  intro h k
  have he (n) : ∃ menu : Fin k → Y n, Cover H n k → ∀ x, ∃ i, H n (menu i) x := by
    by_cases hn : Cover H n k
    · obtain ⟨m,hm⟩ := hn
      exact ⟨m,fun _ => hm⟩
    exact ⟨fun _ => Classical.arbitrary _,fun h => (hn h).elim⟩
  choose m hm using he
  let P (p n : ℕ) := if hp : p < k then m n ⟨p,hp⟩ else Classical.arbitrary (Y n)
  obtain ⟨x,_,hx⟩ := h P (fun _ => Classical.arbitrary _) 0
  choose N hN using hx
  refine ⟨univ.sup (fun i : Fin k => N i),fun n hn hc => ?_⟩
  obtain ⟨i,hi⟩ := hm n hc (x n)
  have hh : N i ≤ n := (le_sup (f := fun i : Fin k => N i) (mem_univ i)).trans hn
  exact hN i n hh (by simpa [P,i.isLt] using hi)

end

end Mettapedia.Combinatorics.WitnessRigidity.AdviceDiagonal
