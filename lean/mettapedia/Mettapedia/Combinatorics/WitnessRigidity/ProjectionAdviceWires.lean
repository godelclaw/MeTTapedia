import Mettapedia.Combinatorics.WitnessRigidity.ProjectionAdviceFamily
import Mettapedia.Combinatorics.WitnessRigidity.GateBudgetCube

/-!
# Hard sequences of projections and the cost of choosing the output wire
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ProjectionAdvice
open Finset
open scoped Classical

variable {I A : Type*} [DecidableEq I] [Fintype I]

noncomputable section

open AdviceDiagonal GateBudget

attribute [-instance] Fintype.decidablePiFintype in
omit [DecidableEq I] in
theorem wire_free (i : I) : Cost (bits I) (wire i) 0 0 := by
  refine ⟨_,.stop _,mem_union_left _ ?_⟩
  exact mem_image.mpr ⟨i,mem_univ _,rfl⟩

theorem advice_exact (i : I) : Hits (fun _ : I => univ) (fun _ => 1) projection i :=
  ⟨i,mem_univ _,(perfect _).ge⟩

omit [Fintype I] [DecidableEq I] in
theorem change_order (i j : I) :
    ∃ e : Equiv.Perm I, ∀ x : Cube I, wire j (x ∘ e) = wire i x :=
  ⟨Equiv.swap j i,fun x => by simp [wire]⟩

abbrev Bits (n : ℕ) := Fin (n+1)
abbrev Alphabet (q : ℕ → ℕ) (n : ℕ) := Fin (q n)

variable {q : ℕ → ℕ} {δ : ℝ}

theorem often_wires (hd : 1/2 < δ) (hu : δ ≤ 1) :
    Often (uniformTest Bits (Alphabet q) (fun _ => δ)) ↔
      ∀ N, ∃ n ≥ N, q n < n+1 := by
  rw [sparse]
  simp only [exact_threshold hd hu,mul_one,Bits,Alphabet,Fintype.card_fin]

theorem tail_wires (hd : 1/2 < δ) (hu : δ ≤ 1) :
    Tail (uniformTest Bits (Alphabet q) (fun _ => δ)) ↔
      ∀ k, ∃ N, ∀ n ≥ N, k * q n < n+1 := by
  rw [persistent]
  simp only [exact_threshold hd hu,mul_one,Bits,Alphabet,Fintype.card_fin]

theorem one_short (hd : 1/2 < δ) (hu : δ ≤ 1) :
    Often (uniformTest Bits (Alphabet id) (fun _ => δ)) ∧
    ¬ Tail (uniformTest Bits (Alphabet id) (fun _ => δ)) := by
  rw [often_wires (q := id) hd hu,tail_wires (q := id) hd hu]
  refine ⟨fun N => ⟨N,le_rfl,by simp⟩,fun h => ?_⟩
  obtain ⟨N,hN⟩ := h 2
  have hh := hN (N+1) (by omega)
  simp only [id] at hh
  omega

theorem full : ¬ Often (uniformTest Bits Bits (fun _ => 1)) := by
  rw [often_wires (q := fun n => n+1) (by norm_num) le_rfl]
  simp

/-- Each length uses one wire and no gates. Against a countable list of
predictors, each of them eventually fails for every advice symbol. -/
theorem wires (hd : 1/2 < δ) (hu : δ ≤ 1)
    (hq : ∀ k, ∃ N, ∀ n ≥ N, k * q n < n+1)
    (P : ℕ → ∀ n, Fin (q n) → Response (Bits n)) (z : ∀ n, Bits n) (b : ℕ) :
    ∃ i : ∀ n, Bits n, (∀ n < b, i n = z n) ∧
      (∀ n, Cost (bits (Bits n)) (wire (i n)) 0 0) ∧
      (∀ n, Hits (fun _ : Bits n => univ) (fun _ => 1) projection (i n)) ∧
      ∀ p, ∃ N, ∀ n ≥ N, ∀ a, score (P p n a) (i n) < threshold (Bits n) δ := by
  obtain ⟨i,hi,hx⟩ := (tail_wires hd hu).mpr hq P z b
  refine ⟨i,hi,fun _ => wire_free _,fun _ => advice_exact _,fun p => ?_⟩
  obtain ⟨N,hN⟩ := hx p
  exact ⟨N,fun n hn a => lt_of_not_ge (fun hh => hN n hn ⟨a,mem_univ _,hh⟩)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ProjectionAdvice
