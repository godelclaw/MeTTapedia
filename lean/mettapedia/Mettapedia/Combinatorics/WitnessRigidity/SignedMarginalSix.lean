import Mettapedia.Combinatorics.WitnessRigidity.SignedMarginalMarks
import Mettapedia.Combinatorics.WitnessRigidity.SignedMarginalCirculation

/-!
# The six-vertex list and mark obstructions from one table
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
open Finset LocalDistribution
open scoped Classical

variable {V A M : Type*} [Fintype V] [DecidableEq V] [Fintype A] [AddCommGroup M]
variable {s t : Finset V} {a b d : V → A} {w : (V → A) → M}

noncomputable section

variable {F : Visible V} {p q : Data V A M}
variable {H : Visible V} {u v : (V → A) → M} {e : V → A}

open Sample
variable {G : SimpleGraph V} {Ω : Type*} {D : System Ω (Fin 3)} {m : Ω → ℕ}

def matchSix (x z : Row V (Fin 3) 6) : Bool :=
  (List.finRange 6).all fun i => (List.finRange 6).any fun j =>
    x.1 i == z.1 j && (i.val == 5 || x.2 i == z.2 j)

omit [Fintype V] in
theorem match_six (x z : Row V (Fin 3) 6) :
    matchSix x z = true ↔ Hit (fun i => i.val < 5) x z := by
  have he (i : Fin 6) : i.val = 5 ↔ ¬ i.val < 5 := by omega
  simp [matchSix,Hit,List.mem_finRange,he]

theorem table_nine (hg : 9 ≤ G.egirth) (hc : Captures D 6 V ShortHinge.Nine)
    (ht : Table D m) : ∃ z : (V → Fin 3) → ℤ, Legal G 6 z := by
  obtain ⟨view,hr⟩ := hc (ShortHinge.clip G 4) (ShortHinge.nine hg) G
    (fun _ _ => ShortHinge.one G (by decide))
  obtain ⟨z,_,_,hz⟩ := legal_table (read := view) hr ht (fun _ => 0)
  exact ⟨z,hz⟩

theorem no_list (hg : 9 ≤ G.egirth) (hc : Captures D 6 V ShortHinge.Nine)
    (ht : Table D m) (hk : 6 ≤ Fintype.card V)
    (l : List (Row V (Fin 3) 6 × Row V (Fin 3) 6))
    (he : ∀ e ∈ l, Function.Injective e.1.1 ∧ Function.Injective e.2.1 ∧
      ∀ j, j.val < 5 → e.1.1 j = e.2.1 j ∧ e.1.2 j = e.2.2 j) :
    ¬ ∀ t : Row V (Fin 3) 6, (Function.Injective t.1 ∧
        ∀ x y, G.Adj (t.1 x) (t.1 y) → t.2 x ≠ t.2 y) →
        (l.filter (fun e => matchSix e.2 t)).length <
          (l.filter (fun e => matchSix e.1 t)).length := by
  obtain ⟨z,hz⟩ := table_nine hg hc ht
  exact hz.no_circulation hk _ _ match_six l he

theorem no_marks [DecidableRel G.Adj] (hg : 9 ≤ G.egirth)
    (hc : Captures D 6 V ShortHinge.Nine) (ht : Table D m) :
    ¬ ∃ (b t : ℕ) (y : Finset (V × Fin 3) → ℕ), 0 < b ∧ ∀ x : V → Fin 3,
      (b : ℤ) + (∑ s, (y s : ℤ) * (if s.card = 6 then mark s x else 0)) =
        (t : ℤ) * (∑ e, fee G e x) := by
  obtain ⟨z,hz⟩ := table_nine hg hc ht
  exact hz.marks (by decide)

end

end Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
