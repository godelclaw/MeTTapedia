import Mettapedia.Combinatorics.WitnessRigidity.LocalDistributionTwo
import Mettapedia.Combinatorics.WitnessRigidity.ShortHingeMidpoint

/-!
# Reduction of the full girth range through twenty to one table
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LocalDistribution
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

noncomputable section

open ShortHinge

variable [Fintype V] {Ω : Type*} {D : System Ω (Fin 3)} {m : Ω → ℕ}

def Captures (D : System Ω (Fin 3)) (k : ℕ) (V : Type*) [DecidableEq V]
    (P : (V → V → ℕ) → Prop) :=
  ∀ (d : V → V → ℕ), P d → ∀ H : SimpleGraph V, (∀ x y, d x y = 1 ↔ H.Adj x y) →
    ∃ read, Reads H D k read

theorem level_six {g : ℕ} (h : 10 ≤ g) (hg : g ≤ G.egirth)
    (hc : Captures D 6 V (ShortGeometry g)) (ht : Table D m) :
    Accepts G (Fin 3) 6 := by
  obtain ⟨read,hr⟩ := hc (clip G 4) (short_geometry h hg) G (fun _ _ => one G (by decide))
  exact hr.accepts ht 0

theorem nine_six (hg : 9 ≤ G.egirth)
    (hc : Captures D 6 V Nine) (ht : Table D m) :
    Accepts G (Fin 3) 6 := by
  obtain ⟨read,hr⟩ := hc (clip G 4) (nine hg) G (fun _ _ => one G (by decide))
  exact hr.accepts ht 0

theorem through_twenty (hc : Captures D 6 V Nine) (ht : Table D m) (g : ℕ)
    (h7 : 7 ≤ g) (h20 : g ≤ 20) (hg : (g : ℕ∞) ≤ G.egirth) :
    Accepts G (Fin 3) (g / 3) := by
  by_cases h : 9 ≤ g
  · have hh : 9 ≤ G.egirth := le_trans (by exact_mod_cast h) hg
    exact (nine_six hh hc ht).down (by omega)
  · rw [show g / 3 = 2 by omega]
    exact Pair.accepts G

end

end Mettapedia.Combinatorics.WitnessRigidity.LocalDistribution
