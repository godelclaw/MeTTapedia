import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderRoundDown

/-!
# A complete pair at the original height and delay
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Dual

variable {X I : Type*} {R T : X → X → Prop} {c p : X → X → ℝ} {a b n m : ℕ}

namespace Fork

namespace Completion

variable {H L : ℕ} {t δ : ℝ} {f : X → ℝ}

namespace Concordance

variable {u : ℤ}

variable (h : Ready R c p H L t δ f)
include h

theorem intact [Fintype X] (u : ℤ) :
    ¬ Refines (allEdges X) (fill R c u) (allEdges X) (close R c p u t δ f) := by
  intro hh
  apply h.fails
  intro k x y hb he
  have hc : Dangerous (allEdges X) (fill R c u) (Fin k) x y :=
    ⟨fun _ => trivial,by rw [agrees _ he.1]; exact he.2⟩
  have hp := (hh _ _ _ hb hc).2
  have hd : bill (close R c p u t δ f) x y = bill (shift p f) x y :=
    sum_congr rfl fun i _ => ite_eq_left (he.1 i)
  rw [hd,charge _ hb] at hp
  exact ⟨he.1,hp⟩

theorem table [Fintype X] (hH : 6 ≤ H) (hu : u = 4 ∨ u = -2) :
    Table (fill R c u) (close R c p u t δ f) H L := by
  have hv : |u| ≤ (H:ℤ) := by rw [abs_le]; omega
  have hp := limit h hH hu
  refine ⟨normalized h.refl h.source _,?_,bounded h.input hv,hp,intact h u,?_⟩
  · intro i
    simp [close,h.refl i,change h.target f i]
  exact fun _ => barrier hp h.multiplier h.step h.length (fun i j _ => below h u i j)

end Concordance

end Completion

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
