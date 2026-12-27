import Mettapedia.Combinatorics.WitnessRigidity.ColourBiasGraph

/-!
# Neighbour comparison for a vertex with arbitrary exterior constraints
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ColourBias
open Finset DynamicCover Profile
open scoped Classical

variable {V Ω : Type*}

namespace Net

variable {P : Family V} {G H : Net V} {v u : V}
variable [Fintype V] {w : V → ℝ} {e : ℝ}

theorem detach (G : Net V) (freeP : Free P v) (i : Colour) :
    3 * pin (G.good P) v i =
      mass (ban ((G.drop v).good P) (G.adj v) (fun _ => i)) := by
  rw [← ((G.free freeP).ban (G.out v) (fun _ => i)).three i]
  congr 1
  apply equal
  intro x
  simp only [G.delete v P x,ban]
  exact ⟨fun h => ⟨⟨h.1.1,by simpa [h.2] using h.1.2⟩,h.2⟩,
    fun h => ⟨⟨h.1.1,by rw [h.2]; exact h.1.2⟩,h.2⟩⟩

theorem leaf (out : G.adj v = ∅) (freeP : Free P v) (he : 0 ≤ e) :
    Bias e (avoid (G.good P) v) := by
  suffices Bias e (pin (G.good P) v) from this.avoidance he
  intro i j
  apply Near.cancel (c := 3) _ (by norm_num)
  rw [G.detach freeP,G.detach freeP,out]
  have eq (z : Colour) : ban ((G.drop v).good P) ∅ (fun _ => z) = (G.drop v).good P := by
    funext x; simp [ban]
  rw [eq,eq]
  exact same (pos _) he

theorem link (single : G.adj v = {u}) (freeP : Free P v) (i : Colour) :
    3 * pin (G.good P) v i = avoid ((G.drop v).good P) u i := by
  rw [G.detach freeP,single]
  apply equal
  intro x; simp [ban]

theorem root (freeP : Free P v)
    (cost : ∀ u ∈ G.adj v, 0 ≤ w u)
    (step : ∀ u ∈ G.adj v, ∀ z, Bias (w u)
      (avoid ((G.drop v).good (ban P ((G.adj v).erase u) z)) u)) :
    Bias (∑ u ∈ G.adj v, w u) (pin (G.good P) v) := by
  intro i j
  apply Near.cancel (c := 3) _ (by norm_num)
  rw [G.detach freeP,G.detach freeP]
  apply change cost
  intro u hu z
  rw [swap]
  exact step u hu z

end Net

end Mettapedia.Combinatorics.WitnessRigidity.ColourBias
