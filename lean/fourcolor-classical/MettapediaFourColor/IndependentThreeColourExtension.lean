import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Restoring independent vertices to one complete three-colouring

The same fourth colour restores every removed vertex. All retained values
come from one complete colouring; no separate boundary choices are made.
The geometric construction of the smaller map is a separate obligation.
-/

namespace FourColor.IndependentThreeColourExtension

open SimpleGraph

noncomputable section

variable {V : Type*} (G : SimpleGraph V) (removed : Set V)

def value (C : (G.induce removedᶜ).Coloring (Fin 3)) (v : V) : Fin 4 := by
  classical
  exact if h : v ∈ removed then 3 else (C ⟨v,h⟩).castSucc

theorem value_kept (C : (G.induce removedᶜ).Coloring (Fin 3)) (v : ↥(removedᶜ)) :
    value G removed C v.val = (C v).castSucc := by
  classical
  simp only [value,dite_eq_right v.property]

theorem value_removed (C : (G.induce removedᶜ).Coloring (Fin 3))
    {v : V} (member : v ∈ removed) : value G removed C v = 3 := by
  classical
  simp only [value,dite_eq_left member]

def reconstruct (independent : ∀ u ∈ removed, ∀ v ∈ removed, ¬ G.Adj u v)
    (C : (G.induce removedᶜ).Coloring (Fin 3)) : G.Coloring (Fin 4) := by
  classical
  refine .mk (value G removed C) ?_
  intro u v adjacent
  by_cases hu : u ∈ removed
  · by_cases hv : v ∈ removed
    · exact (independent u hu v hv adjacent).elim
    · simp only [value,dite_eq_left hu,dite_eq_right hv]
      intro same
      have eq := congrArg Fin.val same
      have bound := (C ⟨v,hv⟩).isLt
      change 3 = (C ⟨v,hv⟩).val at eq
      omega
  · by_cases hv : v ∈ removed
    · simp only [value,dite_eq_right hu,dite_eq_left hv]
      intro same
      have eq := congrArg Fin.val same
      have bound := (C ⟨u,hu⟩).isLt
      change (C ⟨u,hu⟩).val = 3 at eq
      omega
    · simp only [value,dite_eq_right hu,dite_eq_right hv]
      intro same
      exact C.valid (show (G.induce removedᶜ).Adj ⟨u,hu⟩ ⟨v,hv⟩ from adjacent)
        (Fin.ext (congrArg (fun x : Fin 4 => x.val) same))

theorem whole_witness (independent : ∀ u ∈ removed, ∀ v ∈ removed, ¬ G.Adj u v)
    (C : (G.induce removedᶜ).Coloring (Fin 3)) :
    (∀ v : ↥(removedᶜ), reconstruct G removed independent C v.val = (C v).castSucc) ∧
    (∀ v ∈ removed, reconstruct G removed independent C v = 3) :=
  ⟨value_kept G removed C,fun _ h => value_removed G removed C h⟩

end
end FourColor.IndependentThreeColourExtension
