import Mettapedia.Combinatorics.WitnessRigidity.AnchorGraphMenu

/-!
# When agreement on one of two observations is globally coherent
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
open Finset CrossRead
open scoped Classical

noncomputable section

open scoped BigOperators

variable {I Y U V : Type*} {a : I → Y → U} {b : I → Y → V}
variable {S : Finset Y} {r : Y} {m : Bits I}

def Pairwise (a : I → Y → U) (b : I → Y → V) (y z : Y) :=
  ∀ i, a i y = a i z ∨ b i y = b i z

def Together (a : I → Y → U) (b : I → Y → V) (m : Bits I) (y z : Y) :=
  ∀ i, if m i then b i y = b i z else a i y = a i z

theorem agree (h : Clique (Pairwise a b) S) (hr : r ∈ S) :
    ∃ m, ∀ z ∈ S, Together a b m z r := by
  let m := fun i => decide (∃ z ∈ S, a i z ≠ a i r)
  refine ⟨m,fun z hz i => ?_⟩
  by_cases he : ∃ z ∈ S, a i z ≠ a i r
  · rw [show m i = true by simp [m,he],ite_eq_left rfl]
    obtain ⟨w,hw,hn⟩ := he
    have hh := (h w hw r hr i).resolve_left hn
    rcases h z hz r hr i with e|e
    · exact ((h z hz w hw i).resolve_left (fun f => hn (f.symm.trans e))).trans hh
    exact e
  rw [ite_eq_right (show m i ≠ true by simp [m,he])]
  exact by_contra (fun hn => he ⟨z,hz,hn⟩)

theorem coherent (h : ∀ z ∈ S, Together a b m z r) : Clique (Pairwise a b) S := by
  intro y hy z hz i
  have ha := h y hy i
  have hb := h z hz i
  cases he : m i <;> simp [he] at ha hb
  · exact .inl (ha.trans hb.symm)
  exact .inr (ha.trans hb.symm)

theorem agree_iff (hr : r ∈ S) :
    Clique (Pairwise a b) S ↔ ∃ m, ∀ z ∈ S, Together a b m z r :=
  ⟨fun h => agree h hr,fun ⟨_,h⟩ => coherent h⟩

/-- Three alternatives can agree pairwise with no common observation. -/
theorem three :
    (∀ i j : Fin 3, ∃ t : Fin 3, decide (i = t) = decide (j = t)) ∧
    ¬ ∃ t : Fin 3, ∀ i j : Fin 3, decide (i = t) = decide (j = t) := by decide

end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
