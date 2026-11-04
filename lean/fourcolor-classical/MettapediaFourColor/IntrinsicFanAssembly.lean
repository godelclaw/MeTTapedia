import MettapediaFourColor.FiniteAntiprism
import MettapediaFourColor.AntiprismIntrinsic
import MettapediaFourColor.IntrinsicSphericalAssembly

/-!
# Intrinsic spherical assemblies with minimum-five fan pieces

Maximal pieces are recognized from adjacency: they are small, Eulerian
spheres, or even capped antiprisms. The last family is reduced by the
geometrically supplied joint fan operation, not a new base certificate.
Separating triangles and whole-colouring reconstruction remain automatic.
-/

namespace FourColor.IntrinsicFanAssembly

open Mettapedia.GraphTheory.FourColor
open CliqueSeparatorColouring IntrinsicCliqueAtoms IntrinsicSphericalAssembly

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

def AntiprismPiece (s : Finset V) : Prop :=
  ∃ k, Nonempty ((G.induce (s : Set V)) ≃g FiniteAntiprism.graph (2*k+1))

def Base (s : Finset V) : Prop := IntrinsicEulerianPieces.Base G s ∨ AntiprismPiece G s

def RecognizedPieces (s : Finset V) : Prop := Recognized G (Base G) s

theorem base_colourable {s : Finset V} (base : Base G s) :
    (G.induce (s : Set V)).Colorable 4 := by
  rcases base with old | ⟨k,⟨iso⟩⟩
  · exact IntrinsicEulerianPieces.base_colourable G old
  · obtain ⟨C⟩ := FiniteAntiprism.four_colourable k
    exact ⟨.mk (fun v => C (iso v)) (fun edge => C.valid (iso.map_adj_iff.mpr edge))⟩

theorem includes_eulerian {s : Finset V}
    (old : IntrinsicEulerianPieces.RecognizedPieces G s) : RecognizedPieces G s :=
  fun t maximum => Or.inl (old t maximum)

theorem small_base (s : Finset V) (small : s.card ≤ 3) : Base G s :=
  Or.inl (IntrinsicEulerianPieces.small_base G s small)

theorem base_or_split {s : Finset V} (recognized : RecognizedPieces G s) :
    Base G s ∨ ∃ left right, Split G s left right ∧
      RecognizedPieces G left ∧ RecognizedPieces G right := by
  by_cases atomic : IsAtom G s
  · exact Or.inl (recognized s ⟨Finset.Subset.rfl,atomic,
      fun t st ts _ => Finset.Subset.antisymm ts st⟩)
  · obtain ⟨left,right,split⟩ := not_not.mp atomic
    exact Or.inr ⟨left,right,split,recognized_shores G (Base G) (small_base G) split recognized⟩

theorem colourable_on {s : Finset V} (recognized : RecognizedPieces G s) :
    (G.induce (s : Set V)).Colorable 4 :=
  colorable_of_atoms G (fun t maximum => base_colourable G (recognized t maximum))

theorem four_colourable [Fintype V] (recognized : RecognizedPieces G Finset.univ) :
    G.Colorable 4 := by
  obtain ⟨C⟩ := colourable_on G recognized
  exact ⟨.mk (fun v => C ⟨v,Finset.mem_univ v⟩) (fun edge => C.valid edge)⟩

theorem supplied_native_cut [Fintype V] (rotation : SimpleGraphDartRotation.Data G)
    (sphere : SphericalSixStarSupply.Sphere G rotation)
    (recognized : RecognizedPieces G Finset.univ) (nonbase : ¬ Base G Finset.univ) :
    ∃ left right, Nonempty (NativeCut G rotation left right) ∧
      RecognizedPieces G left ∧ RecognizedPieces G right := by
  obtain ⟨left,right,split,rl,rr⟩ := (base_or_split G recognized).resolve_left nonbase
  exact ⟨left,right,⟨cut_of_split G rotation sphere split⟩,rl,rr⟩

theorem antiprism_recognized (k : ℕ) :
    RecognizedPieces (FiniteAntiprism.graph (2*k+1)) Finset.univ := by
  apply recognized_atomic _ (Base _)
  · exact AntiprismDarts.atomic (FiniteAntiprism.cycle (2*k+1)) 0
      (FiniteAntiprism.no_fixed (2*k+1)) (by simp)
  · exact Or.inr ⟨k,⟨(SphericalGraphIsomorphism.toUniv).symm⟩⟩

/-- These new intrinsically recognized pieces are outside the old class:
their indivisible top ring has degree five. -/
theorem antiprism_not_eulerian_recognized (k : ℕ) :
    ¬ IntrinsicEulerianPieces.RecognizedPieces (FiniteAntiprism.graph (2*k+1)) Finset.univ := by
  intro recognized
  let H := FiniteAntiprism.graph (2*k+1)
  have atom : IsAtom H Finset.univ := AntiprismDarts.atomic
    (FiniteAntiprism.cycle (2*k+1)) 0 (FiniteAntiprism.no_fixed (2*k+1)) (by simp)
  have base := recognized Finset.univ
    ⟨Finset.Subset.rfl,atom,fun t st ts _ => Finset.Subset.antisymm ts st⟩
  rcases base with small | ⟨_,_,even⟩
  · rw [Finset.card_univ,FiniteAntiprism.vertices] at small
    omega
  · let v : AntiprismDarts.Vertex (Fin ((2*k+1)+5)) := .inl (false,0)
    have parity := even (SphericalGraphIsomorphism.toUniv (G := H) v)
    rw [SimpleGraph.Iso.degree_eq] at parity
    have five : H.degree v = 5 := by
      change (GoertzelV24FaceDualConnectedness.rotationPrimalGraph
        (FiniteAntiprism.system (2*k+1))).degree v = 5
      rw [← SimpleSphericalBacking.degree (FiniteAntiprism.system (2*k+1))
        (AntiprismDarts.simple (FiniteAntiprism.cycle (2*k+1)) 0
          (FiniteAntiprism.no_fixed (2*k+1)) (FiniteAntiprism.no_two (2*k+1)))]
      exact AntiprismDarts.degree_top _ _ _ _
    rw [five] at parity
    norm_num at parity

end
end FourColor.IntrinsicFanAssembly
