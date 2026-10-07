import MettapediaFourColor.StripCapEdgeReconstruction
import MettapediaFourColor.StripSixPhaseExample

/-! # Geometric cap-edge release on an existing triangulated sphere

The same surrounding strip and degree bounds work for every exterior
colouring with any of the three cap inputs. No exterior colouring or
recolouring history is stored. One actual switch reconstructs the whole
sphere. The input remains a hypothesis; this is no occurrence-supply or
arbitrary-input reduction theorem.
-/

namespace FourColor.StripCapEdgeExample

open SimpleGraph Color StripCapEdgeRelease
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate
open StripSixPhaseExample

def shellPoint : Fin 10 → Fin 31 := ![24,21,28,30,27,17,16,11,23,18]

def shell : Shell (G := exterior) port where
  point := shellPoint
  adjacent := by decide +kernel
  boundary := by decide +kernel

theorem ports_injective : Function.Injective port := by decide +kernel

def exteriorRows : GraphRotationRows.Rows exterior :=
  ⟨neighbours,by decide +kernel,fun _ _ => Iff.rfl⟩

theorem degree_eq (v : Fin 31) : exterior.degree v = (neighbours v).length := by
  have same : exterior.degree v =
      @SimpleGraph.degree (Fin 31) exterior v (Subtype.fintype _) :=
    congrArg (@SimpleGraph.degree (Fin 31) exterior v) (Subsingleton.elim _ _)
  exact same.trans (exteriorRows.degree v)

theorem degree_bounds : exterior.degree (port 0) ≤ 4 ∧
    exterior.degree (port 1) ≤ 3 := by
  rw [degree_eq,degree_eq]
  decide +kernel

/-- All geometric hypotheses are supplied by the existing sphere. The
universal colouring quantifier is retained through physical reconstruction. -/
theorem whole_repair (l : Fin 3) (C : exterior.Coloring Color)
    (initial : ∀ i, C (port i) = StripCapEdgeRelease.boundary l i) :
    (SimpleGraphBridge.rotationHypermap rotation).Planar ∧
      Fintype.card (Fin 31) < Fintype.card (Fin 39) ∧
      ∃ D : exterior.Coloring Color, ∃ h : History C D, h.length = 1 ∧
        ∃ K : ambient.Coloring Color, ∀ v, K (includeExterior v) = D v := by
  obtain ⟨smaller,D,h,length,K,outside⟩ := StripCapEdgeReconstruction.whole_repair
    ambient exterior sourceHom source_injective.injOn
    (fun i hi => no_capture i (by change ¬11 ≤ i.val; omega))
    exteriorEmbedding exterior_outside
    (by
      intro v hv
      have below : v.val < 31 := by
        by_contra h
        let i : Fin 8 := ⟨v.val - 31,by omega⟩
        apply hv
        refine ⟨i.natAdd 11,by change 11 ≤ 11 + i.val; omega,?_⟩
        rw [source_core]
        apply Fin.ext
        change 31 + i.val = v.val
        dsimp only [i]
        omega
      exact ⟨⟨v.val,below⟩,Fin.ext rfl⟩)
    covers port (fun i => (boundary_aligned i).symm)
    ports_injective shell 15
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    degree_bounds.1 degree_bounds.2 l C initial
  exact ⟨planar,smaller,D,h,length,K,outside⟩

end FourColor.StripCapEdgeExample
