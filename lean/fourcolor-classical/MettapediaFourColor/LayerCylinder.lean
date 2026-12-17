import MettapediaFourColor.SimpleSphericalBacking
import MettapediaFourColor.LayerDistance
import MettapediaFourColor.HingeEmbedding

/-! # Actual distance layers with two caps, arbitrary even width and arbitrary height -/
namespace FourColor.Layer.Cylinder

open Mettapedia.GraphTheory.FourColor GoertzelV24FaceDualConnectedness
open CylinderDarts HingeCylinder

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
variable {k n : ℕ}

abbrev graph (k n : ℕ) := rotationPrimalGraph (CylinderHeawood.sphere k n)

def altitude : V k n → ℕ
  | .inl (r,_) => r.val+1
  | .inr false => 0
  | .inr true => k+3

def columnBit : V k n → F2
  | .inl (_,i) => i.val
  | .inr _ => 0

theorem edge (d : D k n) :
    (graph k n).Adj (source k (rot n) d) (source k (rot n) (face k d)) := by
  rw [← reverse_source_target]
  exact ⟨d,rfl,rfl⟩

theorem fromPole : Levels (graph k n) altitude := by
  constructor
  · rintro _ _ ⟨d,rfl,rfl⟩
    change altitude (source k (rot n) d) ≤
      altitude (source k (rot n) (CylinderDarts.flip k (rot n) d)) + 1
    rw [reverse_source_target]
    rcases d with ⟨⟨kind,p⟩,i⟩
    rcases kind with cap|⟨side,r⟩
    · cases cap <;> fin_cases p <;> simp [face,source,altitude]
    · cases side <;> fin_cases p <;> simp [face,source,altitude,lower,upper]
  · rintro (⟨r,i⟩|b) nz
    · cases r using Fin.cases with
      | zero => exact ⟨.inr false,(edge (k := k) (n := n) ((.inl false,0),i)).symm,rfl⟩
      | succ j =>
        exact ⟨.inl (lower j,i),(edge (k := k) (n := n) ((.inr (false,j),1),i)).symm,rfl⟩
    · cases b
      · exact False.elim (nz rfl)
      · exact ⟨.inl (Fin.last (k+1),0),
          (edge (k := k) (n := n) ((.inl true,2),0)).symm,rfl⟩

theorem zero (v : V k n) : altitude v = 0 ↔ v = .inr false := by
  rcases v with ⟨r,i⟩|b
  · simp [altitude]
  · cases b <;> simp [altitude]

theorem alternating (even : (n + 5) % 2 = 0) :
    Alternates (graph k n) (bit altitude) columnBit := by
  intro u v a
  have ht := (fromPole.within a.1).mp a.2
  obtain ⟨d,rfl,rfl⟩ := a.1
  change altitude (source k (rot n) d) =
    altitude (source k (rot n) (CylinderDarts.flip k (rot n) d)) at ht
  change columnBit (source k (rot n) d) ≠
    columnBit (source k (rot n) (CylinderDarts.flip k (rot n) d))
  rw [reverse_source_target] at ht ⊢
  rcases d with ⟨⟨kind,p⟩,i⟩
  have ne : ((rot n i).val : F2) ≠ (i.val : F2) := by
    rw [Ne,ZMod.natCast_eq_natCast_iff]
    exact alternate even i
  rcases kind with cap|⟨side,r⟩
  · cases cap <;> fin_cases p <;> simp [ne,Ne.symm ne,face,source,altitude,columnBit] at ht ⊢
  · cases side <;> fin_cases p <;>
      simp [ne,Ne.symm ne,face,source,altitude,columnBit,lower,upper] at ht ⊢

theorem family (k n : ℕ) (even : (n + 5) % 2 = 0) :
    Admissible (graph k n) altitude ∧
    ∀ f : Part (graph k n) (bit altitude) → F2,
      ∃ c : (graph k n).Coloring Mettapedia.GraphTheory.FourColor.Color,
        ∀ x, c x = Layer.paint (graph k n) (bit altitude) columnBit f x := by
  have geo := geometry k _ 0 (FiniteAntiprism.no_fixed n) (FiniteAntiprism.cyclic n)
  have simpleEdges := simple k _ 0 (FiniteAntiprism.no_fixed n) (FiniteAntiprism.no_two n)
  have actual := SimpleSphericalBacking.sphere _ geo simpleEdges
  exact ⟨(test _ actual).mpr ⟨fromPole,_,alternating even⟩,
    fun f => ⟨colouring _ _ _ (alternating even) f,fun _ => rfl⟩⟩
end
end FourColor.Layer.Cylinder
