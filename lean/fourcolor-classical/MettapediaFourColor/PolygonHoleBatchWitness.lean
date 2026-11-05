import MettapediaFourColor.PolygonHoleBatchOutput

/-!
# Complete colouring reconstruction for joint polygonal fillings

All retained colours come from one complete colouring of the actual
smaller sphere. Independence permits one fourth colour for all removed
centres. The selection hypothesis is exactly the joint parity equation;
it is neither supplied by these reconstruction lemmas nor replaced by
independent marginal boundary choices.
-/

namespace FourColor.PolygonHoleBatch
open Mettapedia.GraphTheory.FourColor EulerianSphere
open GoertzelV24FaceDualConnectedness
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

universe u v w
variable {V : Type u} {E : Type v}
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {R : RotationSystem.{u, v, w} V E} {n : ℕ} {hubs : Fin n → V}

/-- The required parity condition concerns actual simultaneous choices. -/
def Output.Cancel (out : Output R hubs) : Prop :=
  ∀ x ∈ Kept hubs, (degree R x + ∑ i : Fin n, out.contribution i x) % 2 = 0

def Output.retainedColouring (out : Output R hubs)
    (C : (rotationPrimalGraph out.rotation).Coloring (Fin 3)) :
    ((rotationPrimalGraph R).induce (Set.range hubs)ᶜ).Coloring (Fin 3) := by
  let keep (x : ↥((Set.range hubs)ᶜ)) : ↥(Kept hubs) :=
    ⟨x.val,fun i same => x.property ⟨i,same.symm⟩⟩
  refine .mk (fun x => C (out.retained.symm (keep x))) ?_
  intro x y edge
  exact C.valid (out.preserved (keep x) (keep y) edge)

def Output.reconstruct (out : Output R hubs) (admitted : Admissible R hubs)
    (C : (rotationPrimalGraph out.rotation).Coloring (Fin 3)) :
    (rotationPrimalGraph R).Coloring (Fin 4) :=
  IndependentThreeColourExtension.reconstruct (rotationPrimalGraph R) (Set.range hubs)
    (by rintro x ⟨i,rfl⟩ y ⟨j,rfl⟩; exact admitted.independent i j)
    (out.retainedColouring C)

theorem Output.reconstruct_kept (out : Output R hubs) (admitted : Admissible R hubs)
    (C : (rotationPrimalGraph out.rotation).Coloring (Fin 3)) (x : out.Vertex) :
    out.reconstruct admitted C (out.retained x).val = (C x).castSucc := by
  have kept : (out.retained x).val ∈ (Set.range hubs)ᶜ := by
    rintro ⟨i,same⟩
    exact (out.retained x).property i same.symm
  have h := IndependentThreeColourExtension.value_kept (rotationPrimalGraph R) (Set.range hubs)
    (out.retainedColouring C) ⟨(out.retained x).val,kept⟩
  change out.reconstruct admitted C (out.retained x).val =
    (C (out.retained.symm (out.retained x))).castSucc at h
  simpa only [Equiv.symm_apply_apply] using h

theorem Output.reconstruct_removed (out : Output R hubs) (admitted : Admissible R hubs)
    (C : (rotationPrimalGraph out.rotation).Coloring (Fin 3)) (i : Fin n) :
    out.reconstruct admitted C (hubs i) = 3 :=
  IndependentThreeColourExtension.value_removed _ _ _ ⟨i,rfl⟩

theorem Output.four_colourable (out : Output R hubs) (admitted : Admissible R hubs)
    (cancel : out.Cancel) : (rotationPrimalGraph R).Colorable 4 := by
  have even : EvenDegrees out.rotation := by
    intro x
    apply Nat.even_iff.mpr
    rw [out.parity]
    exact cancel (out.retained x).val (out.retained x).property
  obtain ⟨C⟩ := EulerianColouring.three_colourable out.rotation out.geometry even
  exact ⟨out.reconstruct admitted C⟩

/-- A supplied joint program whose accumulated parity cancels gives a strict
native reduction and whole-colouring reconstruction. -/
theorem Program.supplied_reduction {geometry : Geometry R}
    (p : Program R geometry hubs) (admitted : Admissible R hubs)
    (nonempty : 0 < n) (cancel : p.output.Cancel) :
    Fintype.card p.output.rotation.D < Fintype.card R.D ∧
    (rotationPrimalGraph R).Colorable 4 :=
  ⟨p.output.strict_darts nonempty,p.output.four_colourable admitted cancel⟩

end
end FourColor.PolygonHoleBatch
