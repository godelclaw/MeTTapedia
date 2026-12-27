import MettapediaFourColor.LocalPortResidueWidth
import MettapediaFourColor.LocalPortResidueCoordinates

/-!
# Grouping demands by the embedded triangles

Follow either side of an edge and turn through blank triangles.
A free edge flanked by marked triangles can form its own group.
No bound on the number of edges in a group is used.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
open Mettapedia.GraphTheory.FourColor GoertzelV24FaceOrbitIncidence
open SphericalTurns
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {R : RotationSystem V E} {A : V → Prop} {z : R.D → K}
  (geo : EulerianSphere.Geometry R)

inductive Through (R : RotationSystem V E) (A : V → Prop) : R.D → R.D → Prop
  | stay (d : R.D) : Through R A d d
  | reverse (d : R.D) : Through R A d (R.alpha d)
  | next {d : R.D} : free R A d → free R A (R.phi d) → Through R A d (R.phi d)
  | back {d e : R.D} : Through R A d e → Through R A e d
  | append {d e f : R.D} : Through R A d e → Through R A e f → Through R A d f

theorem Through.together {d e : R.D} (h : Through R A d e) (p : Motion R A z) :
    z d = 0 ↔ z e = 0 := by
  induction h with
  | stay => rfl
  | reverse => rw [p.skew,neg_eq_zero]
  | next a b => rw [p.blank _ a b]
  | back _ ih => exact ih.symm
  | append _ _ ih i => exact ih.trans i

def Cover (R : RotationSystem V E) (A : V → Prop) (T B : Finset R.D) :=
  ∀ d ∈ T, ∃ e ∈ B, Through R A d e

variable {T B : Finset R.D} {U : Submodule K (R.D → K)}

theorem Cover.groups (h : Cover R A T B) (sub : U ≤ space R A) : Groups U T B := by
  intro d hd
  obtain ⟨e,he,r⟩ := h d hd
  exact ⟨e,he,fun _ p => r.together (sub p)⟩

theorem Cover.works (h : Cover R A T B) (few : B.card ≤ 6)
    (t : Tighten (demands R A) (space R A) U) (s : Stable U (demands R A))
    (r : Schedule U (demands R A) T) (l : Live U B) :
    Works (space R A) (demands R A) := by
  have g := h.groups t.subspace
  exact (six_after t s r (fun _ m e => le_trans (g.width _ m e) few)).mpr (g.live l)

include geo in
theorem test (a : Apart R A) (t : Tighten (demands R A) (space R A) U)
    (s : Stable U (demands R A)) (r : Schedule U (demands R A) T) (small : Width U T 6) :
    (∃ w, Naming R A w) ↔ Live U T :=
  (exact_works geo a).symm.trans (six_after t s r small)

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
