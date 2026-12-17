import MettapediaFourColor.LayerDistance
import MettapediaFourColor.MidpointColouring

/-! # Any number of admissible midpoint lifts -/
namespace FourColor.Layer
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open MidpointSubdivision
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

attribute [local instance] Classical.propDecidable
variable [Fintype V] [DecidableEq V]

/-- Only geometric data occur here. The terminal layer test contains no colours. -/
inductive Tower : {U : Type} → [Fintype U] → [DecidableEq U] →
    (K : SimpleGraph U) → ℕ → Prop where
  | base {U : Type} [Fintype U] [DecidableEq U] {K : SimpleGraph U}
      (r : Data K) (sph : SphericalSixStarSupply.Sphere K r)
      (height : U → ℕ) (valid : Admissible K height) : Tower K 0
  | next {U : Type} [Fintype U] [DecidableEq U] {K : SimpleGraph U}
      {marks : U → Prop} (r : Data K) (sph : SphericalSixStarSupply.Sphere K r)
      (pat : Pattern r marks) (root : MidpointSubdivision.Dart (G := K) marks) {n : ℕ}
      (rest : Tower (coarseGraph r pat sph root) n) : Tower K (n+1)

theorem Tower.reconstruct {n : ℕ} (a : Tower G n) :
    Nonempty (G.Coloring Palette) ∧ n < Nat.card G.Dart := by
  induction a with
  | @base U _ _ K r t height valid =>
    obtain ⟨_,q,g⟩ := (test r t).mp valid
    let i : Mettapedia.GraphTheory.FourColor.Color ↪ Palette :=
      ⟨fun x => ![x.1,x.2],fun a b eq => Prod.ext (congrFun eq 0) (congrFun eq 1)⟩
    have : Nonempty K.Dart := ⟨r.outer⟩
    exact ⟨⟨K.recolorOfEmbedding i (colouring K _ q g (fun _ => 0))⟩,Nat.card_pos⟩
  | next r t pat root rest ih =>
    have lt := strictDarts r pat t root
    exact ⟨⟨MidpointSubdivision.reconstruct r pat t root ih.1.some⟩,
      lt_of_le_of_lt (Nat.succ_le_of_lt ih.2) lt⟩

end
end FourColor.Layer
