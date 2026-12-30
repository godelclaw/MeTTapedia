import MettapediaFourColor.EdgeTurnPieces
import MettapediaFourColor.SimpleSphericalBacking
import MettapediaFourColor.EulerianSimpleColouring

/-!
# The one-bit interface for simple spherical triangulations
-/
namespace FourColor.EdgeTurn
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24StellarDualStructure EulerianSphere
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open SimpleGraphDartRotation GoertzelV24FaceDualConnectedness

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] [G.LocallyFinite] (B : Data G)
  (sph : SphericalSixStarSupply.Sphere G B)

local notation "R" => (B.toRotationSystem)

omit [G.LocallyFinite] in
theorem endpoints : Function.Injective (R).endpoints := by
  apply SimpleSphericalBacking.endpoint_injective
  exact fun a b eq => SimpleGraph.Dart.ext a b eq

def Legal (b : G.Dart → F2) :=
  (∀ d, b d.symm = b d) ∧ ∀ d, run (word R b d) = 0

def Visible (C : G.Coloring Color) (b : G.Dart → F2) :=
  ∀ d, b d = 1 ↔ C (tip R d) = C (tip R d.symm)

def ofColour (c : G.Coloring Color) : (rotationPrimalGraph R).Coloring Color := by
  refine Coloring.mk c ?_
  rintro u v ⟨d,rfl,rfl⟩
  exact c.valid d.adj

def toColour (c : (rotationPrimalGraph R).Coloring Color) : G.Coloring Color :=
  Coloring.mk c (fun {u v} h => c.valid ⟨⟨(u,v),h⟩,rfl,rfl⟩)

include sph

theorem legal_iff (b : G.Dart → F2) :
    Legal B b ↔ ∃ C : G.Coloring Color, Visible B C b := by
  have geo := ofSimple B sph
  have e := (passes R geo b).symm.trans (local_iff R geo (endpoints B))
  refine e.trans ?_
  constructor
  · rintro ⟨C,c⟩
    exact ⟨toColour B C,c⟩
  rintro ⟨C,c⟩
  exact ⟨ofColour B C,c⟩

theorem criterion : (∃ b, Legal B b) ↔ G.Colorable 4 := by
  let e := Fintype.equivFinOfCardEq (by decide : Fintype.card Color = 4)
  constructor
  · rintro ⟨b,h⟩
    obtain ⟨C,_⟩ := (legal_iff B sph b).mp h
    exact ⟨G.recolorOfEmbedding e.toEmbedding C⟩
  rintro ⟨C⟩
  let p := G.recolorOfEmbedding e.symm.toEmbedding C
  exact ⟨meaning R p,(legal_iff B sph _).mpr ⟨p,denotes R p⟩⟩

theorem count_visible {b : G.Dart → F2} (h : Legal B b) :
    Nat.card {C : G.Coloring Color // Visible B C b} = 24 := by
  have geo := ofSimple B sph
  let e : {C : G.Coloring Color // Visible B C b} ≃
      {C : (rotationPrimalGraph R).Coloring Color // Displays R C b} :=
    { toFun := fun C => ⟨ofColour B C.val,C.property⟩
      invFun := fun C => ⟨toColour B C.val,C.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans (witnesses R geo (endpoints B) ((passes R geo b).mpr h))


end
end FourColor.EdgeTurn
