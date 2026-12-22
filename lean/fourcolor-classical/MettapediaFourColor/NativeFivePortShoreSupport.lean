import MettapediaFourColor.NativePentagonSupport
import MettapediaFourColor.NativeFivePortGrowth

/-!
# Full joint support on every native five-cut shore

Actual peeling supplies every smaller shore and terminates at a native
pentagon. Arbitrary changes of physical port order preserve support size.
Nonterminal shores accept at least eight types, each witnessed by a complete
field on all original retained darts. No input colouring is assumed.
-/
namespace FourColor.NativeFivePortShoreSupport

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24RotationCutDartDecomposition L0NativeMinimumPerimeter NativeTriangularDual

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)

local notation "H" => graph rotation sphere
local notation "D" => data rotation sphere (NativeFiveSixDual.low degrees)
local instance dualAdj : DecidableRel (H).Adj := NativeFivePortRoles.dualAdj rotation sphere
local notation "RS" => Data.toRotationSystem H D

include sphere degrees in
theorem enough (cut : ExactSizedCyclicEdgeCut H 5)
    (opposite : 6 ≤ Nat.card {f // ¬ cut.side f})
    (order : Fin 5 ≃ BoundaryDart RS cut.side) :
    5 ≤ (FivePortSideSupport.kinds RS cut.side order).card := by
  have prove : ∀ size : ℕ, ∀ current : ExactSizedCyclicEdgeCut H 5,
      Nat.card {f // current.side f} = size → 6 ≤ Nat.card {f // ¬ current.side f} →
      ∀ order : Fin 5 ≃ BoundaryDart RS current.side,
        5 ≤ (FivePortSideSupport.kinds RS current.side order).card := by
    intro size
    induction size using Nat.strong_induction_on with
    | _ size induction =>
      intro current count complement order
      have lower := ExactFivePeeling.shore_lower rotation sphere degrees current
      by_cases small : Nat.card {f // current.side f} = 5
      · exact NativePentagonSupport.terminal rotation sphere degrees current small order
      have large : 6 ≤ Nat.card {f // current.side f} := by omega
      obtain ⟨boundary,_,ten,_,_⟩ :=
        ExactFivePeeling.ten_geometry rotation sphere degrees current large complement
      obtain ⟨next,inside,loss,strict⟩ :=
        ExactFivePeeling.inward rotation sphere degrees current boundary large ten
      let inclusion : {f // ¬ current.side f} → {f // ¬ next.side f} :=
        fun f => ⟨f.val,fun kept => f.property ((congrFun inside f.val).mp kept).choose⟩
      have injective : Function.Injective inclusion := by
        intro f g same
        exact Subtype.ext (congrArg (fun f : {f // ¬ next.side f} => f.val) same)
      have bound := Fintype.card_le_of_injective inclusion injective
      simp only [← Nat.card_eq_fintype_card] at bound
      have nextOutside : 6 ≤ Nat.card {f // ¬ next.side f} := by omega
      have supplied := induction (Nat.card {f // next.side f}) (by omega)
        next rfl nextOutside
      rw [inside] at supplied
      have growth := NativeFivePortGrowth.step rotation sphere degrees current boundary ten
        large complement (supplied
          (NativeFivePortInterfaces.innerOrder rotation sphere degrees current boundary ten large))
      have reindex := FivePortArbitraryOrder.cardinality RS current.side
        (NativeFivePortInterfaces.outerOrder rotation sphere degrees current boundary ten) order
      omega
  exact prove _ cut rfl opposite order

include sphere degrees in
theorem nonterminal (cut : ExactSizedCyclicEdgeCut H 5)
    (large : 6 ≤ Nat.card {f // cut.side f})
    (opposite : 6 ≤ Nat.card {f // ¬ cut.side f})
    (order : Fin 5 ≃ BoundaryDart RS cut.side) :
    8 ≤ (FivePortSideSupport.kinds RS cut.side order).card := by
  obtain ⟨boundary,_,ten,_,_⟩ :=
    ExactFivePeeling.ten_geometry rotation sphere degrees cut large opposite
  obtain ⟨next,inside,_,_⟩ :=
    ExactFivePeeling.inward rotation sphere degrees cut boundary large ten
  let inclusion : {f // ¬ cut.side f} → {f // ¬ next.side f} :=
    fun f => ⟨f.val,fun kept => f.property ((congrFun inside f.val).mp kept).choose⟩
  have injective : Function.Injective inclusion := by
    intro f g same
    exact Subtype.ext (congrArg (fun f : {f // ¬ next.side f} => f.val) same)
  have bound := Fintype.card_le_of_injective inclusion injective
  simp only [← Nat.card_eq_fintype_card] at bound
  have nextOutside : 6 ≤ Nat.card {f // ¬ next.side f} := by omega
  have supplied := enough rotation sphere degrees next nextOutside
  rw [inside] at supplied
  have growth := NativeFivePortGrowth.step rotation sphere degrees cut boundary ten large opposite
    (supplied (NativeFivePortInterfaces.innerOrder rotation sphere degrees cut boundary ten large))
  exact growth.trans (FivePortArbitraryOrder.cardinality RS cut.side
    (NativeFivePortInterfaces.outerOrder rotation sphere degrees cut boundary ten) order)

end
end FourColor.NativeFivePortShoreSupport
