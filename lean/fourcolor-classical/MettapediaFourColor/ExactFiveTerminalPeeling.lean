import MettapediaFourColor.ExactFivePeeling

/-!
# Finite native five-cut peeling reaches an actual pentagonal face

Every step deletes a supplied actual ten-cycle boundary. The exact-five
cut and both cycle witnesses are reconstructed, not assumed for the next
step. The original shore loses ten actual vertices per step. Termination
therefore supplies an actual original degree-five star. Ordered annular
layer recognition and reconstruction of the whole cylinder remain open.
-/
namespace FourColor.ExactFiveTerminalPeeling

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open L0NativeMinimumPerimeter NativeTriangularDual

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

local notation "R" => rotation.toRotationSystem
local notation "H" => graph rotation sphere
local notation "D" => data rotation sphere (NativeFiveSixDual.low degrees)
local instance dualAdj : DecidableRel (H).Adj := Classical.decRel _

inductive Chain : ExactSizedCyclicEdgeCut H 5 → ExactSizedCyclicEdgeCut H 5 → ℕ → Prop
  | stop (cut) : Chain cut cut 0
  | peel {cut next last n} (boundary : BoundaryCycle D {f | cut.side f})
      (ten : boundary.walk.length = 10)
      (inside : next.side = PlanePatchInwardCut.interiorSide D _ boundary)
      (tail : Chain next last n) : Chain cut last (n+1)

theorem Chain.mono {cut last : ExactSizedCyclicEdgeCut H 5} {n : ℕ}
    (chain : Chain rotation sphere degrees cut last n) :
    ∀ f, last.side f → cut.side f := by
  induction chain with
  | stop => exact fun _ inside => inside
  | peel boundary ten inside tail induction =>
    intro f member
    exact ((congrFun inside f).mp (induction f member)).choose

include sphere degrees in
theorem reaches_five (cut : ExactSizedCyclicEdgeCut H 5)
    (outside : 6 ≤ Nat.card {f // ¬ cut.side f}) :
    ∃ last : ExactSizedCyclicEdgeCut H 5, ∃ n : ℕ,
      Chain rotation sphere degrees cut last n ∧
      Nat.card {f // last.side f} = 5 ∧
      Nat.card {f // cut.side f} = 5 + 10*n := by
  have prove : ∀ size : ℕ, ∀ current : ExactSizedCyclicEdgeCut H 5,
      Nat.card {f // current.side f} = size → 6 ≤ Nat.card {f // ¬ current.side f} →
      ∃ last : ExactSizedCyclicEdgeCut H 5, ∃ n : ℕ,
        Chain rotation sphere degrees current last n ∧
        Nat.card {f // last.side f} = 5 ∧ size = 5+10*n := by
    intro size
    induction size using Nat.strong_induction_on with
    | _ size induction =>
      intro current count complement
      have lower := ExactFivePeeling.shore_lower rotation sphere degrees current
      by_cases small : Nat.card {f // current.side f} = 5
      · exact ⟨current,0,.stop current,small,by omega⟩
      have large : 6 ≤ Nat.card {f // current.side f} := by omega
      obtain ⟨boundary,_,ten,_,_⟩ :=
        ExactFivePeeling.ten_geometry rotation sphere degrees current large complement
      obtain ⟨next,inside,loss,strict⟩ :=
        ExactFivePeeling.inward rotation sphere degrees current boundary large ten
      let inclusion : {f // ¬ current.side f} → {f // ¬ next.side f} := fun f =>
        ⟨f.val,fun member => f.property ((congrFun inside f.val).mp member).choose⟩
      have injective : Function.Injective inclusion := by
        intro f g same
        exact Subtype.ext (congrArg (fun f : {f // ¬ next.side f} => f.val) same)
      have monotone := Fintype.card_le_of_injective inclusion injective
      simp only [← Nat.card_eq_fintype_card] at monotone
      have nextOutside : 6 ≤ Nat.card {f // ¬ next.side f} := by omega
      obtain ⟨last,n,tail,terminal,measure⟩ :=
        induction (Nat.card {f // next.side f}) (by omega) next rfl nextOutside
      refine ⟨last,n+1,.peel boundary ten inside tail,terminal,?_⟩
      rw [Nat.mul_add,Nat.mul_one]
      omega
  exact prove _ cut rfl outside

include sphere degrees in
theorem reaches_original_star (cut : ExactSizedCyclicEdgeCut H 5)
    (outside : 6 ≤ Nat.card {f // ¬ cut.side f}) :
    ∃ last : ExactSizedCyclicEdgeCut H 5, ∃ n : ℕ, ∃ v : V,
      Chain rotation sphere degrees cut last n ∧ G.degree v = 5 ∧
      (∀ d : G.Dart, d.fst = v → last.side (dartOrbitFace R d)) ∧
      (∀ f, last.side f → ∃ d : G.Dart, d.fst = v ∧ dartOrbitFace R d = f) ∧
      Nat.card {f // cut.side f} = 5+10*n := by
  obtain ⟨last,n,chain,terminal,measure⟩ := reaches_five rotation sphere degrees cut outside
  obtain ⟨v,five,all,covers⟩ :=
    NativeFiveShoreFilling.five_shore_vertex rotation sphere degrees last terminal
  exact ⟨last,n,v,chain,five,all,covers,measure⟩

include sphere degrees in
theorem unfilled_source (C : cycleGraph 5 ↪g G)
    (unfilled : ¬ ∃ v : V, G.degree v = 5 ∧ ∀ i, G.Adj v (C i)) :
    ∃ cut : ExactSizedCyclicEdgeCut H 5,
      (∀ d : G.Dart, ((R).edgeOf d).val ∈ (NativeInducedFiveCut.walk C).edges ↔
        (cut.side (dartOrbitFace R d) ∧ ¬ cut.side (dartOrbitFace R d.symm)) ∨
        (cut.side (dartOrbitFace R d.symm) ∧ ¬ cut.side (dartOrbitFace R d))) ∧
      ∃ last : ExactSizedCyclicEdgeCut H 5, ∃ n : ℕ, ∃ v : V,
        Chain rotation sphere degrees cut last n ∧ 0 < n ∧ G.degree v = 5 ∧
        (∀ d : G.Dart, d.fst = v → last.side (dartOrbitFace R d)) ∧
        (∀ f, last.side f → ∃ d : G.Dart, d.fst = v ∧ dartOrbitFace R d = f) ∧
        Nat.card {f // cut.side f} = 5+10*n := by
  obtain ⟨cut,separates,leftSize,rightSize,_,_⟩ :=
    NativeFiveShoreFilling.unfilled_large_shores rotation sphere degrees C unfilled
  obtain ⟨last,n,v,chain,five,all,covers,measure⟩ :=
    reaches_original_star rotation sphere degrees cut (by omega)
  refine ⟨cut,separates,last,n,v,chain,?_,five,all,covers,measure⟩
  omega

end
end FourColor.ExactFiveTerminalPeeling
