import MettapediaFourColor.HingeEmbedding
import MettapediaFourColor.SelectedFaceInsertions

/-!
# Lifting the complete witness over selected triangular ears

The shortened strip has a unique seven. Every choice of triangular
faces, including a face incident to that seven, allows ear insertion.
The inverse removes six actual darts per chosen face.
-/
namespace FourColor.HingeCylinder

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24StellarRotationSystem GoertzelV24RotationSystemPrimalGraphBacking
open SelectedFaceInsertions

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

section Lift
variable {A : Type*} [Fintype A] [DecidableEq A] (G : SimpleGraph A)
  (r : SimpleGraphDartRotation.Data G) (geo : SphericalSixStarSupply.Sphere G r)
  (F : Finset (OrbitFace r.toRotationSystem))

include geo in
theorem lift (C : G.Coloring Color) :
    ∃ B : (graph G r F).Coloring Color,
    ∀ a, B ⟨Sum.inl a,old_member G r F a⟩ = C a := by
  let base : StellarVertex r.toRotationSystem → Color := Sum.elim C (fun _ => 0)
  have spare (f : OrbitFace r.toRotationSystem) :
      ∃ c : Color, c ∉ (StellationRecognition.neighbours G r f).image base := by
    by_contra! h
    have eq := Finset.eq_univ_of_forall h
    have small := (Finset.card_image_le (f := base)).trans
      (StellationRecognition.neighbours_small G r geo f)
    rw [eq,Finset.card_univ] at small
    exact (by decide +kernel : ¬ Fintype.card Color ≤ 3) small
  choose extra safe using spare
  let field : StellarVertex r.toRotationSystem → Color := Sum.elim C extra
  have edge (f : OrbitFace r.toRotationSystem) (v : StellarVertex r.toRotationSystem)
      (adj : (SphericalStellation.graph G r).Adj (.inr f) v) : field (.inr f) ≠ field v := by
    have member := StellationRecognition.neighbours_cover G r f v adj
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp member
    intro eq
    exact safe f (Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨d,hd,rfl⟩,eq.symm⟩)
  refine ⟨.mk (fun u => field u.val) ?_,fun _ => rfl⟩
  rintro ⟨a,_⟩ ⟨b,_⟩ adj
  change (SphericalStellation.graph G r).Adj a b at adj
  rcases a with a | f
  · rcases b with b | f
    · exact C.valid ((StellationRecognition.old_adj G r).mp adj)
    · exact (edge f _ adj.symm).symm
  · exact edge f _ adj

theorem darts {B E : Type*} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    (R : RotationSystem B E) (g : EulerianSphere.Geometry R) :
    Fintype.card R.D + 12 = 6 * Fintype.card B := by
  have a := R.card_darts_eq_twice_card_edges
  have b := EulerianSphere.dart_count R g
  have c := g.euler
  omega

include geo in
theorem ear_descent (large : 4 ≤ Fintype.card A) :
    let child := (data G r geo large F).toRotationSystem
    Fintype.card child.D = Fintype.card r.toRotationSystem.D + 6 * F.card := by
  intro child
  have initial := darts _ (EulerianSphere.ofSimple r geo)
  have final := darts child (EulerianSphere.ofSimple _ (sphere G r geo large F))
  have card := carrier_count G r F
  rw [card] at final
  omega

def Expansion (C : G.Coloring Color) : Prop :=
  (∃ (sph : SphericalSixStarSupply.Sphere G r) (large : 4 ≤ Fintype.card A),
     let child := (data G r sph large F).toRotationSystem
     SphericalSixStarSupply.Sphere _ (data G r sph large F) ∧
       Fintype.card child.D = Fintype.card r.toRotationSystem.D + 6 * F.card) ∧
    ∃ B : (graph G r F).Coloring Color, ∀ v, B ⟨.inl v,old_member G r F v⟩ = C v

include geo in
theorem expand (large : 4 ≤ Fintype.card A) (C : G.Coloring Color) :
    Expansion G r F C :=
  ⟨⟨geo,large,sphere _ _ geo large F,ear_descent _ _ geo F large⟩,lift _ _ geo F C⟩

end Lift

variable {k : ℕ}

theorem auxiliary (long : 2 ≤ k) :
    ∃ (R : Map k 1) (r : SimpleGraphDartRotation.Data (rotationPrimalGraph R))
      (C : (rotationPrimalGraph R).Coloring Color),
    EulerianSphere.Geometry R ∧ NativeSimpleCore.Simple R ∧
    (∀ v, (EulerianSphere.degree R v = 7 ↔ v = peak k) ∧
      (v ≠ peak k → EulerianSphere.degree R v = 5 ∨ EulerianSphere.degree R v = 6)) ∧
    SphericalSixStarSupply.Sphere _ r ∧
    Fintype.card r.toRotationSystem.D = Fintype.card R.D ∧
    ∀ F : Finset (OrbitFace r.toRotationSystem), Expansion _ r F C := by
  obtain ⟨R,e,h⟩ := realize (column k (k-1))
  have simple := SimpleSphericalBacking.endpoint_injective R (fun x y eq =>
    h.simple x y (congrArg Prod.fst eq) (congrArg Prod.snd eq))
  have geo := SimpleSphericalBacking.sphere R h.sphere simple
  obtain ⟨C⟩ := witness h rfl
  have large : 4 ≤ Fintype.card (V k 1) := by
    simp [V,CylinderDarts.Vertex,CylinderDarts.Row]
    omega
  refine ⟨R,graphData R simple,C,h.sphere,h.simple,?_,geo,?_,fun F => expand _ _ geo F large C⟩
  · intro v
    rw [measured h]
    exact short long v
  · have eq := darts _ (EulerianSphere.ofSimple _ geo)
    have old := darts R h.sphere
    exact Nat.add_right_cancel (eq.trans old.symm)

end
end FourColor.HingeCylinder
