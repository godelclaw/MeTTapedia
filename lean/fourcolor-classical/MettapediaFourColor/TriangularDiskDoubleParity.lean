import MettapediaFourColor.TriangularDiskDoubleFaces

/-!
# Actual degree parity in a triangular disk double

Each strictly interior vertex keeps its original degree in either sheet.
At a shared boundary vertex, the two sheets contribute equally many inner
corners, so its degree is even. This counts actual darts; no simple-edge
quotient is used to discard parallel edges.
-/
namespace FourColor.TriangularDiskDouble
open Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E)

def coordinates : Dart R ≃ Dart R := Equiv.prodCongrRight
  (fun side : Bool => if side then innerPhi R else Equiv.refl (Inner R))

theorem source_coordinates (d : Dart R) : source R d =
    place R (coordinates R d).1 (R.vertOf (coordinates R d).2.val) := by
  rcases d with ⟨side,d⟩
  cases side <;> rfl

def fibreCoordinates (v : Vertex R) :
    {d : Dart R // source R d = v} ≃
      {d : Dart R // place R d.1 (R.vertOf d.2.val) = v} :=
  Equiv.subtypeEquiv (coordinates R) (fun d => by rw [source_coordinates])

theorem place_eq_interior (side other : Bool) (u : V) (v : {v : V // ¬ boundary R v}) :
    place R side u = .inl (other,v) ↔ side = other ∧ u = v.val := by
  constructor
  · intro same
    by_cases hu : boundary R u
    · simp only [place,dif_pos hu,Sum.inr_ne_inl] at same
    · simp only [place,dif_neg hu,Sum.inl.injEq,Prod.mk.injEq] at same
      exact ⟨same.1,congrArg Subtype.val same.2⟩
  · rintro ⟨rfl,rfl⟩
    simp [place,v.property]

theorem place_eq_boundary (side : Bool) (u : V) (v : {v : V // boundary R v}) :
    place R side u = .inr v ↔ u = v.val := by
  constructor
  · intro same
    have value := congrArg (read R) same
    change read R (place R side u) = v.val at value
    rwa [read_place] at value
  · intro same
    rw [same]
    simp [place,v.property]

def interiorFibre (side : Bool) (v : {v : V // ¬ boundary R v}) :
    {d : Dart R // place R d.1 (R.vertOf d.2.val) = .inl (side,v)} ≃
      {d : Inner R // R.vertOf d.val = v.val} where
  toFun d := ⟨d.val.2,(place_eq_interior R _ _ _ v).mp d.property |>.2⟩
  invFun d := ⟨(side,d.val),(place_eq_interior R _ _ _ v).mpr ⟨rfl,d.property⟩⟩
  left_inv d := by
    apply Subtype.ext
    apply Prod.ext
    · exact ((place_eq_interior R _ _ _ v).mp d.property).1.symm
    · rfl
  right_inv d := Subtype.ext rfl

def boundaryFibre (v : {v : V // boundary R v}) :
    {d : Dart R // place R d.1 (R.vertOf d.2.val) = .inr v} ≃
      Bool × {d : Inner R // R.vertOf d.val = v.val} where
  toFun d := (d.val.1,⟨d.val.2,(place_eq_boundary R _ _ v).mp d.property⟩)
  invFun d := ⟨(d.1,d.2.val),(place_eq_boundary R _ _ v).mpr d.2.property⟩
  left_inv d := Subtype.ext rfl
  right_inv d := by apply Prod.ext <;> rfl

def interiorOriginalFibre (v : {v : V // ¬ boundary R v}) :
    {d : Inner R // R.vertOf d.val = v.val} ≃ {d : R.D // R.vertOf d = v.val} where
  toFun d := ⟨d.val.val,d.property⟩
  invFun d := ⟨⟨d.val,fun same => v.property ⟨d.val,same,d.property⟩⟩,d.property⟩
  left_inv d := Subtype.ext (Subtype.ext rfl)
  right_inv d := Subtype.ext rfl

theorem degree_card (root : Inner R) (v : Vertex R) :
    degree (system R root) v = Fintype.card {d : Dart R // source R d = v} := by
  rw [Fintype.card_subtype]
  rfl

theorem degree_interior (root : Inner R) (side : Bool) (v : {v : V // ¬ boundary R v}) :
    degree (system R root) (.inl (side,v)) = degree R v.val := by
  rw [degree_card]
  have same := Fintype.card_congr (((fibreCoordinates R (.inl (side,v))).trans
    (interiorFibre R side v)).trans (interiorOriginalFibre R v))
  simpa only [Fintype.card_subtype,degree,RotationSystem.dartsAt] using same

theorem degree_boundary (root : Inner R) (v : {v : V // boundary R v}) :
    degree (system R root) (.inr v) =
      2 * Fintype.card {d : Inner R // R.vertOf d.val = v.val} := by
  rw [degree_card]
  have same := Fintype.card_congr ((fibreCoordinates R (.inr v)).trans (boundaryFibre R v))
  simpa only [Fintype.card_prod,Fintype.card_bool] using same

theorem even_degrees (root : Inner R)
    (even : ∀ v : V, ¬ boundary R v → Even (degree R v)) :
    EvenDegrees (system R root) := by
  intro v
  rcases v with ⟨side,v⟩ | v
  · rw [degree_interior]
    exact even v.val v.property
  · rw [degree_boundary]
    exact ⟨Fintype.card {d : Inner R // R.vertOf d.val = v.val},by omega⟩

end
end FourColor.TriangularDiskDouble
