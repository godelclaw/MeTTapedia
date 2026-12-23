import Mettapedia.Combinatorics.WitnessRigidity.RationalTransportLayers

/-!
# Point masses are invisible to the price of committing early
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Commitment
open Finset JointTest TreeTransport UniformTransport ForestTransport RationalTransport
open scoped Classical
variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]
variable {p : X → ℝ} {q : Y → ℝ} {f : I → X ⊕ Y → X ⊕ Y}
def point (x : X) := fun y => if y = x then (1:ℝ) else 0

def Pure (p : X → ℝ) (q : Y → ℝ) := ∃ x y, p = point x ∧ q = point y

def Separate (f : I → X ⊕ Y → X ⊕ Y) :=
  ∀ x y, ∃ i, f i (.inl x) ≠ f i (.inr y)

theorem point_law (x : X) : Law (point x) :=
  ⟨fun y => by simp [point]; split <;> norm_num,by simp [point]⟩

omit [Fintype I] in
theorem pure_agrees (x : X) (y : Y) (h : ∀ i, f i (.inl x) = f i (.inr y)) :
    AgreesOn f (point x) (point y) := by
  intro i t
  rw [ObservationLaw.mass_event,ObservationLaw.mass_event]
  simp [mean,point,ite_mul]
  simp [bit,h]

omit [Fintype I] in
theorem separate (h : ¬ Pure p q)
    (hu : ∀ r s, Law r → Law s → AgreesOn f r s → r = p ∧ s = q) : Separate f := by
  intro x y
  by_contra! hi
  obtain ⟨hx,hy⟩ := hu _ _ (point_law x) (point_law y) (pure_agrees x y hi)
  exact h ⟨x,y,hx.symm,hy.symm⟩

theorem point_value (x : X) (y : Y) (d : X → Y → ℝ) :
    value (point x) (point y) d = d x y := by
  obtain ⟨π,hπ,he⟩ := attained (point_law x) (point_law y) d
  have hz (u : X) (v : Y) (h : (u,v) ≠ (x,y)) : π (u,v) = 0 := by
    by_cases hx : u = x
    · have hy : v ≠ y := by rintro rfl; exact h (by rw [hx])
      exact le_antisymm (by simpa [point,hy] using hπ.le_col u v) (hπ.nn _)
    exact le_antisymm (by simpa [point,hx] using hπ.le_row u v) (hπ.nn _)
  have hc := hπ.row x
  rw [sum_eq_single y (fun z _ h => hz x z (by simp [h])) (by simp)] at hc
  rw [← he,cost,mean,sum_eq_single (x,y)]
  · simp [hc,point]
  · rintro ⟨u,v⟩ _ h
    simp [hz u v h]
  · simp

theorem Pure.zero (h : Pure p q) (d : I → X → Y → ℝ) : saving d p q = 0 := by
  obtain ⟨x,y,rfl,rfl⟩ := h
  simp [saving,gap,point_value,total]

end Mettapedia.Combinatorics.WitnessRigidity.Commitment
