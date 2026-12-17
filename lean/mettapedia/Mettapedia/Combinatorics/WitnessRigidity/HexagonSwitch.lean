import Mettapedia.Combinatorics.WitnessRigidity.HexagonBlocks

/-!
# A quadratic switch between two witness spaces
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Hexagon

open Lift

open Routing
variable {X Y Z : Type*} [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]

abbrev Choice (Y Z : Type*) := F × Y × Z

def switch (p : Choice Y Z) : Choice Y Z :=
  (p.1^2-p.1,p.1 • p.2.1,(1-p.1) • p.2.2)

theorem switch_eq (t : F) (a : Y) (b : Z) :
    switch (t,a,b) = 0 ↔ (t = 0 ∧ b = 0) ∨ (t = 1 ∧ a = 0) := by
  constructor
  · intro h
    rcases (bit_test t).mp (congrArg Prod.fst h) with rfl|rfl
    · exact .inl ⟨rfl,by simpa [switch] using congrArg (fun p => p.2.2) h⟩
    exact .inr ⟨rfl,by simpa [switch] using congrArg (fun p => p.2.1) h⟩
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp [switch,Prod.mk_zero_zero]

theorem switch_quad : Quadratic (switch (Y := Y) (Z := Z)) := by
  intro u v w
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [polar,switch]; ring
  · simp [polar,switch,add_smul,smul_add]; abel
  simp [polar,switch,sub_smul,add_smul,smul_add]; abel

variable [AddCommGroup X]

omit [Module F Y] [Module F Z] in
theorem pull {g : X → Y} {f : Y → Z} (a : Quadratic f) (b : ∀ x y, g (x+y) = g x + g y) :
    Quadratic (fun x => f (g x)) := by
  have z : g 0 = 0 := by simpa using (b 0 0).symm
  intro u v w
  simpa only [polar,b,z] using a (g u) (g v) (g w)

end Hexagon
end Mettapedia.Combinatorics.WitnessRigidity
