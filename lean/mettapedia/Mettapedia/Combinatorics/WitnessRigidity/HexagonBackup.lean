import Mettapedia.Combinatorics.WitnessRigidity.HexagonSwitch

/-!
# Checking backup storage and the residual marks
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Hexagon

open Lift

open Routing
variable {G B D L H : Type*} [Fintype D] [DecidableEq D]
  (e : G × B ≃ H × Cell) (f : G → D → L)

abbrev Guard (G B D L : Type*) := (G × D) ⊕ (G × D × D) ⊕ (L × B)

def guardAux (z : Vec (Aux G B D L)) : Vec (Guard G B D L)
  | .inl (g,d) => (selectBit z g d)^2 - selectBit z g d
  | .inr (.inl (g,d,t)) => if d = t then 0 else selectBit z g d * selectBit z g t
  | .inr (.inr (l,j)) => payload z l j ^ 2 - payload z l j

omit [Fintype D] in
theorem guard_ok (z : Vec (Aux G B D L)) : guardAux z = 0 ↔ Admissible z := by
  constructor
  · intro p
    refine ⟨fun g d => (bit_test _).mp (congrFun p (.inl (g,d))),?_,
      fun l j => (bit_test _).mp (congrFun p (.inr (.inr (l,j))))⟩
    intro g d t ne
    simpa [guardAux,ne] using congrFun p (.inr (.inl (g,d,t)))
  intro a
  funext i
  rcases i with ⟨g,d⟩|⟨g,d,t⟩|⟨l,j⟩
  · exact (bit_test _).mpr (a.choices ..)
  · by_cases eq : d = t
    · simp [guardAux,eq]
    simpa [guardAux,eq] using a.unique g d t eq
  exact (bit_test _).mpr (a.slots ..)

omit [Fintype D] in
theorem guard_quad : Quadratic (guardAux (G := G) (B := B) (D := D) (L := L)) := by
  apply components.mpr
  rintro (⟨g,d⟩|⟨g,d,t⟩|⟨l,j⟩) p q r
  · simp [polar,guardAux,selectBit]; ring
  · by_cases eq : d = t <;> simp [polar,guardAux,selectBit,eq]; ring
  simp [polar,guardAux,payload]; ring

omit [DecidableEq D] in
theorem decode_quad : Quadratic (decode (B := B) f) := by
  apply components.mpr
  rintro ⟨g,j⟩ p q r
  simp [polar,decode,selectBit,payload,add_mul,mul_add,sum_add_distrib]
  ring

omit [DecidableEq D] in
theorem decode_zero : decode (B := B) f 0 = 0 := by
  ext
  simp [decode,selectBit]

def marks {I : Type*} (x y : Vec I) : Vec I := fun i => mark (x i) (y i)

theorem marks_quad {I Z : Type*} [AddCommGroup Z] :
    Quadratic (fun p : Point I Z => marks p.1 p.2.1) := by
  apply components.mpr
  intro i p q r
  simp [polar,marks,mark]; ring

end Hexagon
end Mettapedia.Combinatorics.WitnessRigidity
