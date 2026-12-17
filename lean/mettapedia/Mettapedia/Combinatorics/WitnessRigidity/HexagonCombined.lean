import Mettapedia.Combinatorics.WitnessRigidity.HexagonBackup

/-!
# Combining sparse codes without increasing the degree
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Hexagon

open Lift

open Routing
variable {G B D L H : Type*} [Fintype D] [DecidableEq D]
  (e : G × B ≃ H × Cell) (f : G → D → L)

theorem blank_code {I : Type*} (d : I ≃ H × Cell) (m : Vec I) :
    check d m 0 = 0 ↔ m = 0 := by
  refine ⟨fun a => ?_,fun eq => eq ▸ check_zero d⟩
  have b := check_sound d a
  obtain ⟨_,w,_⟩ := (check_eq ..).mp a
  have vanish (g : H) (i : Cell) : m (d.symm (g,i)) = 0 := by
    have line : ∀ i : Cell, m (d.symm (g,i)) = axis i * m (d.symm (g,tip)) := by
      intro j
      by_cases t : j = tip
      · simp [t]
      exact sub_eq_zero.mp (congrFun (congrFun w g) ⟨j,t⟩)
    rw [line]
    rcases b (d.symm (g,tip)) with eq|eq
    · simp [eq]
    have s := b (d.symm (g,(false,2)))
    rw [line,eq,mul_one] at s
    exact False.elim (by revert s; unfold Bit; decide)
  funext i
  simpa using vanish (d i).1 (d i).2

abbrev Store (G B D L H : Type*) := Choice (Pack H) (Vec (Aux G B D L))
abbrev Reply (G B D L H : Type*) :=
  Store G B D L H × Vec (Guard G B D L) × F × (H → Vec Tests)

/-- The tag forces disjoint use of the two sets of variables. -/
def combined (p : Point (G × B) (Store G B D L H)) : Reply G B D L H :=
  (switch p.2.2,guardAux p.2.2.2.2,
    check e (marks p.1 p.2.1 - decode f p.2.2.2.2) p.2.2.2.1)

set_option maxHeartbeats 800000 in
theorem combined_quad : Quadratic (combined e f) := by
  let k := fun p : Point (G × B) (Store G B D L H) => p.2.2.2.2
  have d := pull (g := k) (decode_quad (B := B) f) (fun _ _ => rfl)
  intro x y z
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact pull (g := fun p : Point (G × B) (Store G B D L H) => p.2.2)
      switch_quad (fun _ _ => rfl) x y z
  · exact pull (g := k) guard_quad (fun _ _ => rfl) x y z
  exact check_quad e (z := fun p : Point (G × B) (Store G B D L H) => p.2.2.2.1)
    (minus marks_quad d) (fun _ _ => rfl) x y z

end Hexagon
end Mettapedia.Combinatorics.WitnessRigidity
