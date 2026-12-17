import Mettapedia.Combinatorics.WitnessRigidity.HexagonWriter

/-!
# A common correction even with soundness on all inputs
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Hexagon

open Lift

open Routing
variable {G B D L H : Type*} [Fintype D] [DecidableEq D]
  (e : G × B ≃ H × Cell) (f : G → D → L) [DecidableEq G] [DecidableEq B] [DecidableEq H]

omit [Fintype D] [DecidableEq D] [DecidableEq G] [DecidableEq B] [DecidableEq H] in
theorem primary_add (u v : Pack H) (t : F) :
    primary G B D L (u + v + t • correction H) =
      primary G B D L u + primary G B D L v +
        t • primary G B D L (correction H) := by
  simp [primary,Prod.mk_add_mk,Prod.smul_mk]

theorem double {i j : G × B} (ne : i ≠ j) (a b c d : F) (ab : a = 0 → b = 0)
    (cd : c = 0 → d = 0) : ∃ t : F, Bit t ∧
    combined e f (Pi.single i a + Pi.single j c,Pi.single i b + Pi.single j d,
      writer e i a b + writer e j c d + t • primary G B D L (correction H)) = 0 := by
  have ha := (legal ..).mpr ab
  have hc := (legal ..).mpr cd
  refine ⟨_,patch_bit e ha hc i j,?_⟩
  unfold writer
  rw [← primary_add]
  apply main_mode
  have m : marks (Pi.single i a + Pi.single j c) (Pi.single i b + Pi.single j d) =
      Pi.single i (mark a b) + Pi.single j (mark c d) := by
    ext k
    by_cases ki : k = i
    · simp [marks,ki,ne]
    by_cases kj : k = j <;> simp [marks,kj,ki,Ne.symm ne,mark_zero]
  rw [m]
  exact two _ ha hc ne

/-- The extra promise on the shared direction is imposed simultaneously
with the two choices for a unit mask. -/
structure Shared {I Z Y : Type*} [DecidableEq I] [AddCommGroup Z] [Module F Z] [Zero Y]
    (q : Point I Z → Y) (u : I → F → F → Z) (E : Z) : Prop where
  singles : ∀ i a b, (a = 0 → b = 0) → q (Pi.single i a,Pi.single i b,u i a b) = 0
  pairs : ∀ i j, i ≠ j → ∀ a b c d, (a = 0 → b = 0) → (c = 0 → d = 0) →
    ∃ t : F, Bit t ∧ q (Pi.single i a + Pi.single j c,Pi.single i b + Pi.single j d,
      u i a b + u j c d + t • E) = 0
  units : ∀ x i, x i ≠ 0 → q (x,Pi.single i 1,if x i = 1 then u i 1 1 else 0) = 0

theorem shared : Shared (combined e f) (writer e) (primary G B D L (correction H)) :=
  ⟨single e f,fun _ _ h => double e f h,increments e f⟩

end Hexagon
end Mettapedia.Combinatorics.WitnessRigidity
