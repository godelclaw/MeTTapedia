import MettapediaFourColor.StraightPoleSecondFive
import MettapediaFourColor.StraightPoleThirds

/-!
# The neighbour of a positive large vertex leaves exactly two pentagons
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Finite W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

variable {m : ℕ} (big : 7 ≤ m) (deg : G.degree v = m)
    (u : Fin m → W) (inj : Function.Injective u)
    (near : ∀ i, G.Adj v (u i))
    (hot : G.degree v < (rim_fives G v).card + 6)

omit [Finite W] in
include deg big hot inj near in
theorem inner_run (w : 7 ≤ G.degree (u ⟨0,by omega⟩))
    (a : G.degree (u ⟨1,by omega⟩) = 6)
    (b : G.degree (u ⟨2,by omega⟩) = 6)
    (l : G.degree (u ⟨m-2,by omega⟩) = 6)
    (r : G.degree (u ⟨m-1,by omega⟩) = 6)
    (i : Fin m) (lo : 3 ≤ i.val) (hi : i.val + 2 < m) : G.degree (u i) = 5 := by
  classical
  let t : Finset (Fin m) := {⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩,
    ⟨m-2,by omega⟩,⟨m-1,by omega⟩,i}
  have card : t.card = 6 := by
    unfold t
    repeat' rw [Finset.card_insert_of_notMem]
    all_goals simp only [Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff,Finset.card_singleton]
    all_goals omega
  by_contra miss
  have sub : t.image u ⊆ (G.neighborFinset v).filter (fun x => ¬G.degree x = 5) := by
    intro x mem
    obtain ⟨j,h,rfl⟩ := Finset.mem_image.mp mem
    refine Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr (near j),?_⟩
    simp only [t,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  have s := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj,card] at s
  have bal := (G.neighborFinset v).card_filter_add_card_filter_not (fun x => G.degree x = 5)
  rw [card_neighborFinset_eq_degree] at bal
  unfold rim_fives at hot
  omega

end
end FourColor.Augment.Local.Straight.Surround
