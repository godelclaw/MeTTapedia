import MettapediaFourColor.StraightPoleShortGain

/-!
# Reanchoring a cyclic rim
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

open Port.Wheel Parallel

include geo in
theorem petal_turn {n : ℕ} (d : G.Dart) (hub : G.degree d.fst = n + 5)
    (j i : Index n) : petal R (WheelNeighborhood.around R d j.val) i =
      petal R d (j + i) := by
  change ((R.vertexRotation ^ i.val) ((R.vertexRotation ^ j.val) d)).snd =
    ((R.vertexRotation ^ (j+i).val) d).snd
  rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_comm i.val, Fin.val_add]
  by_cases a : j.val + i.val < n + 5
  · rw [Nat.mod_eq_of_lt a]
  have sub : j.val + i.val - (n+5) < n+5 := by omega
  rw [Nat.mod_eq_sub_mod (le_of_not_gt a), Nat.mod_eq_of_lt sub]
  have e : (R.vertexRotation ^ (n + 5)) d = d := by
    rw [← hub]
    exact FacialStarCompletion.pow_degree R geo.cyclic d
  have t := congrArg (R.vertexRotation ^ (j.val+i.val-(n+5))) e
  rw [← Equiv.Perm.mul_apply, ← pow_add,Nat.sub_add_cancel (le_of_not_gt a)] at t
  exact congrArg (fun z : G.Dart => z.snd) t

def FitsRim (R : Data G) (v : W) :=
  ∃ (d : G.Dart) (n k : ℕ) (_nz : NeZero k) (L : Layout n k),
    d.fst = v ∧ G.degree d.fst = n + 5 ∧ Row.Numbered L ∧ Row.Repair L ∧
      ∀ i, G.degree (petal R d (-i)) ≤ L.width i + 4

include geo in
theorem fit_rim {n k : ℕ} [NeZero k] {L : Layout n k} (numbered : Row.Numbered L)
    (win : Row.Repair L) (d : G.Dart) (hub : G.degree d.fst = n + 5)
    (low : ∀ i : Index n, G.degree (petal R d i) = 5 ∨ G.degree (petal R d i) = 6)
    (j : Index n) (mark : ∀ i, L.width i = 1 →
      j-i ∈ Finset.univ.filter fun t => G.degree (petal R d t) = 5) :
    FitsRim R d.fst := by
  let e := WheelNeighborhood.around R d j.val
  have first : e.fst = d.fst := WheelNeighborhood.around_fst R d _
  refine ⟨e,n,k,inferInstance,L,first,by rw [first,hub],numbered,win,?_⟩
  intro i
  unfold e
  rw [petal_turn geo d hub, ← sub_eq_add_neg]
  have h := low (j-i)
  have w := numbered.1.1 i
  by_cases one : L.width i = 1
  · have t := (Finset.mem_filter.mp (mark i one)).2
    omega
  omega

end
end FourColor.Augment.Local.Straight.Surround
