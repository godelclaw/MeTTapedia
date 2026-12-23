import Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepairLast

/-!
# Within the unit-drift region every suffix can be straightened
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
open Finset PathRepair
open scoped Classical
variable {n k b i r d L : ℕ} {x y z : Clock}


theorem neighbor (h : Near n x y) (hi : i ≤ n) : (y i-x i).natAbs ≤ 1 := by
  obtain ⟨j,hj,he,ha⟩ := h
  by_cases hh : i = j
  · rwa [hh]
  rw [ha i hi hh]
  simp

theorem promote (h : Fixed n x y) : Smooth (n+1) (aligned n x) (aligned n y) := by
  have hh := neighbor h.2.2.2 le_rfl
  let a := x n + y n
  have hx : (a-2*x n).natAbs ≤ 1 := by unfold a; omega
  have hy : (a-2*y n).natAbs ≤ 1 := by unfold a; omega
  have ht := follow h hx hy
  have hl : Fixed (n+1) (aligned n x) (setLast n x a) := by
    refine same_prefix (aligned_fine h.1) ht.1 ?_ ?_
    · intro i hi
      rw [aligned,past _ _ hi,past _ _ hi]
    simpa [setLast,aligned] using hx
  have hr : Fixed (n+1) (setLast n y a) (aligned n y) := by
    refine same_prefix ht.2.1 (aligned_fine h.2.1) ?_ ?_
    · intro i hi
      rw [aligned,past _ _ hi,past _ _ hi]
    simp only [setLast,aligned,↓reduceIte]
    omega
  exact .tail (.tail (.single hl) ht) hr

theorem longer (h : Smooth n x y) : Smooth (n+1) (aligned n x) (aligned n y) := by
  induction h with
  | single h => exact promote h
  | tail _ h ih => exact ih.trans (promote h)

theorem straight (hx : fine n x) : Smooth n x (line (x 0)) := by
  induction n with
  | zero =>
    have h₀ : x 0 = line (x 0) 0 := by simp [line]
    refine .single ⟨hx,steady _ 0,h₀,⟨0,le_rfl,?_,fun j hj he => by omega⟩⟩
    rw [← h₀]
    simp
  | succ n ih =>
    have hh : fine n x := fun i hi => hx i (by omega)
    have h : Fixed (n+1) x (aligned n x) := by
      refine same_prefix hx (aligned_fine hh) (fun _ hi => (past _ _ hi).symm) ?_
      have he := hx n (by omega)
      unfold drift at he
      simp only [aligned,setLast,↓reduceIte]
      omega
    have he : aligned n (line (x 0)) = line (x 0) := by
      funext i
      unfold aligned setLast
      split
      · subst i
        unfold line
        rw [pow_succ]
        ring
      rfl
    have ht := longer (ih hh)
    rw [he] at ht
    exact (Relation.TransGen.single h).trans ht

end Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
