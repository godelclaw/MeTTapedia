import MettapediaFourColor.FiveCylinderOptimalReduction

/-!
# No fixed number of closed stars contains the selected sites

The two caps and each intermediate band must meet the chosen colour.
A closed neighbourhood meets at most four of these successive regions.
The same bound therefore applies to the hubs of every cancelling program.
-/

namespace FourColor.FiveCylinderPalette
open CylinderDarts FiveCylinder FiveBandPalette
open Mettapedia.GraphTheory.FourColor GoertzelV24FaceDualConnectedness
open PolygonHoleBatch
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {k t : ℕ}

def level : V k → ℕ
  | .inr false => 0
  | .inr true => k+3
  | .inl (r,_) => r.val+1

private theorem close {x y : V k} (edge : (G k).Adj x y) :
    level x ≤ level y + 1 ∧ level y ≤ level x + 1 := by
  obtain ⟨d,rfl,rfl⟩ := edge
  change level (source k cycle d) ≤ level (source k cycle (flip k cycle d)) + 1 ∧
    level (source k cycle (flip k cycle d)) ≤ level (source k cycle d) + 1
  rw [reverse_source_target]
  rcases d with ⟨⟨kind,p⟩,i⟩
  rcases kind with cap | ⟨side,r⟩
  · cases cap <;> fin_cases p <;> simp [level,source,face]
  · cases side <;> fin_cases p <;> simp [level,source,face,lower,upper]

theorem crossing (C : (G k).Coloring (Fin 4)) (j : Fin (k + 3)) :
    ∃ x, C x = 3 ∧ j.val ≤ level x ∧ level x ≤ j.val + 1 := by
  by_contra! misses
  have zero (r : Row k) (lo : j.val ≤ r.val+1) (hi : r.val+1 ≤ j.val+1) :
      cost (row C r) = 0 := by
    have free (i) : row C r i ≠ 3 := fun e => (misses (.inl (r,i)) e lo).not_ge hi
    simp [cost,unitCost,free]
  have h := fits C
  by_cases top : j.val = 0
  · have off : C (.inr false) ≠ 3 := fun e =>
      (misses _ e (by simp [top,level])).not_ge (by simp [level])
    have needed := pole_cost (h.2.2 0).1 h.1
    rw [lower_zero,zero 0 (by omega) (by simp [top]),unitCost,ite_eq_right off] at needed
    omega
  by_cases bottom : j.val = k+2
  · have off : C (.inr true) ≠ 3 := fun e =>
      (misses _ e (by simp [bottom,level])).not_ge (by simp [level,bottom])
    have needed := pole_cost (h.2.2 (Fin.last k)).2.1 h.2.1
    rw [upper_last,zero _ (by simp [bottom]) (by simp [bottom]),unitCost,ite_eq_right off] at needed
    omega
  let r : Band k := ⟨j.val-1,by omega⟩
  have needed := band_cost (h.2.2 r)
  have low : (lower r).val = j.val-1 := rfl
  have high : (upper r).val = j.val-1+1 := rfl
  rw [zero _ (by omega) (by omega),zero _ (by omega) (by omega)] at needed
  omega

theorem stars (centres : Fin t → V k)
    (inside : TriangleFront.Localized (G k) {x | ∃ i, x ∈ TriangleFront.ball (G k) (centres i)}) :
    k+3 ≤ 4*t := by
  obtain ⟨C,zone⟩ := inside
  have assign (j : Fin (k + 3)) : ∃ i, level (centres i) ≤ j.val + 2 ∧
      j.val ≤ level (centres i) + 1 := by
    obtain ⟨x,hit,lo,hi⟩ := crossing C j
    obtain ⟨i,near⟩ := zone x hit
    refine ⟨i,?_⟩
    rcases near with rfl | edge
    · omega
    · have := close edge
      omega
  choose centre bound using assign
  let slot (j : Fin (k + 3)) : Fin 4 :=
    ⟨j.val + 2 - level (centres (centre j)),by have := bound j; omega⟩
  have unique : Function.Injective (fun j => (slot j,centre j)) := by
    intro i j eq
    have same := congrArg Prod.snd eq
    have position := congrArg (fun u => u.1.val) eq
    change centre i = centre j at same
    change i.val + 2 - level (centres (centre i)) = j.val + 2 - level (centres (centre j))
      at position
    have a := bound i
    have b := bound j
    rw [same] at position a
    exact Fin.ext (by omega)
  simpa only [Fintype.card_prod,Fintype.card_fin] using Fintype.card_le_of_injective _ unique

theorem hubs_spread {n : ℕ} {hubs : Fin n → V k} (a : Admissible (R k) hubs)
    (p : Program (R k) (geometry k) hubs) (cancel : p.output.Cancel) (centres : Fin t → V k)
    (cover : ∀ i, ∃ j, hubs i ∈ TriangleFront.ball (G k) (centres j)) : k+3 ≤ 4*t :=
  stars centres ((PolygonSupportMinimum.localized_iff (geometry k) (degrees k)
    (simple_at k) _).mpr ⟨n,hubs,a,p,cancel,cover⟩)

end
end FourColor.FiveCylinderPalette
