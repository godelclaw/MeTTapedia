import MettapediaFourColor.StraightPoleTurn
import MettapediaFourColor.StraightPoleFive

/-!
# The price of avoiding two companions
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

open Fin.NatCast

omit [Finite W] [G.LocallyFinite] in
theorem thirds {n : ℕ} (f : Index n → Prop) [DecidablePred f]
    (no : ∀ i, f (i - 1) → f i → f (i + 1) → False) :
    3 * (Finset.univ.filter f).card ≤ 2 * (n + 5) := by
  let c (i : Index n) := if f i then 1 else 0
  have two (i : Index n) : c (i - 1) + c i + c (i + 1) ≤ 2 := by
    unfold c
    split_ifs <;> first | omega | exact (no i (by assumption) (by assumption) (by assumption)).elim
  have small := Finset.sum_le_sum (s := Finset.univ) fun i _ => two i
  have prev : (∑ i, c (i - 1)) = ∑ i, c i := by
    have eq : (∑ i : Index n, c (i + 1-1)) = ∑ i, c (i - 1) :=
      Equiv.sum_comp (Equiv.addRight (1 : Index n)) (fun i => c (i - 1))
    refine eq.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    exact congrArg c (by abel)
  have forward : (∑ i, c (i + 1)) = ∑ i, c i :=
    Equiv.sum_comp (Equiv.addRight (1 : Index n)) c
  have cnt : (∑ i, c i) = (Finset.univ.filter f).card := by
    unfold c
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,prev,forward,cnt,
    Finset.sum_const,Finset.card_univ,smul_eq_mul,Fintype.card_fin] at small
  omega

def rim_fives (G : SimpleGraph W) [G.LocallyFinite] (v : W) :=
  (G.neighborFinset v).filter (fun a => G.degree a = 5)

include geo in
theorem third_bound (high : 7 ≤ G.degree v) (no : ¬Fan G v) :
    3 * (rim_fives G v).card ≤ 2 * G.degree v := by
  classical
  obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := v)).mp (by omega)
  let d : G.Dart := ⟨(v,x),e⟩
  let n := G.degree v - 5
  have deg : G.degree v = n + 5 := (Nat.sub_add_cancel (by omega)).symm
  let z : Index n → W := petal R d
  let f (i) := G.degree (z i) = 5
  have edge := petal_edge_iff R d geo.cyclic (n := n) deg geo.triangular geo.triangle_facial
  have near (i) : G.Adj v (z i) := petal_adjacent R d i
  have free (i) (l : f (i - 1)) (h : f i) (r : f (i + 1)) : False := by
    exact no ⟨_,_,_,near i,near (i - 1),near (i + 1),
      (edge _ _).mpr (.inr (sub_add_cancel _ _).symm),(edge _ _).mpr (.inl rfl),
      fun eq => steps i (petal_injective R d geo.cyclic deg eq),h,l,r⟩
  have sub : rim_fives G v ⊆ (Finset.univ.filter f).image z := by
    intro a ha
    obtain ⟨m,h⟩ := Finset.mem_filter.mp ha
    obtain ⟨i,hi⟩ := WheelNeighborhood.covers R d geo.cyclic (n := n+5) deg
      ((G.mem_neighborFinset _ _).mp m)
    have t : z i = a := hi
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by unfold f; rwa [t]⟩,t⟩
  have card := (Finset.card_le_card sub).trans Finset.card_image_le
  have few := thirds f free
  omega

end
end FourColor.Augment.Local.Straight.Surround
