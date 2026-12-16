import Mettapedia.Combinatorics.WitnessRigidity.CoreSize
import Mettapedia.Combinatorics.WitnessRigidity.Endpoint

/-!
# The remaining finite part of an endpoint support

Adding coordinates to a lossless affine projection preserves affine
recovery. Project onto exactly m+2 coordinates, extending the projected
table by ignoring the other bits. Its density at the endpoint is
three eighths. The interaction can be confined to six of the retained
coordinates under the same finite hypothesis as the spin theorem.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Y y x z : Finset ι}
variable {f g h : Finset ι → F} {D : Finset (Finset ι)}

variable {S T : Finset ι} {m : ℕ}

omit [Fintype ι] in
theorem AffineProjection.enlarge {K : Type*} [Field K] {u : Finset ι → K}
    (a : AffineProjection u S) (st : S ⊆ T) : AffineProjection u T := by
  intro i
  obtain ⟨L,hL,h⟩ := a i
  refine ⟨_,hL.limit S,?_⟩
  intro x hx
  rw [inter_assoc,inter_eq_right.mpr st,h x hx]

omit [Fintype ι] in
theorem sum_free (g : Finset ι → ℕ) (h : Disjoint S T) :
    ∑ x ∈ (S ∪ T).powerset, g (x ∩ S) = 2^T.card * ∑ x ∈ S.powerset, g x := by
  induction T using Finset.induction_on with
  | empty =>
    rw [union_empty,card_empty,pow_zero,one_mul]
    exact sum_congr rfl fun x hx => by rw [inter_eq_left.mpr (mem_powerset.mp hx)]
  | @insert i T hi ih =>
    obtain ⟨hn,hs⟩ := disjoint_insert_right.mp h
    have ne : i ∉ S ∪ T := by simp [hn,hi]
    rw [union_insert, sum_powerset_insert ne, card_insert_of_notMem hi,pow_succ]
    simp_rw [insert_inter_of_notMem hn,ih hs]
    ring

theorem AffineProjection.projected_weight (a : AffineProjection f S) :
    weight (projected f S) = 2^(Fintype.card ι - S.card) * weight f := by
  have b := sum_free (fun y => Spin.present (face f S y)) (disjoint_compl_right (a := S))
  rw [union_compl,powerset_univ,card_compl] at b
  rw [← Spin.present_sum]
  have e (x) : Spin.present (projected f S x) = Spin.present (face f S (x ∩ S)) := by
    simp [projected,signed,Spin.present]
  rw [sum_congr rfl (fun x _ => e x),b]
  have h : ∑ y ∈ S.powerset, Spin.present (face f S y) = weight (face f S) :=
    sum_presence _ S (fun _ hy => face_zero_outside f hy)
  rw [h]
  exact congrArg _ (weight_transfer a.injective)

theorem Vanishes.project_two (h : Vanishes f m) (hm : m+2 ≤ Fintype.card ι)
    (hw : 0 < weight f) (t : 2 * weight f ≤ 3 * 2^m) :
    ∃ S, S.card = m+2 ∧ AffineProjection f S ∧
      DegreeLE (projected f S) 2 ∧ 8 * weight (projected f S) ≤ 3 * 2^Fintype.card ι := by
  obtain ⟨T,_,ht,a,_⟩ := (Vanishes.endpoint_iff hw t).mp h
  obtain ⟨S,hs,hc⟩ := exists_superset_card_eq ht hm
  have b := a.enlarge hs
  refine ⟨S,hc,b,?_,?_⟩
  · exact ((h.projected_cost _).mono (by omega : S.card - m ≤ 2)).degree
  rw [b.projected_weight,hc]
  have e : 2^(Fintype.card ι - (m+2)) * (2^m * 4) = 2^Fintype.card ι := by
    rw [show 4 = (2:ℕ)^2 by decide,← pow_add,← pow_add,Nat.sub_add_cancel hm]
  have r := Nat.mul_le_mul_left (4 * 2^(Fintype.card ι - (m+2))) t
  nlinarith only [r,e]

theorem Vanishes.endpoint_core (h : Vanishes f m) (hm : m+2 ≤ Fintype.card ι)
    (t : 2 * weight f = 3 * 2^m) (base : Spin.ThroughEight (Option ι)) :
    ∃ S T : Finset ι, S.card = m+2 ∧ T ⊆ S ∧ T.card ≤ 6 ∧ AffineProjection f S ∧
      DegreeLE (projected f S) 2 ∧ ∀ x, projected f S (x ∩ T) = projected f S x := by
  obtain ⟨S,hc,b,hd,_⟩ := h.project_two hm
    (by have := Nat.two_pow_pos m; omega) t.le
  have eq : 8 * weight (projected f S) = 3 * 2^Fintype.card ι := by
    rw [b.projected_weight,hc]
    calc
      _ = 2^(Fintype.card ι - (m+2)) * ((2 * weight f) * 4) := by ring
      _ = 3 * (2^(Fintype.card ι - (m+2)) * 2^(m+2)) := by rw [t,pow_add]; ring
      _ = _ := by rw [← pow_add,Nat.sub_add_cancel hm]
  obtain ⟨T,sz,e⟩ := Spin.endpoint_core hd eq base
  refine ⟨S,T ∩ S,hc,inter_subset_right,(card_le_card inter_subset_left).trans sz,
    b,hd,?_⟩
  intro x
  rw [← inter_assoc,← e x]
  simp [projected,inter_assoc]

end Mettapedia.Combinatorics.WitnessRigidity
