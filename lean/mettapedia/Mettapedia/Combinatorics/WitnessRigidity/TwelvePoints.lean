import Mettapedia.Combinatorics.WitnessRigidity.TripleZeros
import Mettapedia.Combinatorics.WitnessRigidity.Inverse

/-!
# An endpoint indicator on ten physical bits

Duplicate each of the five ordinary bits of the conference section.
The double copy gives even parity. Vanishing of all two-coordinate
moments proves the degree bound.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace ConferenceSection

abbrev Site := Bool × Fin 5

def point (x : ℕ) : Finset Site :=
  (univ : Finset Bool) ×ˢ (univ.filter fun i : Fin 5 => x.testBit i.val)

def accepted (i : Fin 12) := point (good i.val)
def rejected (i : Fin 20) := point (bad i.val)

def support : Finset (Finset Site) := univ.image accepted

def table (x : Finset Site) : F := if x ∈ support then 1 else 0

theorem indicator : Indicator table := by
  intro x
  unfold table
  split <;> simp

theorem mem_point (p : Site) (x : ℕ) : p ∈ point x ↔ x.testBit p.2.val := by
  simp [point]

theorem point_bit (p : Site) (x : ℕ) : bit F p (point x) = feature p.2.castSucc x := by
  have ne : p.2.val ≠ 5 := (Fin.isLt _).ne
  simp [feature,bit,mem_point,ne]

theorem same_bits {x y : ℕ} (h : point x = point y) (i : Fin 5) :
    x.testBit i.val = y.testBit i.val := by
  have e := congrArg (fun s => (true,i) ∈ s) h
  simpa only [mem_point,eq_iff_iff,Bool.coe_iff_coe] using e

theorem accepted_inj : Function.Injective accepted := by
  have ok : ∀ i j : Fin 12, (∀ a : Fin 5,
      (good i.val).testBit a.val = (good j.val).testBit a.val) → i = j := by decide +kernel
  exact fun i j h => ok i j (same_bits h)

theorem rejected_inj : Function.Injective rejected := by
  have ok : ∀ i j : Fin 20, (∀ a : Fin 5,
      (bad i.val).testBit a.val = (bad j.val).testBit a.val) → i = j := by decide +kernel
  exact fun i j h => ok i j (same_bits h)

theorem rejected_out (t : Fin 20) : table (rejected t) = 0 := by
  have ok : ∀ i : Fin 12, ∀ j : Fin 20, ¬ (∀ a : Fin 5,
      (good i.val).testBit a.val = (bad j.val).testBit a.val) := by decide +kernel
  apply ite_eq_right
  intro h
  obtain ⟨i,_,e⟩ := mem_image.mp h
  exact ok i t (same_bits e)

theorem accepted_in (t : Fin 12) : table (accepted t) ≠ 0 := by
  rw [table,ite_eq_left (show accepted t ∈ support from mem_image_of_mem _ (mem_univ t))]
  exact one_ne_zero

theorem weight_eq : weight table = 12 := by
  have h : (univ.filter fun x => table x ≠ 0) = support := by ext; simp [table]
  rw [weight,h,support,card_image_of_injective _ accepted_inj,card_univ,Fintype.card_fin]

theorem sign (x : ℕ) : (-1:F)^(point x).card = 1 := by
  rw [point,card_product,card_univ,Fintype.card_bool,pow_mul,neg_one_sq,one_pow]

def absent (i : Fin 6) (x : ℕ) : F :=
  if i.val = 5 ∨ x.testBit i.val = false then 1 else 0

theorem moment (i j : Fin 6) :
    ∑ t : Fin 12, absent i (good t.val) * absent j (good t.val) = 0 := by
  revert i j
  decide +kernel

theorem restricted_sum (S : Finset Site) :
    face (twist table) S ∅ =
      ∑ i : Fin 12, if accepted i ∩ S = ∅ then (1:F) else 0 := by
  have cells : cell (twist table) S ∅ = support.filter (fun x => x ∩ S = ∅) := by
    ext x; simp [mem_cell,twist_ne,table]
  rw [face_eq_sum,cells,sum_filter,support,sum_image accepted_inj.injOn]
  apply sum_congr rfl
  intro i _
  have ok := accepted_in i
  have b : table (accepted i) = 1 := (indicator _).resolve_left ok
  rw [twist,b,mul_one,accepted,sign]

theorem monomial (S : Finset Site) (hs : S.card < 3) :
    ∃ i j : Fin 6, ∀ x : ℕ, (if point x ∩ S = ∅ then (1:F) else 0) = absent i x * absent j x := by
  rcases Nat.eq_zero_or_pos S.card with e|e
  · rw [card_eq_zero.mp e]
    exact ⟨5,5,fun x => by simp [absent]⟩
  by_cases hn : S.card = 1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp hn
    refine ⟨i.2.castSucc,5,fun x => ?_⟩
    simp [← disjoint_iff_inter_eq_empty,mem_point,absent,(Fin.isLt i.2).ne]
  obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp (show S.card = 2 by omega)
  refine ⟨i.2.castSucc,j.2.castSucc,fun x => ?_⟩
  simp [← disjoint_iff_inter_eq_empty,disjoint_insert_right,mem_point,absent,
    (Fin.isLt i.2).ne,(Fin.isLt j.2).ne,mul_ite,ite_and]
  split_ifs <;> rfl

theorem degree : DegreeLE table 7 := by
  rw [degree_iff,show Fintype.card Site - 7 = 3 by simp [Site]]
  intro S hs
  obtain ⟨i,j,e⟩ := monomial S hs
  refine (restricted_sum S).trans (Eq.trans ?_ (moment i j))
  exact sum_congr rfl fun t _ => e (good t.val)

end ConferenceSection

end Mettapedia.Combinatorics.WitnessRigidity
