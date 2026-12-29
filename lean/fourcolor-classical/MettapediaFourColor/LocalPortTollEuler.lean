import MettapediaFourColor.StraightRelayPairs
import MettapediaFourColor.LocalPortTollTransfer
import MettapediaFourColor.LocalPortFloodDirectionCount
import MettapediaFourColor.LocalPortFloodPressure

/-!
# How many fives must take part in contacts?
-/
namespace FourColor.Augment.Local.Straight.Surround.Toll
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Dual.Moment Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W} {n m : ℕ} [NeZero n] [NeZero m] {r : Fin n → W} {s : Fin m → W}

open Port.Height.Flood

def net (R : Data G) (x : W) := ∑ y ∈ G.neighborFinset x, price R x y

def debit (G : SimpleGraph W) [G.LocallyFinite] (x : W) :=
  rent (G.degree x) (rim_fives G x).card

theorem count_at (h : RimAt R x r) :
    mouths (tags G r) = (rim_fives G x).card := by
  let l := (List.finRange n).filter fun i => tags G r i == 5
  have d : l.Nodup := (List.nodup_finRange n).filter _
  have mem (i : Fin n) : i ∈ l.toFinset ↔ G.degree (r i) = 5 := by
    simp only [l,List.mem_toFinset,List.mem_filter,List.mem_finRange,true_and,beq_iff_eq,tags]
    omega
  change l.length = _
  rw [← List.toFinset_card_of_nodup d]
  refine Finset.card_bij (fun i _ => r i) ?_ ?_ ?_
  · intro i e
    exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset x _).mpr (h.spoke i),(mem i).mp e⟩
  · exact fun i _ j _ e => h.dist e
  intro v hv
  obtain ⟨a,b⟩ := Finset.mem_filter.mp hv
  obtain ⟨i,rfl⟩ := h.covers ((G.mem_neighborFinset _ _).mp a)
  exact ⟨i,(mem i).mpr b,rfl⟩

variable [Finite W] (geo : WheelGeometricDomain.Data R) (quiet : Quiet R)
include geo quiet

theorem outgoing (x : W) :
    84 * (6 - (G.degree x : ℤ)) ≤ net R x + 14 * debit G x := by
  by_cases small : G.degree x ≤ 7
  · have size := geo.minimum_degree x
    have : NeZero (G.degree x) := ⟨by omega⟩
    obtain ⟨y,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := x)).mp (by omega)
    obtain ⟨r,h,_,_⟩ := rows geo rfl e
    have sum := (score (reading_tags geo r) (quiet.star rfl small h) size small).1
    rw [← total_at geo rfl h] at sum
    rw [count_at h] at sum
    apply sum.trans_eq
    unfold debit
    congr 1
    refine Finset.sum_bij (fun i _ => r i) ?_ ?_ ?_ ?_
    · exact fun i _ => (G.mem_neighborFinset x _).mpr (h.spoke i)
    · exact fun i _ j _ eq => h.dist eq
    · intro v hv
      obtain ⟨i,rfl⟩ := h.covers ((G.mem_neighborFinset _ _).mp hv)
      exact ⟨i,Finset.mem_univ _,rfl⟩
    intro i _
    rw [price,ite_eq_left small]
  have : debit G x = 0 := by unfold debit rent; split_ifs <;> omega
  simp only [this,net,price,ite_eq_right small,Finset.sum_const,card_neighborFinset_eq_degree,
    nsmul_eq_mul]
  omega

variable [Fintype W]
theorem balanced : (∑ x, net R x) ≤ 0 := by
  let t (i j : W) := if G.Adj i j then price R i j else 0
  have two (i j) : t i j + t j i ≤ 0 := by
    by_cases h : G.Adj i j
    · simpa only [t,ite_eq_left h,ite_eq_left h.symm] using compatible geo quiet h
    simp [t,h,mt Adj.symm h]
  have line (i) : ∑ j, t i j = net R i := by
    unfold t
    rw [← Finset.sum_filter]
    have eq : Finset.univ.filter (G.Adj i) = G.neighborFinset i := by ext; simp
    rw [eq,net]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => two i j
  simp only [Finset.sum_add_distrib,Finset.sum_const_zero,line] at h
  have eq : (∑ i, ∑ j, t j i) = ∑ j, net R j := by rw [Finset.sum_comm]; simp only [line]
  rw [eq] at h
  omega

omit quiet [Finite W] in
theorem curvature (balance : (Fives G).card + 6 * (LargeFaces G).card =
    (Directions G).card + 12) : ∑ x, 84 * (6 - (G.degree x : ℤ)) = 1008 := by
  have dirs : (Directions G).card = ∑ p ∈ LargeFaces G, G.degree p := by
    rw [Directions,Finset.card_sigma]
    exact Finset.sum_congr rfl fun p _ => card_neighborFinset_eq_degree G p
  have point (x) : 6 - (G.degree x : ℤ) =
      (if G.degree x = 5 then 1 else 0) +
      (if 7 ≤ G.degree x then 6 - (G.degree x : ℤ) else 0) := by
    have := geo.minimum_degree x
    split_ifs <;> omega
  rw [← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun x _ => point x]
  rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter]
  change 84 * ((∑ _x ∈ Fives G, (1 : ℤ)) + ∑ x ∈ LargeFaces G, (6 - (G.degree x : ℤ))) = 1008
  rw [Finset.sum_const,Finset.sum_sub_distrib,Finset.sum_const,← Nat.cast_sum,← dirs]
  simp only [nsmul_eq_mul]
  omega

/-- The budget is independent of the total number of vertices. -/
theorem pressure (balance : (Fives G).card + 6 * (LargeFaces G).card =
    (Directions G).card + 12) : 72 ≤ ∑ x, debit G x := by
  have q := Finset.sum_le_sum (s := Finset.univ) fun v _ => outgoing geo quiet v
  rw [curvature geo balance,Finset.sum_add_distrib,← Finset.mul_sum,← Nat.cast_sum] at q
  have b := balanced geo quiet
  omega

def involved (G : SimpleGraph W) [G.LocallyFinite] :=
  (Fives G).filter fun x => (rim_fives G x).Nonempty

omit quiet geo [Finite W] in
theorem partner_limit :
    (∑ x, debit G x) ≤ 3 * Relay.partners G := by
  unfold debit rent Relay.partners
  rw [← Finset.sum_filter,Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => min_le_left _ _

omit quiet geo [Finite W] in
theorem vertex_limit :
    (∑ x, debit G x) ≤ 5 * (involved G).card := by
  have z : ∀ x, debit G x ≤ if x ∈ involved G then 5 else 0 := by
    intro x
    unfold debit rent
    by_cases h : x ∈ involved G
    · rw [ite_eq_left h]; split_ifs <;> omega
    rw [ite_eq_right h]
    split_ifs with f
    · have a : (rim_fives G x).card = 0 := by
        by_contra! p
        exact h (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,f⟩,
          Finset.card_pos.mp (by omega)⟩)
      omega
    exact le_rfl
  refine (Finset.sum_le_sum fun i _ => z i).trans ?_
  simp [mul_comm]

theorem contacts (balance : (Fives G).card + 6 * (LargeFaces G).card =
    (Directions G).card + 12) : 24 ≤ Relay.partners G ∧ 15 ≤ (involved G).card := by
  have := pressure geo quiet balance
  have := partner_limit (G := G)
  have := vertex_limit (G := G)
  omega

theorem inevitable (balance : (Fives G).card + 6 * (LargeFaces G).card =
    (Directions G).card + 12) (sep : Relay.Separate G) : False := by
  have h := (contacts geo quiet balance).1
  rw [Relay.none sep] at h
  omega

end

end FourColor.Augment.Local.Straight.Surround.Toll
