import MettapediaFourColor.StraightPoleClusterRemaining

/-!
# Counting pentagons at the ends of runs
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary

namespace EndCount

def vote (G : SimpleGraph W) [G.LocallyFinite] (p a : W) : ℕ :=
  if G.degree p = 5 ∧ G.degree a ≠ 5 ∧ commonTier G a p 5 < 2 then 1 else 0

def castVotes (G : SimpleGraph W) [G.LocallyFinite] (p : W) :=
  ∑ a ∈ G.neighborFinset p, vote G p a

def received (G : SimpleGraph W) [G.LocallyFinite] (a : W) :=
  ∑ p ∈ G.neighborFinset a, vote G p a

def sixAt (G : SimpleGraph W) [G.LocallyFinite] (a : W) :=
  if G.degree a = 6 then received G a else 0

def sixTotal (G : SimpleGraph W) [G.LocallyFinite] :=
  ∑ a, sixAt G a

theorem flip (G : SimpleGraph W) [G.LocallyFinite] :
    ∑ p, castVotes G p = ∑ a, received G a := by
  classical
  have nbr (x) : G.neighborFinset x = Finset.univ.filter (G.Adj x) := by ext; simp
  simp only [castVotes,received,nbr,Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => by rw [adj_comm]

include geo in
theorem split_total :
    ∑ p ∈ Fives G, castVotes G p = (∑ a ∈ LargeFaces G, received G a) + sixTotal G := by
  have f : ∑ p ∈ Fives G, castVotes G p = ∑ p, castVotes G p := by
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro x m off
    have ne : G.degree x ≠ 5 := fun e => off (Finset.mem_filter.mpr ⟨m,e⟩)
    simp [castVotes,vote,ne]
  rw [f,flip,LargeFaces,Finset.sum_filter,sixTotal,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases five : G.degree a = 5
  · simp [received,vote,sixAt,five]
  have := geo.minimum_degree a
  unfold sixAt
  split_ifs <;> omega

variable {n : ℕ}

theorem three_terms (f : Index n → ℕ) (cap : ∀ i, f i + f (i+1) + f (i+1+1) ≤ 2) :
    3 * (∑ i, f i) ≤ 2 * (n+5) := by
  have all := Finset.sum_le_sum (s := Finset.univ) fun i _ => cap i
  have shift (g : Index n → ℕ) : ∑ i, g (i+1) = ∑ i, g i := Equiv.sum_comp (Equiv.addRight (1 : Index n)) g
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,shift (fun i => f (i+1)),shift f,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at all
  omega

include geo in
theorem receive_bound (a : W) : 3 * received G a ≤ 2 * G.degree a := by
  obtain ⟨x,ax⟩ := (degree_pos_iff_exists_adj (G := G) (v := a)).mp
    (lt_of_lt_of_le (by decide : 0 < 5) (geo.minimum_degree _))
  let d : G.Dart := ⟨(a,x),ax⟩
  let n := G.degree a - 5
  have num : G.degree d.fst = n+5 := (Nat.sub_add_cancel (geo.minimum_degree a)).symm
  have eq : G.degree a = n+5 := num
  unfold received
  rw [around_sum d num geo.cyclic (fun p => vote G p a),eq]
  apply three_terms
  intro i
  have one (u) : vote G u a ≤ 1 := by unfold vote; split <;> decide
  have l := one (places R d (i+1))
  have r := one (places R d (i+1+1+1))
  have m := one (places R d (i+1+1))
  by_contra! excess
  have five (y) (hot : 1 ≤ vote G y a) : G.degree y = 5 := by
    unfold vote at hot
    split at hot
    · rename_i h
      exact h.1
    omega
  have left := (tier_of (geo.minimum_degree _)).1.mpr
    (five (places R d (i+1)) (by omega))
  have right := (tier_of (geo.minimum_degree _)).1.mpr
    (five (places R d (i+1+1+1)) (by omega))
  have common : commonTier G a (places R d (i+1+1)) 5 = 2 := by
    have read := two_common geo d num (i+1) 5
    rw [left,right] at read
    exact read
  have zero : vote G (places R d (i+1+1)) a = 0 := by simp [vote,common]
  omega

end EndCount

end
end FourColor.Augment.Local.Straight.Surround
