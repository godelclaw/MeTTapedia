import Mettapedia.Combinatorics.WitnessRigidity.PercentProduct

/-!
# From released edges to a separate test for every anchor
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass RereadGap
open scoped Classical

noncomputable section

variable {I A B J : Type*}
variable {L : Reader I A} {R : Reader I B} {E : A → B → Prop} {edge : I → I → Prop}
variable {p : Bits I → A} {s : Bits I → B} {w m : Bits I → ℝ}
variable {x y z : Bits I} {a : A} {b : B}
variable {u v : J → I} {r : ℕ} {t : ℝ}
variable {i j : I} {S T : Finset I}
variable {D : Type*} [Fintype D] {l d : D → I} [Fintype I] [Fintype J] {e : ℕ}

/-- Statistics after exterior observations. Both readings are counted
if the two readers share both endpoints. -/
structure Bounds (l d : D → I) (S T : Finset I) (x : Bits I) (r e : ℕ) : Prop where
  repeats : ((S ∩ T) ∩ endsOf l d univ).card ≤ r
  quiet : ∀ k, sharedAt S T (l k) (d k) → x (l k) = false ∧ x (d k) = false
  active : (activeEdges l d x S T).card ≤ e

omit [Fintype J] in
theorem Bounds.ratio (hb : Bounds l d S T x r e)
    (hm : Distribution m) (hx : m x ≠ 0)
    (ht : 0 ≤ t) (hl : t < 1) (hd : Pairs l d) (he : ∀ k, Isolated m (l k) (d k) t)
    (hf : FrozenOff m x (S ∪ T) univ l d) :
    Ratio m x S T ((1+t)^e / (1-t)^r) := by
  have hn := sub_pos.mpr hl
  rw [Ratio,div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < (1-t)^r),mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hn.le (by linarith) hb.repeats) (cyl_pos hm x _))
    ((edge_product hm ht hl hx hd he hf hb.quiet).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith : 1 ≤ 1+t) hb.active)
        (mul_nonneg (cyl_pos hm _ _) (cyl_pos hm _ _))))

omit [Fintype I] in
theorem count_common (hu : Function.Injective u) (hh : ∀ j, u j ∈ endsOf l d univ)
    (hb : Bounds l d (L.reads a) (R.reads b) x r e) :
    (common L R a b u).card ≤ r := by
  refine le_trans ?_ hb.repeats
  refine card_le_card_of_injOn u ?_ hu.injOn
  intro j hj
  exact mem_inter.mpr ⟨mem_inter.mpr (mem_filter.mp hj).2,hh j⟩

omit [Fintype I] in
theorem guard_of_bounds (hp : Pairs u v) (hl : ∀ j, Link l d (u j) (v j))
    (hf : ∀ ⦃a b⦄, E a b → ∃ x, Fits L a x ∧ Fits R b x ∧
        Bounds l d (L.reads a) (R.reads b) x r e) :
    Guard L R E u v r := by
  have hh (j) : u j ∈ endsOf l d univ ∧ v j ∈ endsOf l d univ := by
    obtain ⟨k,hk⟩ := hl j
    have hu := ends_mem (u := l) (v := d) (mem_univ k)
    rcases hk with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [← h₁,← h₂]
    · exact hu
    · exact hu.symm
  constructor
  · intro a b he
    obtain ⟨_,_,_,hb⟩ := hf he
    exact count_common hp.1 (fun j => (hh j).1) hb
  · intro a b he
    obtain ⟨_,_,_,hb⟩ := hf he
    exact count_common hp.2.1 (fun j => (hh j).2) hb
  · intro a b he
    obtain ⟨x,ha,hb,hx⟩ := hf he
    refine ⟨x,ha,hb,?_⟩
    intro j hj
    have hs : sharedAt (L.reads a) (R.reads b) (u j) (v j) :=
      by simpa [sharedAt,common] using hj
    obtain ⟨k,hk⟩ := hl j
    rcases hk with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [← h₁,← h₂] at hs ⊢
    · exact hx.quiet k hs
    · exact (hx.quiet k (Or.symm hs)).symm

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
