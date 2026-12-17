import Mettapedia.Combinatorics.WitnessRigidity.AffineSigns

/-!
# Constructing the indicator with a prescribed parity pattern

Keep the original coordinates and add Boolean affine readings.
The total parity of the resulting word supplies exactly the sign
of the given table.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace SignCode

variable {ι J K : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  [Field K] [DecidableEq K] {g : Finset ι → K} {f : Finset J → K}
  {p : Finset ι → Finset J} {q : Finset J → Finset ι} {m : ℕ}
variable {u : J → Live g → B}

def word (u : J → Live g → B) (x : Finset ι) : Finset (ι ⊕ J) :=
  x.disjSum (if e : g x ≠ 0 then univ.filter (fun j => u j ⟨x,e⟩ = 1) else ∅)

def graph (u : J → Live g → B) (y : Finset (ι ⊕ J)) : K :=
  if g y.toLeft ≠ 0 ∧ word u y.toLeft = y then 1 else 0

omit [Fintype ι] [DecidableEq ι] [DecidableEq J] in
theorem word_left (u : J → Live g → B) (x : Finset ι) : (word u x).toLeft = x := by
  simp [word]

omit [Fintype ι] in
theorem graph_on (u : J → Live g → B) (y : Finset (ι ⊕ J)) :
    graph u y ≠ 0 ↔ g y.toLeft ≠ 0 ∧ word u y.toLeft = y := by
  simp [graph]

omit [Fintype ι] in
theorem word_affine (h : ∀ j, u j ∈ library g) : AffineOnSupport g (word u) := by
  rintro (i|j)
  · exact ⟨_,LinearForm.bit K i,fun x _ => by simp [word,bit]⟩
  obtain ⟨a,l,e⟩ := h j
  refine ⟨_,l,?_⟩
  intro x n
  have t := e ⟨x,n⟩
  change a x = _ at t
  rw [t]
  rcases bit_cases (u j ⟨x,n⟩) with z|z <;> simp [word,bit,n,liftBit,z]

theorem word_parity (u : J → Live g → B) (x : Live g) :
    parity (word u x.val) = parity x.val + ∑ j, u j x := by
  obtain ⟨x,e⟩ := x
  have eq (j) : bit B (.inr j) (word u x) = u j ⟨x,e⟩ := by
    rcases bit_cases (u j ⟨x,e⟩) with z|z <;> simp [word,bit,e,z]
  rw [parity,Fintype.sum_sum_type]
  simp only [eq]
  congr 1
  simp [parity,word,bit]

theorem realize (odd : (2:K) ≠ 0) (s : Signed g) (legal : ∀ j, u j ∈ library g)
    (match_sign : (∑ j, u j) = target g - (fun x : Live g => parity x.val)) :
    Realizes g (graph u) Finset.toLeft (word u) := by
  refine ⟨fun y e => ite_eq_left ((graph_on u y).mp e),?_,word_affine legal,
    fun y e => ((graph_on u y).mp e).2,?_⟩
  · intro i
    exact ⟨_,LinearForm.bit K (.inl i : ι ⊕ J),fun y _ => by simp [bit]⟩
  have inv (y) (e : twist (graph u) y ≠ 0) :=
    ((graph_on u y).mp ((Petals.same_support ..).mp e)).2
  funext x
  by_cases n : g x ≠ 0
  · have a : graph u (word u x) = 1 := by simp [graph,word_left,n]
    have t : twist (graph u) (word u x) ≠ 0 :=
      (Petals.same_support ..).mpr (by rw [a]; exact one_ne_zero)
    have hv := transfer_hit (inverse_injOn inv) t
    rw [word_left,twist,a,mul_one] at hv
    rw [hv]
    apply s.injective (x := ⟨x,n⟩) _ (neg_one_pow_eq_or ..)
    have b := congrFun match_sign ⟨x,n⟩
    rw [Finset.sum_apply,Pi.sub_apply] at b
    rw [parity_sign odd,word_parity u ⟨x,n⟩,b,add_sub_cancel]
  rw [not_not.mp n]
  apply transfer_zero
  intro y e v
  exact n (v ▸ ((graph_on u y).mp ((Petals.same_support ..).mp e)).1)


omit [DecidableEq ι] in
theorem live_count (g : Finset ι → K) : Fintype.card (Live g) = weight g := by
  exact Fintype.card_subtype _

/-- Every realization, regardless of its output dimension, yields one
that keeps the input bits and adds at most one bit per support point. -/
theorem signed_iff (odd : (2:K) ≠ 0) (s : Signed g) :
    Checks (library g) (target g) ↔
      ∃ U : Finset (Live g → B), U.card ≤ weight g ∧
        Realizes g (graph (fun j : U => j.val)) Finset.toLeft (word (fun j : U => j.val)) := by
  classical
  refine ⟨?_,fun ⟨_,_,a⟩ => a.checks odd⟩
  intro ok
  obtain ⟨D,d,l,all⟩ := short_basis (library g)
  obtain ⟨U,u,e⟩ := all _ (passes ((Submodule.span B (library g)).sub_mem
    (checks_iff.mp ok) parity_mem))
  rw [live_count] at l
  refine ⟨U,(card_le_card u).trans l,realize odd s (fun j => d (u j.property)) ?_⟩
  exact (sum_attach U id).trans e

theorem ternary_iff (g : Finset ι → F) :
    Checks (library g) (target g) ↔
      ∃ U : Finset (Live g → B), U.card ≤ weight g ∧
        Realizes g (graph (fun j : U => j.val)) Finset.toLeft (word (fun j : U => j.val)) :=
  signed_iff (by decide) (ternary g)

end SignCode

end Mettapedia.Combinatorics.WitnessRigidity
