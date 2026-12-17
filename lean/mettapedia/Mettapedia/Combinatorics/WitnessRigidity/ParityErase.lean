import Mettapedia.Combinatorics.WitnessRigidity.ParityProjection

/-!
# Removing one output without losing equality

In each pair of inputs differing in an unused bit, the remaining
tests are unchanged. Exactly one input passes the removed test
if its prediction is a sign, and neither passes if it is zero.
-/

open Finset Module
open scoped BigOperators
namespace Mettapedia.Combinatorics.WitnessRigidity.Concentration

variable {B L : Type*} [Fintype B] [Fintype L] [DecidableEq B] [DecidableEq L]
  {S : Finset B} {A : B → L → B → F} {z : B → F} {b : B} {j : L}

theorem predict_change (A : B → L → B → F) (z : B → F) (c : B)
    (x : B → L → Bool) (p : B × L) :
    predict A z c (flip p x) - predict A z c x =
      (-spin F (x p.1 p.2) - spin F (x p.1 p.2)) * A p.1 p.2 c := by
  simp only [predict,reader,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    add_sub_add_left_eq_sub]
  rw [← sum_sub_distrib,sum_eq_single_of_mem p.1 (mem_univ _)]
  · rw [← sum_sub_distrib,sum_eq_single_of_mem p.2 (mem_univ _)]
    · rw [flip_here,sub_mul]
    intro k _ h
    rw [flip_other x (q := (p.1,k)) (fun e => h (congrArg Prod.snd e)),sub_self]
  intro a _ h
  apply sub_eq_zero.mpr
  refine sum_congr rfl fun k _ => ?_
  rw [flip_other x (q := (a,k)) (fun e => h (congrArg Prod.fst e))]

theorem pair_hit (hb : b ∈ S) (miss : cut S A b j = 0) (z : B → F) (x : B → L → Bool) :
    hit (agrees S (predict A z) x) + hit (agrees S (predict A z) (flip (b,j) x)) =
      hit (agrees (S.erase b) (predict A z) x ∧ predict A z b x * predict A z b x = 1) := by
  let Q := agrees (S.erase b) (predict A z) x
  have stable (c : B) (h : c ∈ S) : predict A z c (flip (b,j) x) = predict A z c x := by
    have e : A b j c = 0 := congrFun miss ⟨c,h⟩
    apply sub_eq_zero.mp
    rw [predict_change]; simp [e]
  have first : agrees S (predict A z) x ↔ Q ∧ signedParity (x b) = predict A z b x := by
    refine ⟨fun h => ⟨fun c hc => h c (mem_of_mem_erase hc),h _ hb⟩,?_⟩
    rintro ⟨q,e⟩ c hc
    by_cases h : c = b
    · exact h.symm ▸ e
    exact q c (mem_erase.mpr ⟨h,hc⟩)
  have second : agrees S (predict A z) (flip (b,j) x) ↔
      Q ∧ -signedParity (x b) = predict A z b x := by
    unfold agrees
    simp_rw [parity_flip]
    constructor
    · intro h
      constructor
      · intro c hc
        obtain ⟨ne,m⟩ := mem_erase.mp hc
        simpa [ne,stable c m] using h c m
      simpa [stable b hb] using h b hb
    rintro ⟨q,e⟩ c hc
    rw [stable c hc]
    by_cases ne : c = b
    · simpa [ne] using e
    simpa [ne] using q c (mem_erase.mpr ⟨ne,hc⟩)
  rw [first,second]
  change _ = hit (Q ∧ _)
  by_cases q : Q
  · simp only [q,true_and]
    have signs : ∀ a c : F, a*a = 1 → (a = c ∨ -a = c ↔ c*c = 1) ∧ (a = c → -a ≠ c) :=
      by decide
    obtain ⟨choice,ne⟩ := signs _ (predict A z b x) (parity_unit (x b))
    rw [← choice]
    by_cases e : signedParity (x b) = predict A z b x
    · rw [hit_true e,hit_false (ne e),hit_true (Or.inl e),add_zero]
    rw [hit_false e,zero_add,or_iff_right e]
  simp [q]

theorem pair_share (hb : b ∈ S) (miss : cut S A b j = 0) (z : B → F) :
    share S A z + share S A z =
      𝔼 x, hit (agrees (S.erase b) (predict A z) x ∧ predict A z b x * predict A z b x = 1) := by
  have eq : share S A z = 𝔼 x, hit (agrees S (predict A z) (flip (b,j) x)) :=
    (Fintype.expect_equiv (flip_twice (b,j)).toPerm _ _ fun _ => rfl).symm
  conv_lhs => rhs; rw [eq]
  unfold share
  rw [← expect_add_distrib]
  exact expect_congr rfl fun x _ => pair_hit hb miss z x

end Mettapedia.Combinatorics.WitnessRigidity.Concentration
