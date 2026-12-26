import Mettapedia.Combinatorics.WitnessRigidity.LaurentSigns

/-!
# Four-term dependences

Fix two disjoint pairs, with opposite leading signs in each pair.
Outside the equality for the first pair, the equality for the second
pair singles out at most one projective point.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Laurent
open Finset

variable {Γ I : Type*} [AddCommGroup Γ] [Fintype I] {c : I → Pol Γ}

def positives (c : I → Pol Γ) := univ.filter fun i => 0 < (c i).coeff 0
def negatives (c : I → Pol Γ) := univ.filter fun i => (c i).coeff 0 < 0

def pairs (c : I → Pol Γ) := positives c ×ˢ negatives c

theorem separate (c : I → Pol Γ) : Disjoint (positives c) (negatives c) := by
  refine disjoint_left.mpr fun i hi hj => ?_
  unfold positives at hi
  unfold negatives at hj
  have p : 0 < (c i).coeff 0 := (mem_filter.mp hi).2
  exact p.asymm ((mem_filter.mp hj).2 : (c i).coeff 0 < 0)

theorem count (c : I → Pol Γ) :
    (positives c).card + (negatives c).card ≤ Fintype.card I := by
  classical
  rw [← card_union_of_disjoint (separate c)]
  exact card_le_univ _

theorem rectangle (c : I → Pol Γ) :
    4 * (pairs c).card ≤ (Fintype.card I)^2 := by
  rw [pairs, card_product]
  nlinarith [Nat.pow_le_pow_left (count c) 2,
    sq_nonneg (((positives c).card : ℤ) - (negatives c).card)]

theorem pair_spec (c : I → Pol Γ) (p : I × I) : p ∈ pairs c ↔ pos c p.1 ∧ neg c p.2 := by
  simp [pairs, positives, negatives, pos, neg]

structure Split (c : I → Pol Γ) (a b s t : I) : Prop where
  pa : pos c a
  pb : pos c b
  ns : neg c s
  nt : neg c t
  ab : a ≠ b
  st : s ≠ t
  all : ∀ i, i = a ∨ i = b ∨ i = s ∨ i = t

theorem four (size : Fintype.card I = 4) (c : I → Pol Γ) :
    (pairs c).card ≤ 3 ∨ ∃ a b s t, Split c a b s t := by
  classical
  by_cases small : (pairs c).card ≤ 3
  · exact .inl small
  have bound := count c
  rw [size] at bound
  rw [pairs, card_product] at small
  have two : (positives c).card = 2 ∧ (negatives c).card = 2 := by
    have le : (positives c).card ≤ 4 := by omega
    interval_cases h : (positives c).card <;> omega
  have cover : positives c ∪ negatives c = univ :=
    eq_univ_of_card _ (by rw [card_union_of_disjoint (separate c), two.1, two.2, size])
  obtain ⟨a,b,ab,pp⟩ := card_eq_two.mp two.1
  obtain ⟨s,t,st,nn⟩ := card_eq_two.mp two.2
  rw [pp, nn] at cover
  have p (i : I) : pos c i ↔ i = a ∨ i = b := by
    rw [← show i ∈ positives c ↔ pos c i by simp [positives,pos], pp]
    simp
  have n (i : I) : neg c i ↔ i = s ∨ i = t := by
    rw [← show i ∈ negatives c ↔ neg c i by simp [negatives,neg], nn]
    simp
  refine .inr ⟨a,b,s,t,(p a).mpr (.inl rfl),(p b).mpr (.inr rfl),
    (n s).mpr (.inl rfl),(n t).mpr (.inr rfl),ab,st,fun i => ?_⟩
  have mem : i ∈ ({a,b} ∪ {s,t} : Finset I) := cover.symm ▸ mem_univ _
  simp at mem
  tauto

namespace Split

variable {a b s t : I}

omit [Fintype I] in
theorem distinct {i j : I} (p : pos c i) (n : neg c j) : i ≠ j := by
  rintro rfl
  exact (show 0 < (c i).coeff 0 from p).asymm n

omit [Fintype I] in
theorem swap (h : Split c a b s t) : Split c a b t s :=
  ⟨h.pa,h.pb,h.nt,h.ns,h.ab,h.st.symm,fun i => by have := h.all i; tauto⟩

theorem formula (h : Split c a b s t) {u : I → Γ}
    (sol : Solves c u) (eq : u b = u t) :
    c a * X (u a-u b) + c s * X (u s-u b) + c b + c t = 0 := by
  classical
  have all : univ = ({a,s,b,t} : Finset I) := by
    ext i
    have := h.all i
    simp
    tauto
  have law := sol.move (u b)
  unfold Solves at law
  rw [all] at law
  rw [sum_insert (by simp [distinct h.pa h.ns, h.ab, distinct h.pa h.nt]),
    sum_insert (by simp [(distinct h.pb h.ns).symm, h.st]),
    sum_insert (by simp [distinct h.pb h.nt]), sum_singleton] at law
  simpa only [← eq, sub_self, X_zero, mul_one, add_assoc] using law

variable [LinearOrder Γ] [IsOrderedAddMonoid Γ]

theorem outside (h : Split c a b s t) (law : Law c) {u v : I → Γ}
    (x : Solves c u) (y : Solves c v)
    (ux : u a ≠ u s) (vy : v a ≠ v s) (ub : u b = u t) (vb : v b = v t) :
    ∀ i, u i - u b = v i - v b := by
  have eq := add_right_cancel (add_right_cancel
    ((h.formula x ub).trans (h.formula y vb).symm))
  obtain ⟨l,r⟩ := exclusive (law.valid a) (law.valid s) h.pa h.ns
    (show u a - u b ≠ u s - u b by simp [ux])
    (show v a - v b ≠ v s - v b by simp [vy]) eq
  intro i
  rcases h.all i with rfl | rfl | rfl | rfl
  · exact l
  · simp
  · exact r
  · simp [← ub, ← vb]

end Split
end Mettapedia.Combinatorics.WitnessRigidity.Laurent
