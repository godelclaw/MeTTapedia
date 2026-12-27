import Mettapedia.Combinatorics.WitnessRigidity.BinaryCutCertificates

/-!
# The largest rejecting profile for a request with ordered prices
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BinaryCut
open Finset Matrix JointRank MenuSum
open scoped Classical

variable {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P] [LinearOrder P] [Nonempty P]
  {F : Finset (Finset I)}

omit [DecidableEq I] in
/-- An arbitrary upper set of budgets at each state can be presented by
one offer, provided every subset of services can be offered. -/
theorem profile (E : I → P → Prop) (up : ∀ i a b, E i a → a ≤ b → E i b) :
    ∃ x : Offer P univ, ∀ i b, (i ∈ x.2.val ∧ x.1 i ≤ b) ↔ E i b := by
  let s := fun i => univ.filter (E i)
  let a := fun i => if h : (s i).Nonempty then (s i).min' h else Classical.arbitrary P
  let d := univ.filter fun i => (s i).Nonempty
  refine ⟨(a,⟨d,mem_univ _⟩),?_⟩
  intro i b
  change (i ∈ d ∧ a i ≤ b) ↔ _
  constructor
  · rintro ⟨hi,le⟩
    have e := (mem_filter.mp hi).2
    have h : E i (a i) := by
      unfold a
      rw [dite_eq_left e]
      exact (mem_filter.mp (min'_mem _ _)).2
    exact up i _ _ h le
  intro hb
  have mem : b ∈ s i := mem_filter.mpr ⟨mem_univ _,hb⟩
  have e : (s i).Nonempty := ⟨b,mem⟩
  exact ⟨mem_filter.mpr ⟨mem_univ _,e⟩,by simp only [a,dite_eq_left e]; exact min'_le _ _ mem⟩

def Prior (z : Option (Message F P)) (i : I) (b : P) :=
  ∃ q, z = some q ∧ i ∈ q.1.val ∧ b ≤ q.2

omit [Fintype I] [Fintype P] [Nonempty P] in
theorem prior_ext (z w : Option (Message F P))
    (iff : ∀ i b, Prior z i b ↔ Prior w i b) : z = w := by
  have one (q : Message F P) (h : ∀ i b, Prior (some q) i b → Prior w i b) :
      ∃ s, w = some s ∧ q.1.val ⊆ s.1.val ∧ q.2 ≤ s.2 := by
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr (mem_erase.mp q.1.property).1
    obtain ⟨s,e,_,k⟩ := h i q.2 ⟨q,rfl,hi,le_rfl⟩
    refine ⟨s,e,fun j hj => ?_,k⟩
    obtain ⟨t,f,ht,_⟩ := h j q.2 ⟨q,rfl,hj,le_rfl⟩
    obtain rfl := Option.some.inj (e.symm.trans f)
    exact ht
  cases z with
  | none =>
    cases w with
    | none => rfl
    | some t =>
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr (mem_erase.mp t.1.property).1
      obtain ⟨_,e,_⟩ := (iff i t.2).mpr ⟨t,rfl,hi,le_rfl⟩
      cases e
  | some q =>
    obtain ⟨s,rfl,sub,le⟩ := one q (fun i b => (iff i b).mp)
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr (mem_erase.mp s.1.property).1
    have back (j : I) (hj : j ∈ s.1.val) : j ∈ q.1.val ∧ s.2 ≤ q.2 := by
      obtain ⟨r,e,h⟩ := (iff j s.2).mpr ⟨s,rfl,hj,le_rfl⟩
      cases e
      exact h
    exact congrArg some (Prod.ext (Subtype.ext (Subset.antisymm sub (fun j hj => (back j hj).1)))
      (le.antisymm (back i hi).2))

end Mettapedia.Combinatorics.WitnessRigidity.BinaryCut
