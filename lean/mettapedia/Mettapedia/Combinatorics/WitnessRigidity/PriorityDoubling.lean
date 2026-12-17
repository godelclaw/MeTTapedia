import Mettapedia.Combinatorics.WitnessRigidity.PriorityGates

/-!
# A recursion attaining the logarithmic correction

Starting with p free variables, adjoin one bit and at most
p links. Check each link twice, first modulo two and then in
the integers. Fix the new bit and continue the old chain.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Priority

variable {ι J H : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  [Fintype H] [DecidableEq H] {P : Finset ι → Prop}
  {D E G : Set (Finset J)} {D' E' : Set (Finset H)} {m n k : ℕ}

open Corner
variable {p r : ℕ}

def lifted (le : r ≤ p) (x : Finset (Fin p)) : Finset (Bundle p r) :=
  x.image old ∪ ((univ.filter fun i => i.castLE le ∈ x).image link)

theorem lifted_ready (le : r ≤ p) (x : Finset (Fin p)) : lifted le x ∈ ready le := by
  constructor
  · intro j
    simp [test,SumGate,lifted,old,link]
  simp [lifted,old,link]

theorem old_lifted (le : r ≤ p) (x : Finset (Fin p)) : oldPart (lifted le x) = x := by
  ext i
  simp [oldPart,lifted,old,link]

omit [Fintype ι] in
theorem BothSums.grow (h : BothSums P) (le : r ≤ p)
    (c : Steps P Set.univ ({∅} : Set (Finset (Fin p))) m) :
    Steps P Set.univ ({∅} : Set (Finset (Bundle p r))) (r + r + 1 + m) := by
  apply (((h.parities le).append (h.sums le)).append (h.fix_bit le)).append
  apply c.pull (p := oldPart) _ (Set.singleton_subset_iff.mpr (ready_zero le))
  · exact fun x _ => ⟨lifted le x,lifted_ready le x,old_lifted le x⟩
  · intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    simp [oldPart]
  intro i
  have eq (x : Finset (Bundle p r)) : bit F i (oldPart x) = bit F (old i) x := by
    simp [bit,oldPart]
  simp_rw [eq]
  exact LinearForm.bit _ _

omit [Fintype ι] in
theorem BothSums.recursion (h : BothSums P) (n : ℕ) :
    ∃ m, m + Nat.clog 2 (n+1) = 2*n ∧ Steps P Set.univ ({∅} : Set (Finset (Fin n))) m := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases z : n = 0
    · subst n
      exact ⟨0,by simp,Steps.empty (Set.subset_univ _)⟩
    let p := n/2
    let r := n-p-1
    have le : r ≤ p := by unfold r p; omega
    obtain ⟨m,eq,c⟩ := ih p (by unfold p; omega)
    have size : Fintype.card (Bundle p r) = Fintype.card (Fin n) := by
      simp only [Bundle,Fintype.card_option,Fintype.card_sum,Fintype.card_fin]
      unfold r p
      omega
    refine ⟨_,?_,(h.grow le c).relabel (Fintype.equivOfCardEq size)⟩
    rw [Nat.clog_of_one_lt (by decide : 1 < 2) (by omega : 1 < n+1)]
    rw [show (n+1+2-1)/2 = p+1 by unfold p; omega,← add_assoc]
    unfold r p at *
    omega

omit [Fintype ι] in
theorem BothSums.chain (h : BothSums P) (J : Type*) [Fintype J] :
    Steps P Set.univ ({∅} : Set (Finset J)) (mixedSize 2 (Fintype.card J)) := by
  classical
  obtain ⟨m,e,c⟩ := h.recursion (Fintype.card J)
  have size : mixedSize 2 (Fintype.card J) = m := by
    simp only [mixedSize,show 2 - 1 = (1 : ℕ) by decide,one_mul]
    omega
  rw [size]
  exact c.relabel (Fintype.equivFin J).symm

omit [Fintype ι] in
theorem BothSums.cost (h : BothSums P) (J : Type*) [Fintype J] (sat : Bool) (k : ℕ) :
    k * (mixedSize 2 (Fintype.card J) + (!sat).toNat) ∈ costs P J k sat := by
  cases sat
  · obtain ⟨x,b⟩ := h.nonconstant.2
    have finish : Steps P ({∅} : Set (Finset J)) ∅ 1 :=
      Steps.single (Set.empty_subset _) (constant b) (by simp) ⟨∅,rfl,not_false⟩
    exact ((h.chain J).append finish).realize false (by simp) k
  exact (h.chain J).realize true (fun _ => ⟨∅,rfl⟩) k

/-- Both bounds are exact for every number of variables and every k.
Distinct names for equal constraints are allowed. -/
theorem mixed_maximum {T : Type*} [Fintype T] {K : T → Type*} [∀ t, Field (K t)]
    (two : Fintype.card T = 2) (u : Mixed K P) (h : BothSums P)
    (J : Type*) [Fintype J] [DecidableEq J] (sat : Bool) (k : ℕ) :
    IsGreatest (costs P J k sat) (k * (mixedSize 2 (Fintype.card J) + (!sat).toNat)) := by
  refine ⟨h.cost J sat k,?_⟩
  rintro _ ⟨I,ord,B,S,g,promise,rfl⟩
  simpa only [two] using (u.explains g).upper k promise

end Priority

end Mettapedia.Combinatorics.WitnessRigidity
