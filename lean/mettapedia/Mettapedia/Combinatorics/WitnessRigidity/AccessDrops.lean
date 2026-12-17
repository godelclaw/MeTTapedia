import Mettapedia.Combinatorics.WitnessRigidity.AccessTradeoff

/-!
# Counting by strict drops in the observation filtration

A squarefree monomial drops if its values on the observed states
admit a representation of strictly smaller degree. This property
passes to every multiple. The surviving sets bound the dimension
at every level, and the number of states for separating observations.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity.Access

open Observation

variable {I X K : Type*} [Field K] [Fintype I] [DecidableEq I]
  {p : X → Finset I} {S T : Finset I} {d : ℕ}

def Drops (K : Type*) [Field K] (p : X → Finset I) (T : Finset I) :=
  ∃ d < #T, (fun x => monomial K T (p x)) ∈ power (bits K p) d

omit [Fintype I] in
theorem Drops.superset (drop : Drops K p T) (sub : T ⊆ S) : Drops K p S := by
  obtain ⟨d,lt,m⟩ := drop
  refine ⟨#(S \ T)+d,by have := card_sdiff_add_card_eq_card sub; omega,?_⟩
  convert multiply (read_monomial K p (S \ T)) m using 1
  funext x
  simp only [monomial_eq,prod_sdiff sub]

variable {B : Finset (Finset I)} [Fintype X]

theorem surviving (drops : ∀ S ∉ B, Drops K p S) :
    finrank K (power (bits K p) d) ≤ #{S ∈ B | #S ≤ d} := by
  let L := B.filter (fun S => #S ≤ d)
  let m := fun (S : L) x => monomial K S.val (p x)
  let U := Submodule.span K (Set.range m)
  have law : LinearLaw (fun f => f ∈ U) :=
    ⟨U.zero_mem,fun a b => U.add_mem a b,fun a {_} => U.smul_mem a⟩
  have all (r : ℕ) (le : r ≤ d) : power (bits K p) r ≤ U := by
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro f hf
      obtain ⟨g,b,eq⟩ := power_bits.mp hf
      rw [funext eq]
      apply b.degree.test p law
      intro S hs
      by_cases good : S ∈ B
      · exact Submodule.subset_span ⟨⟨S,mem_filter.mpr ⟨good,hs.trans le⟩⟩,rfl⟩
      obtain ⟨u,lt,h⟩ := drops S good
      exact ih u (lt_of_lt_of_le lt hs) ((lt.le.trans hs).trans le) h
  have u := (Submodule.finrank_mono (all d le_rfl)).trans (finrank_range_le_card m)
  exact u.trans_eq (Fintype.card_coe _)

theorem states (inj : Function.Injective p) (drops : ∀ S ∉ B, Drops K p S) :
    Fintype.card X ≤ #B := by
  have full : power (bits K p) (Fintype.card I) = ⊤ := by
    refine eq_top_iff.mpr (fun f _ => ?_)
    let g := Function.extend p f (fun _ => 0)
    have deg : DegreeLE g (Fintype.card I) := fun s h => False.elim ((card_le_univ s).not_gt h)
    convert read_polynomial p deg using 1
    exact funext fun x => (inj.extend_apply f _ x).symm
  have le := surviving (d := Fintype.card I) drops
  rw [full,finrank_top,finrank_pi] at le
  exact le.trans (card_filter_le _ _)

end Mettapedia.Combinatorics.WitnessRigidity.Access
