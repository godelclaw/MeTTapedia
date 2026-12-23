import Mettapedia.Combinatorics.WitnessRigidity.ReversibleChoice

/-!
# What each individual memory state reveals

All sets reaching a given memory state have a large common intersection
when the output has few possible values per set. For a history-independent
answer, membership of any position can be read by a single transposition
experiment. These statements require no finiteness of the memory.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Reversible.Selection

open scoped Pointwise
open Equiv Finset Disclosure

variable {I A M : Type*} [DecidableEq I] {s : Finset I} {letter : A → Perm I}
    {K : Machine A I M} {b : ℕ}

theorem reveals [Fintype I] (gen : generates letter) (ok : correct letter s member K)
    (few : limited letter s K b) (u : M) (t : Finset I) (atU : t ∈ support letter s K u) :
    ∃ B : Finset I, t.card < B.card + b ∧
      ∀ i, i ∈ B ↔ ∀ z ∈ support letter s K u, i ∈ z := by
  classical
  let R := support letter s K u
  let B := (shared member R).toFinset
  have eq : (↑B : Set I) = shared member R := Set.coe_toFinset _
  have sub : B ⊆ t := fun _ h => eq.le h t atU
  obtain ⟨p,le,inc⟩ := few t
  refine ⟨B,?_,fun i => show i ∈ (↑B : Set I) ↔ _ by rw [eq]; rfl⟩
  apply lt_of_lt_of_le _ (Nat.add_le_add_left le B.card)
  apply hit_lower sub
  intro g same
  obtain ⟨w,rfl⟩ := gen g
  let v := K.walk u w
  have forward : product letter w • R ⊆ support letter s K v := advance ..
  have mem : t ∈ support letter s K v :=
    forward ⟨t,atU,same⟩
  have hit : K.answer v ∈ shared member (product letter w • R) :=
    fun z hz => compatible letter s member K ok v z (forward hz)
  rw [shared_moves equivariant_member,← eq,← coe_smul_finset] at hit
  obtain ⟨l,hl,e⟩ := mem
  exact ⟨K.answer v,hit,inc ⟨l,e,congrArg K.answer hl⟩⟩

theorem swap_inside {i j : I} (hi : i ∈ s) (hj : j ∈ s) : swap i j • s = s := by
  apply eq_of_subset_of_card_le _ (size _ _).ge
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_smul_finset.mp hx
  change swap i j a ∈ s
  rw [swap_apply_def]
  split
  · exact hj
  split
  · exact hi
  exact ha

/-- Only one further experiment at each queried position is used.
The oracle may depend on the complete internal state. -/
theorem one_swap (read : M → I) (step : M → Perm I → M) (u : M)
    (ok : read u ∈ s)
    (answer : ∀ g, read (step u g) ∈ g • s)
    (same : ∀ g, g • s = s → read (step u g) = read u) (i : I) :
    i ∈ s ↔ read (step u (swap i (read u))) = read u := by
  refine ⟨fun hi => same _ (swap_inside hi ok),fun e => ?_⟩
  apply (image_mem (swap i (read u)) s i).mp
  rw [swap_apply_left]
  have ok' := answer (swap i (read u))
  rwa [e] at ok'

end Mettapedia.Combinatorics.WitnessRigidity.Reversible.Selection
