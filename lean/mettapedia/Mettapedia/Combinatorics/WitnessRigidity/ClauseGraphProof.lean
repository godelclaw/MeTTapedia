import Mettapedia.Combinatorics.WitnessRigidity.ClauseGraphLocal

/-!
# One fixed colouring substitution transports every proof on the chosen split
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ClauseGraph
open Mettapedia.Combinatorics.WitnessRigidity.ChainGraph
open Mettapedia.Combinatorics.WitnessRigidity.RepeatChain
open Mettapedia.Combinatorics.WitnessRigidity.Comparison
open Mettapedia.Combinatorics.WitnessRigidity.ProofPullback
open scoped Classical

variable {V X Y : Type*} {m n : ℕ}

noncomputable section

variable {H : Formula V m} {Z : X → Y → Input V} {o : V → Bool}

abbrev graphProof (H : Formula V m) (n : ℕ) :=
  Refutes (Colouring (Link H) Colour) n

theorem simultaneous [Fintype X] (g : split Z o) (nonempty : 0 < m)
    (h : suited H o) :
    ∃ c : X → Y → Vertex H → Colour,
      byVertex c ∧ licences (localSource H Z) (Link H) c ∧
      ∀ n D, graphProof H n D →
        RCC (localSource H Z) (m+n) (attach (localSource H Z) (indicators c) D) := by
  obtain ⟨C,t⟩ := tables h
  have obs := g.observers t
  have ok := licensed t nonempty Z
  exact ⟨_,obs,ok,fun _ _ proof => graph nonempty (g.initial H) ok obs proof⟩

theorem lower_bound [Fintype X] (g : split Z o) (nonempty : 0 < m)
    (h : suited H o) {b : ℕ} (lb : ProofPullback.lower (localSource H Z) b)
    {D} (proof : graphProof H n D) : b - m ≤ n := by
  obtain ⟨_,_,_,t⟩ := simultaneous g nonempty h
  have := lb _ _ (t n D proof)
  omega

theorem all_splits [Fintype V] (nonempty : 0 < m) (h : prepared H) :
    ∀ o : V → Bool, ∃ c : Share o true → Share o false → Vertex H → Colour,
      byVertex c ∧ licences (localSource H (combine o)) (Link H) c ∧
      ∀ n D, graphProof H n D →
        RCC (localSource H (combine o)) (m+n)
          (attach (localSource H (combine o)) (indicators c) D) :=
  fun o => simultaneous (split.input o) nonempty (ready H h o)

theorem one_hard_split [Fintype V] (nonempty : 0 < m) (h : prepared H) {b : ℕ}
    (lb : ∃ o : V → Bool, ProofPullback.lower (localSource H (combine o)) b)
    {D} (proof : graphProof H n D) : b - m ≤ n := by
  obtain ⟨o,g⟩ := lb
  exact lower_bound (split.input o) nonempty (ready H h o) g proof

end

end Mettapedia.Combinatorics.WitnessRigidity.ClauseGraph
