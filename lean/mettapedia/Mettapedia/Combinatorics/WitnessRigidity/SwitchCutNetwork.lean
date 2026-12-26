import Mettapedia.Combinatorics.WitnessRigidity.SwitchCutPrice

/-!
# Networks with local choices and shared states

At each site a symbol must pass a local test. Each link compares a state
read at each endpoint. A valid history satisfies all local tests and all
comparisons. The cut trace needs only the states of the crossing links.
The theorem applies to cycles and to sparse local tests.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SwitchCut
open Matrix Finset
open scoped Classical

structure Network (I H E V : Type*) where
  allowed : I → E → Prop
  src : H → I
  dst : H → I
  send : H → E → V
  read : H → E → V

namespace Network

variable {I H E V K : Type*} [DecidableEq I]
variable (G : Network I H E V)

def valid (p : I → E) : Prop :=
  (∀ i, G.allowed i (p i)) ∧ ∀ h, G.send h (p (G.src h)) = G.read h (p (G.dst h))

def crosses (s : Finset I) (h : H) : Prop :=
  ¬ (G.src h ∈ s ↔ G.dst h ∈ s)

noncomputable def trace (s : Finset I) (p : I → E) (h : H) : Option V :=
  if G.crosses s h then some (G.send h (p (G.src h))) else none

omit [DecidableEq I] in
theorem trace_eq (s : Finset I) (p q : I → E) :
    G.trace s p = G.trace s q ↔
      ∀ h, G.crosses s h → G.send h (p (G.src h)) = G.send h (q (G.src h)) := by
  constructor
  · intro e h hcross
    simpa [trace,hcross] using congrFun e h
  · intro e
    funext h
    by_cases hc : G.crosses s h
    · simp [trace,hc,e h hc]
    · simp [trace,hc]

theorem separates (s : Finset I) : Separates G.valid s (G.trace s) := by
  intro p hp q hq
  rw [trace_eq]
  constructor
  · intro ok h cross
    have e := ok.2 h
    by_cases u : G.src h ∈ s <;> by_cases v : G.dst h ∈ s
    · simp [crosses,u,v] at cross
    · simpa only [mix, ite_eq_left u, ite_eq_right v, ← hq.2 h] using e
    · simpa only [mix, ite_eq_right u, ite_eq_left v, ← hp.2 h] using e.symm
    · simp [crosses,u,v] at cross
  · intro same
    constructor
    · intro i
      by_cases hi : i ∈ s
      · simpa [mix,hi] using hp.1 i
      · simpa [mix,hi] using hq.1 i
    · intro h
      by_cases u : G.src h ∈ s <;> by_cases v : G.dst h ∈ s
      · simpa [mix,u,v] using hp.2 h
      · simpa [mix,u,v,← hq.2 h] using same h (by simp [crosses,u,v])
      · simpa [mix,u,v,← hp.2 h] using (same h (by simp [crosses,u,v])).symm
      · simpa [mix,u,v] using hq.2 h

variable [Fintype I] [Fintype E]

noncomputable def count (s : Finset I) := (traces G.valid (G.trace s)).card

theorem rank_eq (K : Type*) [Field K] (s : Finset I) :
    (cut (indicator K G.valid) s).rank = G.count s := (G.separates s).rank K

theorem width_eq {D : Type*} [LinearOrder D] (s : Finset I) (p : (I → E) → D) :
    Priced.width (accepts G.valid s) (Priced.fixed p) univ = G.count s :=
  (G.separates s).width_eq p

theorem rank_le {A B : Type*} [Fintype B] [Field K] (x : A → I → E → K) (y : B → I → E → K) :
    (evaluate (indicator K G.valid) x y).rank ≤ ∑ s, G.count s :=
  (upper _ _ _).trans_eq (sum_congr rfl fun s _ => G.rank_eq K s)

theorem exact (K : Type*) [Field K] :
    (evaluate (indicator K G.valid) (grid K) (grid K)).rank = ∑ s, G.count s :=
  rank_sum G.separates K

end Network

end Mettapedia.Combinatorics.WitnessRigidity.SwitchCut
