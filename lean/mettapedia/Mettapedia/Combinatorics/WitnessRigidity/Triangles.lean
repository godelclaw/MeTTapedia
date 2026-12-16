import Mettapedia.Combinatorics.WitnessRigidity.DistinctPaths
import Mettapedia.Combinatorics.WitnessRigidity.PathWeights

/-!
# Encoding independent sets by a linear map

A switch and the two endpoints of an edge form a triangle. Its
three tests are all zero when it is monochromatic. Otherwise exactly
one is zero. With the switch set, the monochromatic edges are exactly
those internal to the selected set of vertices.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Binary

variable {V E : Type*} [DecidableEq V] {k : ℕ}

structure Edges (V E : Type*) where
  left : E → V
  right : E → V
  distinct : ∀ e, left e ≠ right e

def Edges.independent (G : Edges V E) (x : Finset V) : Prop :=
  ∀ e, ¬ (G.left e ∈ x ∧ G.right e ∈ x)

def partner (v : V) (x : Finset (Option V)) := bit B none x + bit B (some v) x

theorem partner_linear (i : V) : LinearForm (partner i) :=
  (LinearForm.bit B _).add (LinearForm.bit B _)

theorem partner_zero (i : V) : partner i ∅ = 0 := by simp [partner,bit]

theorem partner_distinct : Distinct (base (partner (V := V))) := by
  refine ⟨⟨∅,?_⟩,?_,?_⟩
  · rintro (i|i) <;> simp [base,partner,bit]
  · rintro (i|i)
    · exact ⟨{i},by simp [base,bit]⟩
    · exact ⟨{none},by simp [base,partner,bit]⟩
  · rintro (i|i) (j|j) he
    · by_contra hn
      have h : j ≠ i := fun e => hn (congrArg Sum.inl e.symm)
      have := he {i}
      simp [base,bit,h] at this
    · cases i with
      | none => have := he {some j}; simp [base,partner,bit] at this
      | some v => have := he {none}; simp [base,partner,bit] at this
    · cases j with
      | none => have := he {some i}; simp [base,partner,bit] at this
      | some v => have := he {none}; simp [base,partner,bit] at this
    · by_contra hn
      have h : j ≠ i := fun e => hn (congrArg Sum.inr e.symm)
      have := he {some i}
      simp [base,partner,bit,h] at this

abbrev Tests (E : Type*) (k : ℕ) := Fin k × (Bool ⊕ E × Option Bool)

scoped instance testsDecidableEq [DecidableEq E] (k : ℕ) : DecidableEq (Tests E k) :=
  inferInstanceAs (DecidableEq (Fin k × (Bool ⊕ E × Option Bool)))

variable (G : Edges V E)

def Edges.triangle (e : E) : Option Bool → Finset (Option V) → B
  | none => partner (G.left e)
  | some false => partner (G.right e)
  | some true => fun x => bit B (some (G.left e)) x + bit B (some (G.right e)) x

def Edges.tests (k : ℕ) : Tests E k → Finset (Option V) → B
  | (_,.inl _) => bit B none
  | (_,.inr (e,j)) => G.triangle e j

theorem Edges.linear (k : ℕ) (h : Tests E k) : LinearForm (G.tests k h) := by
  rcases h with ⟨i,_|⟨e,_|(_|_)⟩⟩
  · exact LinearForm.bit B _
  · exact partner_linear _
  · exact partner_linear _
  · exact (LinearForm.bit B _).add (LinearForm.bit B _)

theorem Edges.zero (k : ℕ) (h : Tests E k) : G.tests k h ∅ = 0 := by
  rcases h with ⟨i,_|⟨e,_|(_|_)⟩⟩ <;> simp [tests,triangle,partner,bit]

theorem Edges.active (k : ℕ) (h : Tests E k) : ∃ x, G.tests k h x ≠ 0 := by
  rcases h with ⟨i,_|⟨e,_|(_|_)⟩⟩
  · exact ⟨{none},by simp [tests,bit]⟩
  · exact ⟨{none},by simp [tests,triangle,partner,bit]⟩
  · exact ⟨{none},by simp [tests,triangle,partner,bit]⟩
  · exact ⟨{some (G.left e)},by simp [tests,triangle,bit,(G.distinct e).symm]⟩

variable [Fintype V] [Fintype E] [DecidableEq E]

abbrev Edges.code (k : ℕ) := expand partner (G.tests k)
abbrev Edges.words (k : ℕ) := codewords (G.code k)

theorem Edges.systematic (k : ℕ) : Systematic B position (G.code k) :=
  Binary.systematic partner_linear (G.linear k)

theorem Edges.separation (k : ℕ) :
    ∅ ∈ G.words k ∧ (∀ j, ∃ x ∈ G.words k, j ∈ x) ∧
    ∀ i j, i ≠ j → ∃ x ∈ G.words k, (i ∈ x ↔ j ∈ x) → False :=
  distinct_codewords partner_distinct partner_zero (G.zero k) (G.active k)

def testsCount (e k : ℕ) := k * (2+e*3)
def latent (m e k : ℕ) := m+1+testsCount e k
def physical (m e k : ℕ) := 2*m+1+2*testsCount e k

omit [DecidableEq V] [DecidableEq E] in
theorem sizes (V E : Type*) [Fintype V] [Fintype E] (k : ℕ) :
    Fintype.card (Message (Option V) (Tests E k)) = latent (Fintype.card V) (Fintype.card E) k ∧
    Fintype.card (Positions (Option V) V (Tests E k)) = physical (Fintype.card V) (Fintype.card E) k := by
  rw [(dimensions (Option V) V (Tests E k)).1,(dimensions (Option V) V (Tests E k)).2]
  simp [Tests,Fintype.card_prod,Fintype.card_sum,latent,physical,testsCount]; ring

theorem Edges.minimum (k : ℕ) (d : ℕ) :
    weight (truth B (G.words k)) = 2^latent (Fintype.card V) (Fintype.card E) k ∧
    Pivot (twist (truth B (G.words k))) (univ.image position) ∧
    (DegreeLE (truth B (G.words k)) d ↔
      Fintype.card V + testsCount (Fintype.card E) k ≤ d) := by
  have h := G.systematic k
  refine ⟨?_,h.pivot (by decide),?_⟩
  · rw [h.weight,(sizes V E k).1]
  · rw [h.degree_iff (by decide),(sizes V E k).1,(sizes V E k).2]
    unfold latent physical
    omega

end Binary

end Mettapedia.Combinatorics.WitnessRigidity
