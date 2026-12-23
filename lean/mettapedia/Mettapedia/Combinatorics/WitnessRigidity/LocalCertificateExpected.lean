import Mettapedia.Combinatorics.WitnessRigidity.LocalCertificateForced
import Mettapedia.Combinatorics.WitnessRigidity.LocalCertificateTree

/-!
# Exact lower bounds for distinct queries on either population
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.LocalCertificate
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical

namespace Majority
variable {J : Type*} [Fintype J]

def work (Q : Data J → Finset (Index J)) (d : Bool) (x : Input J) : ℝ :=
  (Q (report J d x)).card

def reads (Q : Data J → Finset (Index J)) (d : Bool) := mean (sample J) (work Q d)

theorem expected_lower {Q : Data J → Finset (Index J)} (ha : Replay (passes J) Q)
    (d : Bool) :
    5 * (Fintype.card J + 1 : ℝ) / 2 ≤ reads Q d := by
  let c : ℝ := Fintype.card J + 1
  have hc : 0 ≤ c := by unfold c; positivity
  have hb (x : Input J) : 2*c ≤ work Q d x := by
    have hh := forced ha (report J d x)
    simpa [work,report,expand,c] using
      (show ((2 * (Fintype.card J + 1) : ℕ) : ℝ) ≤
        (Q (Blocks.encode (base d x.1) x.2)).card by exact_mod_cast hh)
  have he (x : Input J) (h : Q (report J d x) = univ) : 2*c+c ≤ work Q d x := by
    simp [work,h,c]
    linarith
  cases d
  · have hh := cost_bound (valid J) (valid J) (fun i => (hides J i).symm)
      ha.reverse hc hb he
    rw [reverse_bias (valid J) (valid J),advantage] at hh
    unfold c at hh
    unfold reads
    linarith
  have hh := cost_bound (valid J) (valid J) (hides J) ha hc hb he
  rw [advantage] at hh
  unfold c at hh
  unfold reads
  linarith

variable [DecidableEq J] {k : ℕ}

theorem depth_lower (t : QueryTree (Index J) Bool Bool k)
    (ht : ∀ z, t.run z = true ↔ passes J z) : 3 * (Fintype.card J + 1) ≤ k := by
  by_contra! h
  have ha := tree_replay t ht
  have hb := full_left (valid J) (valid J) (hides J) ha
  have he (x : Input J) : t.trace (report J true x) ≠ univ := by
    intro he
    have hc := t.trace_bound (report J true x)
    rw [he,card_univ,count] at hc
    exact h.not_ge hc
  rw [advantage] at hb
  norm_num [mean,JointTest.bit,he] at hb

theorem tree_lower (t : QueryTree (Index J) Bool Bool k)
    (ht : ∀ z, t.run z = true ↔ passes J z) (d : Bool) :
    5 * (Fintype.card J + 1 : ℝ) / 2 ≤ reads t.trace d :=
  expected_lower (tree_replay t ht) d

end Majority

end Mettapedia.Combinatorics.WitnessRigidity.LocalCertificate
