import Mettapedia.Combinatorics.WitnessRigidity.LocalCertificateReplay
import Mettapedia.Combinatorics.WitnessRigidity.Queries

/-!
# From adaptive query trees to replay and back to fixed batches

The existing depth-indexed query tree supports arbitrary histories
and repeated reads. Its trace charges each distinct coordinate once.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.LocalCertificate
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical

variable {I V O : Type*} [DecidableEq I] {d : ℕ}

theorem trace_eq (t : QueryTree I V O d) {x y : I → V}
    (h : ∀ i ∈ t.trace x, x i = y i) : t.trace x = t.trace y := by
  induction t with
  | done => rfl
  | ask i next ih =>
    rw [QueryTree.trace,QueryTree.trace,← h i (mem_insert_self ..)]
    rw [ih (x i) (fun j hj => h j (mem_insert_of_mem hj))]

theorem tree_replay {P : (I → V) → Prop} (t : QueryTree I V Bool d)
    (ht : ∀ z, t.run z = true ↔ P z) : Replay P t.trace := by
  intro x y he
  refine ⟨trace_eq t he,?_⟩
  rw [← ht,← ht,t.indistinguishable he]

/-- Read a list, accumulating the answers into a partial assignment,
then use the assignment to choose a continuation. -/
def batch (start : I → V) (next : (I → V) → QueryTree I V O d) :
    (l : List I) → QueryTree I V O (d + l.length)
  | [] => next start
  | i::l => .ask i (fun v => batch (Function.update start i v) next l)

theorem batch_spec (start : I → V) (next : (I → V) → QueryTree I V O d)
    (l : List I) (x : I → V) :
    ∃ a : I → V, (∀ i ∈ l, a i = x i) ∧ (∀ i ∉ l, a i = start i) ∧
      (batch start next l).run x = (next a).run x ∧
      (batch start next l).trace x = l.toFinset ∪ (next a).trace x := by
  induction l generalizing start with
  | nil => exact ⟨start,by simp [batch]⟩
  | cons i l ih =>
    obtain ⟨a,ha,hb,hc,hd⟩ := ih (Function.update start i (x i))
    refine ⟨a,?_,?_,hc,?_⟩
    · intro j hj
      by_cases h : j ∈ l
      · exact ha j h
      have he : j = i := by simpa [h] using hj
      subst j
      simpa using hb i h
    · intro j hj
      simp only [List.mem_cons,not_or] at hj
      simpa [hj.1] using hb j hj.2
    rw [batch, QueryTree.trace,hd]
    simp

theorem batch_set (start : I → V) (next : (I → V) → QueryTree I V O d)
    (s : Finset I) (x : I → V) :
    ∃ a : I → V, (∀ i ∈ s, a i = x i) ∧ (∀ i ∉ s, a i = start i) ∧
      (batch start next s.toList).run x = (next a).run x ∧
      (batch start next s.toList).trace x = s ∪ (next a).trace x := by
  simpa using batch_spec start next s.toList x

end Mettapedia.Combinatorics.WitnessRigidity.LocalCertificate
