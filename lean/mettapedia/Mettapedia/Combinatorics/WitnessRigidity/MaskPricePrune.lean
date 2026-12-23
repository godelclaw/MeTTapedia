import Mettapedia.Combinatorics.WitnessRigidity.MaskPriceRigid

/-!
# Removing all repeated reads while preserving the charge and the answer
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.MaskPrice
open Finset ParityFace LocalCertificate.Cylinder
open scoped Classical
variable {I : Type*} {p f : (I → Bool) → Bool}
variable [Fintype I] [DecidableEq I] {d : ℕ}
variable {x y : I → Bool} {s t : Finset I} {w : Finset I → ℝ}

variable {O : Type*} {k : ℕ}

def Fresh (s : Finset I) : {k : ℕ} → QueryTree I Bool O k → Prop
  | _, .done _ => True
  | _, .ask i next => i ∉ s ∧ ∀ b, Fresh (insert i s) (next b)

theorem clean (t : QueryTree I Bool O k) (s : Finset I) (x : I → Bool)
    (b : ℕ) (hb : s.card + b = Fintype.card I) :
    ∃ u : QueryTree I Bool O b, Fresh s u ∧ ∀ z, (∀ a ∈ s, x a = z a) →
      u.run z = t.run z ∧ s ∪ u.trace z = s ∪ t.trace z := by
  induction t generalizing s x b with
  | done a => exact ⟨.done a,trivial,fun _ _ => ⟨rfl,rfl⟩⟩
  | ask i next ih =>
    by_cases hi : i ∈ s
    · obtain ⟨u,hu,he⟩ := ih (x i) s x b hb
      refine ⟨u,hu,fun z hz => ?_⟩
      rw [QueryTree.run,QueryTree.trace,← hz i hi]
      obtain ⟨ha,ht⟩ := he z hz
      refine ⟨ha,ht.trans ?_⟩
      ext j
      by_cases hj : j = i
      · simp [hj,hi]
      simp [hj]
    have hc := card_le_univ (insert i s)
    rw [card_insert_of_notMem hi] at hc
    cases b with
    | zero => omega
    | succ b =>
      have he : (insert i s).card + b = Fintype.card I := by
        rw [card_insert_of_notMem hi]
        omega
      choose u hu hv using fun v => ih v (insert i s) (Function.update x i v) b he
      refine ⟨.ask i u,⟨hi,hu⟩,fun z hz => ?_⟩
      obtain ⟨ha,ht⟩ := hv (z i) z (by
        intro j hj
        by_cases h : j = i
        · simp [h]
        simp [h,hz j ((mem_insert.mp hj).resolve_left h)])
      rw [QueryTree.run,QueryTree.run,QueryTree.trace,QueryTree.trace,
        union_insert,union_insert,← insert_union,← insert_union]
      exact ⟨ha,ht⟩

theorem prune (t : QueryTree I Bool O k) :
    ∃ u : QueryTree I Bool O (Fintype.card I), Fresh ∅ u ∧ u.run = t.run ∧ u.trace = t.trace := by
  obtain ⟨u,hu,he⟩ := clean t ∅ (fun _ => false) (Fintype.card I) (by simp)
  have hh (z : I → Bool) := he z (by simp)
  exact ⟨u,hu,funext (fun z => (hh z).1),funext (fun z => by simpa using (hh z).2)⟩

end Mettapedia.Combinatorics.WitnessRigidity.MaskPrice
