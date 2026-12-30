import Mettapedia.Combinatorics.WitnessRigidity.PersistentProbePromise

/-!
# Adaptive correctness is equivalent to covering each edge by enough observed zeros
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PersistentProbe
open Finset
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {H G W : Finset (Finset I)} {C : Finset I → Finset I} {D N : ℕ}

variable {F : QueryTree I Bool Bool d}


def word (A : Finset I) (i : I) := decide (i ∈ A)

def path (F : QueryTree I Bool Bool d) (A : Finset I) := F.trace (word A)
def zeros (F : QueryTree I Bool Bool d) (A : Finset I) := path F A \ A

structure Correct (H : Finset (Finset I)) (t : ℕ) (F : QueryTree I Bool Bool d) : Prop where
  low : ∀ A : Finset I, A.card ≤ t → F.run (word A) = false
  high : ∀ B, Positive H t B → F.run (word B) = true

/-- Only low words have a cost bound. Repeated probes count once. -/
structure Adaptive (H : Finset (Finset I)) (t D : ℕ) (F : QueryTree I Bool Bool d) : Prop
    extends Correct H t F where
  cost : ∀ A : Finset I, A.card ≤ t → (path F A).card ≤ D

theorem word_eq : word A i = word B i ↔ (i ∈ A ↔ i ∈ B) := by
  simp [word]

theorem replay (he : ∀ i ∈ path F A, i ∈ A ↔ i ∈ B) :
    path F A = path F B := by
  induction F with
  | done => rfl
  | ask i next ih =>
    have hh := word_eq.mpr (he i (mem_insert_self _ _))
    unfold path at *
    rw [QueryTree.trace,QueryTree.trace,← hh]
    exact congrArg (insert i) (ih _ (fun j hj => he j (mem_insert_of_mem hj)))

theorem Correct.hits (h : Correct H t F) (ha : A.card ≤ t) :
    Hits H (t+1) (zeros F A) := by
  by_contra hn
  obtain ⟨B,hb,he⟩ := (completes A (path F A)).mp hn
  have hh : F.run (word A) = F.run (word B) := by
    refine F.indistinguishable fun i hi => word_eq.mpr ?_
    have ht := Finset.ext_iff.mp he i
    simpa only [mem_inter,show i ∈ path F A from hi,and_true] using ht
  rw [h.low _ ha,h.high _ hb] at hh
  contradiction

theorem low_criterion (h : ∀ A : Finset I, A.card ≤ t → F.run (word A) = false) :
    Correct H t F ↔
      ∀ X, F.run (word X) = false → Hits H (t+1) (zeros F X) := by
  constructor
  · intro hc X hx
    by_contra hn
    obtain ⟨B,hb,he⟩ := (completes X (path F X)).mp hn
    have hh : F.run (word X) = F.run (word B) := by
      refine F.indistinguishable fun i hi => word_eq.mpr ?_
      simpa only [mem_inter,show i ∈ path F X from hi,and_true] using Finset.ext_iff.mp he i
    rw [hx,hc.high _ hb] at hh
    contradiction
  intro hc
  refine ⟨h,fun B hb => ?_⟩
  cases hh : F.run (word B) with
  | true => rfl
  | false =>
    exact (zeros_exclude (hc B hh) hb
      (disjoint_left.mpr fun _ hi => (mem_sdiff.mp hi).2)).elim

end

end Mettapedia.Combinatorics.WitnessRigidity.PersistentProbe
