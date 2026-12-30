import Mettapedia.Combinatorics.WitnessRigidity.ArcSampleAccess
import Mettapedia.Combinatorics.WitnessRigidity.SelectiveBankFilters

/-!
# Reading witness indices for sampled arcs with a random fallback
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
open Finset CrossRead SkipLaw RereadGap FiniteCoupling Isolation ProbeProjection
open scoped Classical

noncomputable section

variable {I W : Type*} [Fintype I] {G : I → I → Prop} {x : Bits I}
variable {m h r : ℕ}

open ArcSample (Arc)

variable {b : Bank (Arc G) m h} {e : Names G m h ↪ W}

open ArcSample (Draws scan)
variable {n : ℕ}

def returnIndex (e : Names G m h ↪ W) (i : Fin (width m)) :
    ArcSample.Index G Unit → Index W m
  | some (.inl a) => .inr (e (some (.inl a)))
  | _ => .inl i

def select (e : Names G m h ↪ W) (i : Fin (width m)) (x : Bits I) (l : List (Arc G)) :=
  returnIndex e i (ArcSample.output Unit x l)

theorem succeeds (i : Fin (width m)) (l : List (Arc G)) :
    Success (holds b e x) (filters e) (select e i x l) ↔
      b i ∉ rejects m h (events G x) ∨ ∃ a ∈ l, a ∈ events G x := by
  induction l with
  | nil => simpa [select,ArcSample.output,ArcSample.ask,QueryTree.run,returnIndex] using
      (fallback (b := b) (e := e) (x := x) i)
  | cons a l ih =>
    have hh : Eluder.answers (ArcSample.solution G) x (endpoints a.val) = true ↔
        a ∈ events G x := by simp [Eluder.answers,ArcSample.hit_iff,events]
    rw [select,ArcSample.output,ArcSample.ask,QueryTree.run]
    by_cases ha : a ∈ events G x
    · simp [hh.mpr ha,QueryTree.run,returnIndex,single,ha]
    · have he : Eluder.answers (ArcSample.solution G) x (endpoints a.val) = false :=
        Bool.eq_false_iff.mpr (mt hh.mp ha)
      simpa [he,ha,select,ArcSample.output] using ih

abbrev Coins (G : I → I → Prop) (m r : ℕ) :=
  Fin (width m) × Draws G (threshold r * 2)

def run (r : ℕ) (e : Names G m h ↪ W) (w : Coins G m r) (x : Bits I) :=
  select e w.1 x (scan w.2)

theorem failure (w : Coins G m r) :
    ¬Success (holds b e x) (filters e) (run r e w x) ↔
      b w.1 ∈ rejects m h (events G x) ∧ w.2 ∈ misses (events G x) := by
  rw [run,succeeds,not_or,not_not,mem_misses]
  refine and_congr_right fun _ => ?_
  constructor
  · exact fun hn ⟨j,hj⟩ => hn ⟨_,ArcSample.mem_scan.mpr ⟨j,rfl⟩,hj⟩
  rintro hn ⟨a,ha,he⟩
  obtain ⟨j,rfl⟩ := ArcSample.mem_scan.mp ha
  exact hn ⟨j,he⟩

theorem physical_reads {J : Type*} {p : Wiring I J} {R : Bits J → W → Prop}
    (hs : ∀ x w, R (p.bit x) w ↔ holds b e x w) (w : Coins G m r) :
    p.Batch (run r e w) (4*threshold r) := by
  apply Wiring.batch_iff.mpr
  constructor
  · intro x z he
    have hh (a : Arc G) : (Eluder.answers (ArcSample.solution G) x (endpoints a.val)) =
        Eluder.answers (ArcSample.solution G) z (endpoints a.val) := by
      have hh := (hs x (e (some (.inl a)))).symm.trans (he.symm ▸ hs z _)
      simpa [Eluder.answers_eq,ArcSample.hit_iff,named,arc_active,events] using hh
    suffices ∀ l, ArcSample.output Unit x l = ArcSample.output Unit z (G := G) l by
      exact congrArg (returnIndex e w.1) (this _)
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [ArcSample.output,ArcSample.output,ArcSample.ask,QueryTree.run,QueryTree.run,hh a]
      split
      · rfl
      exact ih
  obtain ⟨S,hs,hh⟩ := ArcSample.output_leaves Unit (scan w.2)
  rw [scan,List.length_ofFn] at hs
  exact ⟨S,by omega,fun x z he => congrArg (returnIndex e w.1) (hh x z he)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
