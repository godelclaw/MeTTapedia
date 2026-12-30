import Mettapedia.Combinatorics.WitnessRigidity.Queries
import Mettapedia.Combinatorics.WitnessRigidity.EluderSequence

/-!
# The queries that admit two realized answers on a path
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Eluder
open Finset Priced
open scoped Classical

noncomputable section

variable {Q : Type*} {P : (Q → Bool) → Prop} {x y : Q → Bool}
variable {S T : Finset Q} {q : Q} {m n d : ℕ}

variable {O : Type*} [DecidableEq Q] {t : QueryTree Q Bool O d}
variable {E : Finset (Q → Bool)}


def split (E : Finset (Q → Bool)) (q : Q) (b : Bool) :=
  E.filter fun y => y q = b

def branches (E : Finset (Q → Bool)) (q : Q) :=
  (split E q false).Nonempty ∧ (split E q true).Nonempty

def forks : {d : ℕ} → QueryTree Q Bool O d → Finset (Q → Bool) → (Q → Bool) → ℕ
  | _, .done _, _, _ => 0
  | _, .ask q t, E, x =>
    forks (t (x q)) (split E q (x q)) x + if branches E q then 1 else 0

def Apart (t : QueryTree Q Bool O d) (E : Finset (Q → Bool)) :=
  ∀ x ∈ E, ∀ y ∈ E, (∀ q ∈ t.trace x, x q = y q) → x = y

omit [DecidableEq Q] in
theorem split_mem {b : Bool} : x ∈ split E q b ↔ x ∈ E ∧ x q = b := by simp [split]

omit [DecidableEq Q] in
theorem other (h : branches E q) (x : Q → Bool) :
    ∃ y ∈ E, y q ≠ x q := by
  obtain ⟨⟨u,hu⟩,v,hv⟩ := h
  obtain ⟨hu,he⟩ := split_mem.mp hu
  obtain ⟨hv,hf⟩ := split_mem.mp hv
  cases h : x q
  · exact ⟨v,hv,by simp [hf]⟩
  · exact ⟨u,hu,by simp [he]⟩

theorem Apart.child {t : Bool → QueryTree Q Bool O d} (h : Apart (.ask q t) E)
    (b : Bool) : Apart (t b) (split E q b) := by
  intro x hx y hy he
  obtain ⟨hx,hb⟩ := split_mem.mp hx
  obtain ⟨hy,hc⟩ := split_mem.mp hy
  apply h _ hx _ hy
  intro i hi
  rw [QueryTree.trace,hb] at hi
  rcases mem_insert.mp hi with rfl|hi
  · exact hb.trans hc.symm
  exact he _ hi

/-- All the branching queries also occur on one other path, namely
one which leaves at the last such query. -/
theorem common_sequence (t : QueryTree Q Bool O d) (hx : x ∈ E)
    (hp : ∀ y ∈ E, P y) :
    ∃ S ⊆ t.trace x, Sequence P x S (forks t E x) ∧
      (0 < forks t E x → ∃ y ∈ E, y ≠ x ∧ S ⊆ t.trace y) := by
  induction t generalizing P E with
  | done =>
    exact ⟨∅,empty_subset _,True.intro,fun h => False.elim (Nat.lt_irrefl _ h)⟩
  | ask i t ih =>
    let b := x i
    let B := split E i b
    have hh : x ∈ B := split_mem.mpr ⟨hx,rfl⟩
    have hb (y) (hy : y ∈ B) : agree P i b y :=
      ⟨hp y (split_mem.mp hy).1,(split_mem.mp hy).2⟩
    by_cases h : branches E i
    · obtain ⟨S,hs,hn,hu⟩ := ih b hh hb
      obtain ⟨y,hy,he⟩ := other h x
      rw [forks,ite_eq_left h]
      by_cases hg : 0 < forks (t b) B x
      · refine ⟨insert i S,insert_subset_insert i hs,⟨i,mem_insert_self ..,
          ⟨y,hp y hy,he⟩,hn.mono (subset_insert ..)⟩,?_⟩
        intro _
        obtain ⟨z,hz,hne,ht⟩ := hu hg
        obtain ⟨hz,he⟩ := split_mem.mp hz
        exact ⟨z,hz,hne,by rw [QueryTree.trace,he];exact insert_subset_insert i ht⟩
      · have hz : forks (t b) B x = 0 := by omega
        change forks (t (x i)) (split E i (x i)) x = 0 at hz
        rw [hz]
        exact ⟨{i},singleton_subset_iff.mpr (mem_insert_self ..),
          ⟨i,mem_singleton_self _,⟨y,hp y hy,he⟩,True.intro⟩,fun _ =>
          ⟨y,hy,fun heq => he (congrFun heq i),singleton_subset_iff.mpr (mem_insert_self ..)⟩⟩
    · obtain ⟨S,hs,hn,hu⟩ := ih b hh (fun y hy => hp y (split_mem.mp hy).1)
      rw [forks,ite_eq_right h,QueryTree.trace]
      refine ⟨S,hs.trans (subset_insert ..),hn,?_⟩
      intro hg
      obtain ⟨z,hz,hne,ht⟩ := hu hg
      obtain ⟨hz,he⟩ := split_mem.mp hz
      exact ⟨z,hz,hne,by rw [QueryTree.trace,he];exact ht.trans (subset_insert ..)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Eluder
