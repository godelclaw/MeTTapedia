import Mettapedia.Combinatorics.WitnessRigidity.ControllerCode
import Mathlib.Data.Fintype.BigOperators

/-!
# One controller simultaneously optimal for time and memory

For any partition of the unfinished states of the countdown, the exact
number of internal states is the sum, over nonempty cells of size m, of
2^(m-1). The same controller meets the optimal deadline from every
initial population when initialized with its code.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent.Countdown
open _root_.Colex Finset
universe u v
variable {I : Type u} {C : Type v} [LinearOrder I] [Fintype I] [DecidableEq C]
  {s t : Finset I} {c : C} {o : I → C}

abbrev Store (o : I → C) := (c : C) × ↥(codes (fibre o c))

def encode (ne : s.Nonempty) (sub : s ⊆ fibre o c) : Store o :=
  ⟨c,_,packed ne sub⟩

def issue (x : Store o) : I := x.2.val.min' (mem_filter.mp x.2.property).2.1

theorem issue_encode (ne : s.Nonempty) (sub : s ⊆ fibre o c) :
    issue (encode ne sub) = s.min' ne := packed_min ne sub

/-- On an impossible reply the memory can stay as it is. -/
noncomputable def update (x : Store o) (d : C) : Store o := by
  classical
  let t := advance (fibre o d) x.2.val (issue x)
  exact if h : t.Nonempty then encode h (advance_subset ..) else x

noncomputable def compact (o : I → C) : Controller (Store o) I C :=
  ⟨issue,update⟩

theorem update_encode (ne : s.Nonempty) (sub : s ⊆ fibre o c) (d : C)
    (live : (advance (fibre o d) s (s.min' ne)).Nonempty) :
    update (encode ne sub) d = encode live (advance_subset ..) := by
  classical
  have pos : (advance (fibre o d) (s ∪ tops (fibre o c)) (s.min' ne)).Nonempty := by
    obtain ⟨x,hx⟩ := live
    obtain ⟨mem,y,hy,move⟩ := mem_advance.mp hx
    exact ⟨x,mem_advance.mpr ⟨mem,y,mem_union_left _ hy,move⟩⟩
  simp only [update,issue_encode]
  change (if h : (advance (fibre o d) (s ∪ tops (fibre o c)) (s.min' ne)).Nonempty then
    encode h (advance_subset ..) else _) = _
  simp only [pos,↓reduceDIte]
  exact congrArg (Sigma.mk d) (Subtype.ext (packed_step sub (min'_mem _ _) d))

theorem smaller (o : I → C) (ne : s.Nonempty) (d : C)
    (live : (advance (fibre o d) s (s.min' ne)).Nonempty) :
    toColex (advance (fibre o d) s (s.min' ne)) < toColex s := by
  rcases decrease (reports o) ne (some d) with done | ⟨u,_,lt,eq⟩
  · rw [advance_eq] at done
    exact (unfinished live _ done).elim
  rw [advance_eq] at eq
  have same : advance (fibre o d) s (s.min' ne) = u := by
    ext x
    rw [← present,eq,present]
  exact same ▸ lt

theorem optimal (ne : s.Nonempty) (sub : s ⊆ fibre o c) (n : ℕ) :
    clears o (compact o) s (encode ne sub) n ↔
      rank (faces (reports o)) toColex s ≤ n := by
  have mem : s ∈ faces (reports o) :=
    mem_faces.mpr ⟨ne,c,fun _ hi => in_fibre.mp (sub hi)⟩
  refine ⟨fun ok => (time (fun i => ⟨o i,rfl⟩) mem _).mp ⟨_,ok⟩,?_⟩
  induction n generalizing s c with
  | zero => intro le; exact ((rank_pos toColex mem).not_ge le).elim
  | succ n ih =>
    intro le
    apply clears_succ.mpr
    intro d
    change clears o (compact o) (advance (fibre o d) s (issue (encode ne sub)))
      (update (encode ne sub) d) n
    rw [issue_encode]
    by_cases live : (advance (fibre o d) s (s.min' ne)).Nonempty
    · rw [update_encode ne sub d live]
      have child : advance (fibre o d) s (s.min' ne) ∈ faces (reports o) :=
        mem_faces.mpr ⟨live,d,fun _ hi => in_fibre.mp (advance_subset _ _ _ hi)⟩
      exact ih live (advance_subset ..) child
        (Nat.le_of_lt_succ ((rank_lt mem (smaller o ne d live)).trans_le le))
    rw [not_nonempty_iff_eq_empty.mp live]
    simp [clears,System.solves,states]

variable [Fintype C]

theorem store_size (o : I → C) : Fintype.card (Store o) = memory o := by
  simp only [Store,Fintype.card_sigma,Fintype.card_coe,code_count,memory]

omit [Fintype C] in
/-- Every initial cell has one start state. No subsequent step has
access to a time counter or to the actual hidden population. -/
theorem memory_upper (o : I → C) (c : C) (ne : (fibre o c).Nonempty) :
    ∃ x, clears o (compact o) (fibre o c) x (faces (reports o)).card :=
  ⟨encode ne Subset.rfl,(optimal ne Subset.rfl _).mpr (rank_bound ..)⟩

theorem memory_iff (o : I → C) (r : ℕ) :
    (∃ (M : Type (max u v)) (_ : Fintype M) (K : Controller M I C), Fintype.card M ≤ r ∧
      ∀ c, (fibre o c).Nonempty → ∃ x n, clears o K (fibre o c) x n) ↔ memory o ≤ r := by
  constructor
  · rintro ⟨M,fin,K,bound,h⟩
    exact (memory_lower K h).trans bound
  · intro le
    refine ⟨Store o,inferInstance,compact o,(store_size o).le.trans le,fun c ne => ?_⟩
    obtain ⟨x,h⟩ := memory_upper o c ne
    exact ⟨x,_,h⟩

end Mettapedia.Combinatorics.WitnessRigidity.Contingent.Countdown
