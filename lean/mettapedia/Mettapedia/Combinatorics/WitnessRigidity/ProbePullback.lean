import Mettapedia.Combinatorics.WitnessRigidity.ProbeSilent

/-!
# State-preserving pullback of a deterministic branching program
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ProbeProjection
open Finset CrossRead SkipProgram Silent
open scoped Classical

noncomputable section

namespace Wiring

variable {I J Q : Type*}

def advance (p : Wiring I J) (M : Machine J Q) (s : Q) : Option Q :=
  match M.query s with
  | none => none
  | some j => match p.tap j with
    | none => some (M.next s (p.mask j))
    | some _ => none

variable [Fintype Q]

def endpoint (p : Wiring I J) (M : Machine J Q) : Q → Option Q :=
  front (p.advance M)

/-- The control states and start are unchanged. Each step looks through
the fixed queries following the previous step. A purely silent loop
becomes a rejecting terminal. -/
def pull (p : Wiring I J) (M : Machine J Q) : Machine I Q where
  start := M.start
  query s := (p.endpoint M s).bind fun u => (M.query u).bind p.tap
  next s b := match p.endpoint M s with
    | none => s
    | some u => match M.query u with
      | none => u
      | some j => M.next u (b ^^ p.mask j)
  final s := ∃ u, p.endpoint M s = some u ∧ M.final u

/-- Reports retain the identity of the original terminal. A rejected
silent divergence has no terminal to report. -/
def Reports (p : Wiring I J) (M : Machine J Q) (x : Bits I) (s : Q) (h : List I) (z : Q) :=
  ∃ t, Halt (p.pull M) x s h t ∧ p.endpoint M t = some z

variable {p : Wiring I J} {M : Machine J Q} {x : Bits I}
variable {s u z : Q} {h : List I} {j : J} {i : I}

theorem diverges (e : p.endpoint M s = none) :
    (p.pull M).query s = none ∧ ¬ (p.pull M).final s := by
  simp [pull, e]

theorem endpoint_terminal (hs : M.query s = none) : p.endpoint M s = some s :=
  front_stop (by simp [advance,hs])

theorem endpoint_var (hs : M.query s = some j) (hj : p.tap j = some i) :
    p.endpoint M s = some s :=
  front_stop (by simp [advance,hs,hj])

theorem endpoint_fixed (hs : M.query s = some j) (hj : p.tap j = none) :
    p.endpoint M s = p.endpoint M (M.next s (p.mask j)) :=
  front_step (by simp [advance,hs,hj])

theorem visible (e : p.endpoint M s = some u) (hu : M.query u = some j) :
    ∃ i, p.tap j = some i := by
  have he := front_boundary e
  cases hj : p.tap j with
  | some i => exact ⟨i,rfl⟩
  | none => simp [advance, hu, hj] at he

theorem terminal_iff (e : p.endpoint M s = some u) :
    (p.pull M).query s = none ↔ M.query u = none := by
  cases hu : M.query u with
  | none => simp [pull,e,hu]
  | some j =>
    obtain ⟨i,hi⟩ := visible e hu
    simp [pull,e,hu,hi]

theorem variable_step (e : p.endpoint M s = some u) (hu : M.query u = some j)
    (hj : p.tap j = some i) (x : Bits I) :
    (p.pull M).query s = some i ∧
    (p.pull M).next s (x i) = M.next u (p.bit x j) := by
  simp [pull,e,hu,hj,bit]

theorem reports_congr (e : p.endpoint M s = p.endpoint M u)
    (r : p.Reports M x u h z) : p.Reports M x s h z := by
  obtain ⟨t,ht,he⟩ := r
  cases ht with
  | stop hq => exact ⟨s,.stop (by simpa only [pull,e] using hq),e.trans he⟩
  | @ask _ i l _ hq hr =>
    have hn : (p.pull M).next s (x i) = (p.pull M).next u (x i) := by
      cases hu : p.endpoint M u with
      | none => simp [pull,hu] at hq
      | some v => simp [pull,e,hu]
    exact ⟨_,.ask (by simpa only [pull,e] using hq) (by rwa [hn]),he⟩

theorem forward {l : List J} (r : Halt M (p.bit x) s l z) :
    p.Reports M x s (p.trace l) z := by
  induction r with
  | @stop a he =>
    have e : p.endpoint M a = some a := endpoint_terminal he
    exact ⟨a,.stop ((terminal_iff e).mpr he),e⟩
  | @ask a j l b he _ ih =>
    cases hj : p.tap j with
    | none =>
      simpa [trace,hj] using
        reports_congr (endpoint_fixed he hj) (x := x) (h := p.trace l) (z := b)
          (by simpa [bit,hj] using ih)
    | some i =>
      obtain ⟨hs,hn⟩ := variable_step (endpoint_var he hj) he hj x
      obtain ⟨t,ht,he'⟩ := ih
      have hh : p.trace (j :: l) = i :: p.trace l := by simp [trace,hj]
      rw [hh]
      exact ⟨t,.ask hs (by rwa [hn]),he'⟩

end Wiring

end

end Mettapedia.Combinatorics.WitnessRigidity.ProbeProjection
