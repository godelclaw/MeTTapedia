import Mettapedia.GSLT.Dynamics.BudgetDisclosure
import Mettapedia.Combinatorics.WitnessRigidity.PricedPatterns

/-!
# Representatives of GSLT execution histories

Keep a finite menu of paths from a fixed source. An observer specifies
an output, a budget for completing a path and a separate bound on the
cost already spent. This report is stronger than the total-cost report.
Endpoint simulation with matching charges supplies actual continuations.
-/

namespace Mettapedia.GSLT.Dynamics.PricedPaths
open Mettapedia.GSLT.Ultrainfinite Mettapedia.GSLT.IndexedOperational
open Mettapedia.Cybernetics.DistinctionCalculus
open Mettapedia.Combinatorics.WitnessRigidity.Priced
open BudgetDisclosure Finset
open scoped Classical

variable {S : GSLT} {W : Type*} {x : S.Term}

structure Segment (S : GSLT) (x : S.Term) where
  last : S.Term
  path : ExecutionPath S x last

def accepts (c : S.LabeledStep → ℕ) (out : S.Term → Set W)
    (h : Segment S x) (z : W × ℕ) :=
  z.1 ∈ attainable c out h.last z.2

def charge (c : S.LabeledStep → ℕ) (h : Segment S x) (_ : W × ℕ) := spent c h.path

def splitReport (c : S.LabeledStep → ℕ) (out : S.Term → Set W)
    (s : Finset (Segment S x)) (z : W × ℕ) (b : ℕ) :=
  Within (accepts c out) (charge c) s z b

noncomputable def splitObserver (c : S.LabeledStep → ℕ) (out : S.Term → Set W) :
    Tolerance (Finset (Segment S x)) := Tolerance.ofReport (splitReport c out)

def finishes (c : S.LabeledStep → ℕ) (out : S.Term → Set W)
    (s : Finset (Segment S x)) (w : W) (n : ℕ) :=
  ∃ h ∈ s, ∃ y, ∃ r : ExecutionPath S h.last y,
    spent c (h.path.append r) ≤ n ∧ w ∈ out y

variable {c : S.LabeledStep → ℕ} {out : S.Term → Set W} {s d : Finset (Segment S x)}

theorem split_iff (hd : d ⊆ s) :
    (splitObserver c out).Indistinguishable s d ↔
      Covers (accepts c out) (charge c) s d := by
  rw [splitObserver, Tolerance.ofReport_indistinguishable, represents_iff hd]
  exact ⟨fun h z b => iff_of_eq (congrFun (congrFun h z) b),
    fun h => funext fun z => funext fun b => propext (h z b)⟩

theorem finishes_iff (w : W) (n : ℕ) :
    finishes c out s w n ↔
      ∃ b m, b + m ≤ n ∧ splitReport c out s (w,m) b := by
  constructor
  · rintro ⟨h, hh, y, r, le, e⟩
    have total := (spent_append c h.path r).symm.trans_le le
    exact ⟨_, _, total, h, hh, ⟨y, r, le_rfl, e⟩, le_rfl⟩
  · rintro ⟨b, m, le, h, hh, ⟨y, r, hm, e⟩, hb⟩
    exact ⟨h, hh, y, r, (spent_append c h.path r).trans_le ((Nat.add_le_add hb hm).trans le), e⟩

theorem preserves_total (h : (splitObserver c out).Indistinguishable s d) (w : W) (n : ℕ) :
    finishes c out s w n ↔ finishes c out d w n := by
  rw [splitObserver, Tolerance.ofReport_indistinguishable] at h
  rw [finishes_iff, finishes_iff, h]

/-- Every compression has a further irredundant representative. Its
private continuations concern the cost of already executed transitions. -/
theorem representatives (c : S.LabeledStep → ℕ) (out : S.Term → Set W)
    (s : Finset (Segment S x)) :
    ∃ d ⊆ s, (splitObserver c out).Indistinguishable s d ∧
      Private (accepts c out) (charge c) d ∧
      ∀ w n, finishes c out s w n ↔ finishes c out d w n := by
  obtain ⟨d, hd, hc, hp⟩ := private_cover (accepts c out) (charge c) s
  have e := (split_iff hd).mpr hc
  exact ⟨d, hd, e, hp, preserves_total e⟩

/-- A forward path match suffices. The path chosen for a later request
starts at the retained endpoint and may depend on the requested suffix. -/
theorem replace_by_simulation {b : BisimulationWitness S}
    (fwd : Matches b c) (same : ∀ {y z}, b.Related y z → out y ⊆ out z)
    (replace : ∀ h ∈ s, ∃ g ∈ d, Nonempty (b.Related h.last g.last) ∧
      spent c g.path ≤ spent c h.path) :
    Covers (accepts c out) (charge c) s d := by
  rintro h hh ⟨w,n⟩ ⟨y,r,le,e⟩
  obtain ⟨g, hg, ⟨rel⟩, cost⟩ := replace h hh
  obtain ⟨z, q, eq, ⟨next⟩⟩ := lift_path fwd r rel
  exact ⟨g, hg, ⟨z, q, eq ▸ le, same next e⟩, cost⟩

/-- With complete deterministic step accounting the observer can be read
off the lifted suffix state together with the charge of the retained path. -/
theorem lifted_iff {grade : S.StepSpend (Multiplicative ℕ)}
    (ok : Accounts grade (Multiplicative.ofAdd ∘ c)) (w : W) (m b : ℕ) :
    splitReport c out s (w,m) b ↔
      ∃ h ∈ s, spent c h.path ≤ b ∧ ∃ y, ∃ k ≤ m,
        (S.spendLift grade).MultiStep (h.last,1) (y,Multiplicative.ofAdd k) ∧ w ∈ out y := by
  constructor
  · rintro ⟨h, hh, e, le⟩
    exact ⟨h, hh, le, (attainable_iff_lift ok out _ m w).mp e⟩
  · rintro ⟨h, hh, le, e⟩
    exact ⟨h, hh, (attainable_iff_lift ok out _ m w).mpr e, le⟩

/-- Changing the starting balance translates the ending balance. Path
histories are retained and no commutativity of the underlying GSLT is used. -/
theorem shift {grade : S.StepSpend (Multiplicative ℕ)}
    (ok : Accounts grade (Multiplicative.ofAdd ∘ c)) (y z : S.Term) (b k : ℕ) :
    (S.spendLift grade).MultiStep (y,1) (z,Multiplicative.ofAdd k) ↔
      (S.spendLift grade).MultiStep (y,Multiplicative.ofAdd b)
        (z,Multiplicative.ofAdd (b+k)) := by
  rw [history_iff ok, history_iff ok]
  apply exists_congr
  intro r
  simp only [one_mul]
  change Multiplicative.ofAdd k = _ ↔
    Multiplicative.ofAdd b * Multiplicative.ofAdd k = Multiplicative.ofAdd b * _
  exact (mul_left_cancel_iff).symm

theorem running_iff {grade : S.StepSpend (Multiplicative ℕ)}
    (ok : Accounts grade (Multiplicative.ofAdd ∘ c)) (w : W) (n : ℕ) :
    finishes c out s w n ↔
      ∃ h ∈ s, ∃ y, ∃ k, spent c h.path + k ≤ n ∧
        (S.spendLift grade).MultiStep (h.last,Multiplicative.ofAdd (spent c h.path))
          (y,Multiplicative.ofAdd (spent c h.path + k)) ∧ w ∈ out y := by
  rw [finishes_iff]
  constructor
  · rintro ⟨b, m, le, witness⟩
    obtain ⟨h, hh, hb, y, k, hk, run, e⟩ := (lifted_iff ok w m b).mp witness
    exact ⟨h, hh, y, k, (Nat.add_le_add hb hk).trans le, (shift ok _ _ _ _).mp run, e⟩
  · rintro ⟨h, hh, y, k, le, run, e⟩
    exact ⟨_, _, le, (lifted_iff ok w _ _).mpr
      ⟨h, hh, le_rfl, y, k, le_rfl, (shift ok _ _ _ _).mpr run, e⟩⟩

def start (x : S.Term) : Segment S x := ⟨x, .refl x⟩

/-- Under a total budget, a still unstarted path can reproduce the entire
execution from its source. -/
theorem start_total (hs : start x ∈ s) (w : W) (n : ℕ) :
    finishes c out s w n ↔ w ∈ attainable c out x n := by
  constructor
  · rintro ⟨h, _, y, r, le, e⟩
    exact ⟨y, h.path.append r, le, e⟩
  · rintro ⟨y, r, le, e⟩
    refine ⟨start x, hs, y, r, (spent_append c (start x).path r).trans_le ?_, e⟩
    change 0 + spent c r ≤ n
    rwa [zero_add]

section OneStep
abbrev oneStep := star Unit Unit
abbrev source : oneStep.Term := Sum.inl ()
def paid : Segment oneStep source :=
  ⟨Sum.inr (), .cons ⟨⟨rfl,rfl⟩⟩ (.refl _)⟩

def unitCost := toll (fun (_ _ : Unit) => 1)

/-- The unstarted and the already paid paths realize the same total
deadlines as the unstarted path alone. The extra path enables immediate
output when the remaining budget is zero. -/
theorem separate_budgets :
    let s : Finset (Segment oneStep source) := {paid, start source}
    let d : Finset (Segment oneStep source) := {start source}
    (∀ w n, finishes unitCost output s w n ↔ finishes unitCost output d w n) ∧
    ¬ (splitObserver unitCost output).Indistinguishable s d := by
  intro s d
  constructor
  · intro w n
    rw [start_total (s := s) (by simp [s]), start_total (s := d) (by simp [d])]
  · intro h
    have hc := (split_iff (d := d) (s := s) (by simp [s,d])).mp h
    obtain ⟨g, hg, ok, _⟩ := hc paid (by simp [s]) ((),0)
      ⟨Sum.inr (), .refl _, le_rfl, rfl⟩
    have eq : g = start source := mem_singleton.mp hg
    subst g
    exact Nat.not_succ_le_zero 0 ((star_iff (fun (_ _ : Unit) => 1) () () 0).mp ok)

end OneStep

end Mettapedia.GSLT.Dynamics.PricedPaths
