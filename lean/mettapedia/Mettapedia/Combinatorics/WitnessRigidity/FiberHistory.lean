import Mettapedia.Combinatorics.WitnessRigidity.FiberScores

/-!
# A binary word classifies all restriction histograms at equality

Choosing a bit increases its dimension by one. The new histogram
duplicates the old histogram, except that two copies of that one
constant cell are merged. Every sequence is realized by a chain
of binary gates.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

namespace Diagram

variable {D E : Diagram} {a b : Bool} {r : Code D.Live}
variable {d : Bool → ℕ} {m i j : ℕ}
variable {S : Statistic}

inductive History : (Bool → ℕ) → Statistic → Prop
  | start : History (fun _ => 0) (fun φ => 2 * φ 1)
  | next {d : Bool → ℕ} {S : Statistic} (a : Bool) (h : History d S) :
      History (bump d a 1) (update S (d a) 1)

theorem History.repeatBit (h : History d S) (a : Bool) (m : ℕ) :
    History (bump d a m) (update S (d a) m) := by
  induction m with
  | zero =>
    have i : bump d a 0 = d := by funext b; simp [bump]
    have j : update S (d a) 0 = S := by funext φ; simp [update]
    rwa [i,j]
  | succ m ih =>
    have i : bump (bump d a m) a 1 = bump d a (m+1) := by
      funext b
      by_cases e : b = a <;> simp [bump,e,Nat.add_assoc]
    have j : update (update S (d a) m) (bump d a m a) 1 = update S (d a) (m+1) := by
      funext φ
      simp only [update,bump,ite_true,← Nat.add_assoc,pow_succ]
      ring
    have := ih.next a
    rwa [i,j] at this

theorem outer_score (s : Bool) : (outer s).score = fun φ => 2 * φ 1 := by
  funext φ
  rw [score_eq _ _ true,(outer_shape s).mass_constant,(outer_shape s).mass_constant]
  have z : IsEmpty (outer s).Live := inferInstanceAs (IsEmpty Empty)
  rw [Fintype.sum_empty]
  simp [two_mul]

theorem Full.history (h : D.Full) (t : Formula D) (n : D.n = D.c + 1) :
    ∃ d, D.Shape d ∧ d false + d true = D.c ∧ History d D.score := by
  induction t with
  | inner s => change 0 = 1+1 at n; contradiction
  | outer s => exact ⟨_,outer_shape s,rfl,by rw [outer_score]; exact History.start⟩
  | @node a D E t u ih ik =>
    rcases h.split t u n with ⟨g,f,e⟩|⟨g,f,e⟩
    · obtain ⟨d,r,j,k⟩ := ih g f
      refine ⟨_,r.attach_right u e,by rw [bump_sum,j,e.exactSize]; rfl,?_⟩
      rw [r.score_right u e]
      exact k.repeatBit a _
    obtain ⟨d,r,j,k⟩ := ik g f
    refine ⟨_,r.attach_left t e,by rw [bump_sum,j,e.exactSize,Nat.add_comm]; rfl,?_⟩
    rw [r.score_left t e]
    exact k.repeatBit a _

def factor (a : Bool) := node (!a) (outer false) (inner false)

theorem factor_formula (a : Bool) : Formula (factor a) :=
  .node (!a) (.outer false) (.inner false)

theorem factor_thin (a : Bool) : (factor a).Thin a := by
  apply Side.thin _ (factor_formula a) rfl
  constructor
  · intro r
    change Branch Empty Unit at r
    rcases r with i|u|⟨i,_⟩
    · exact i.elim
    · exact ⟨(a,()),by cases a <;> rfl⟩
    exact i.elim
  exact ⟨(!a,()),by cases a <;> rfl⟩

theorem History.realize (h : History d S) :
    ∃ D, Formula D ∧ D.n = D.c + 1 ∧ D.c = d false + d true ∧ D.Shape d ∧ D.score = S := by
  induction h with
  | start => exact ⟨_,.outer false,rfl,rfl,outer_shape false,outer_score false⟩
  | @next d S a _ ih =>
    obtain ⟨D,t,n,k,g,rfl⟩ := ih
    refine ⟨_,.node a t (factor_formula a),?_,?_,g.attach_right (factor_formula a) (factor_thin a),
      g.score_right (factor_formula a) (factor_thin a)⟩
    · change D.n+1 = D.c+1+1
      omega
    rw [bump_sum,← k]
    rfl

def raw (i j : ℕ) (b : Bool) : ℕ := if b then j else i

theorem raw_history (i j : ℕ) : ∃ S, History (raw i j) S := by
  have x := (History.start.repeatBit false i).repeatBit true j
  have e : bump (bump (fun _ => 0) false i) true j = raw i j := by
    funext b
    cases b <;> simp [bump,raw]
  rw [e] at x
  exact ⟨_,x⟩

/-- All possible maximum fiber sizes, measured on the Boolean functions. -/
theorem peak_iff (c M : ℕ) :
    (∃ D, Formula D ∧ D.n = c+1 ∧ D.c = c ∧ D.count univ = 2^c+1 ∧ D.peakMass = M) ↔
      ∃ k, (c+1)/2 ≤ k ∧ k ≤ c ∧ M = 2^k := by
  constructor
  · rintro ⟨D,t,n,rfl,z,rfl⟩
    obtain ⟨d,h,x⟩ := ((full_iff t).mp z).geometry t n
    exact ⟨_,by omega,by omega,h.peak⟩
  rintro ⟨k,x,y,rfl⟩
  obtain ⟨S,h⟩ := raw_history k (c-k)
  obtain ⟨D,t,n,r,g,_⟩ := h.realize
  have i : D.c = c := by simp [raw] at r; omega
  refine ⟨D,t,by omega,i,?_,?_⟩
  · rw [← i]
    exact (full_iff t).mpr g.full
  rw [g.peak]
  simp [raw,max_eq_left (show c-k ≤ k by omega)]

end Diagram

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
