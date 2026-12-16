import Mettapedia.Combinatorics.WitnessRigidity.CollisionCost

/-!
# A sharp stability gap in expected multiplicity

Moving away from the least concentrated histogram costs at least
three eighths in expected fiber size. The loss is independent of
the number of block variables. At the optimum the entire histogram
is forced.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

namespace Diagram

variable {D E : Diagram} {a b : Bool} {r : Code D.Live}
variable {d : Bool → ℕ} {m i j : ℕ}
variable {S : Statistic} {φ : ℕ → ℤ} {c : ℕ}

def Level (d : Bool → ℕ) (c : ℕ) := ∀ b, c/2 ≤ d b ∧ d b ≤ (c+1)/2

theorem level_after (e : c = d false + d true) (i : d a = c/2) :
    Level (bump d a 1) (c+1) := by
  intro b
  cases a <;> cases b <;> simp [bump] at * <;> omega

theorem Level.cost (h : Level d c) (e : c = d false + d true) :
    paid φ d = middle φ c := by
  have x := h false
  have y := h true
  unfold paid middle
  rcases le_total (d false) (d true) with z|z
  · rw [show d false = c/2 by omega,show d true = (c+1)/2 by omega]
  rw [show d false = (c+1)/2 by omega,show d true = c/2 by omega,add_comm]

theorem Level.penalty (h : Level d c) (i : d a ≠ c/2) :
    2 * (increment square (d a) - increment square (c/2)) = 3 * (2:ℤ)^(c+1) := by
  have := h a
  rw [inc_square,inc_square, show d a = c/2+1 by omega,Nat.mul_add,
    show c+1 = 2*(c/2)+2 by omega,pow_add]
  ring

theorem History.stability (h : History d S) (e : c = d false + d true) :
    S = best c ∧ Level d c ∨
      3 * (2:ℤ)^c ≤ 4 * (S square - best c square) - 2 * (paid square d - middle square c) := by
  induction h generalizing c with
  | start =>
    left
    subst c
    exact ⟨rfl,fun _ => ⟨le_rfl,le_rfl⟩⟩
  | @next d S a h ih =>
    let k := d false + d true
    rw [bump_sum] at e
    change c = k+1 at e
    rw [e]
    rcases ih (c := k) rfl with ⟨f,g⟩|r
    · by_cases i : d a = k/2
      · exact .inl ⟨by rw [best,f,i],level_after rfl i⟩
      right
      rw [best,f,paid_next,g.cost rfl,middle_step,update_step,update_step]
      have := g.penalty i
      omega
    right
    have l : middle square (k+1) ≤ paid square (bump d a 1) := by
      have i := total_min square_mono (bump d a 1 false) (bump d a 1 true)
      rw [bump_sum] at i
      exact i
    rw [middle_step,paid_next] at l
    rw [best,paid_next,middle_step,update_step,update_step,pow_succ]
    omega

theorem Realizes.stability (h : Realizes c S) : S = best c ∨
    3 * (2:ℤ)^c ≤ 4 * (S square - best c square) := by
  obtain ⟨d,r,e⟩ := realizes_iff.mp h
  rcases r.stability e.symm with ⟨g,_⟩|k
  · exact .inl g
  have l : middle square c ≤ paid square d := by rw [← e]; exact total_min square_mono _ _
  right
  omega

theorem perturbed (c : ℕ) (h : 3 ≤ c) :
    ∃ S, History (balanced c) S ∧ 4 * (S square - best c square) = 3 * (2:ℤ)^c := by
  induction c, h using Nat.le_induction with
  | base =>
    have u := ((History.start.next true).next true).next false
    have e : bump (bump (bump (fun _ => 0) true 1) true 1) false 1 = balanced 3 := by
      funext b
      cases b <;> rfl
    rw [e] at u
    exact ⟨_,u,by decide +kernel⟩
  | succ k _ ih =>
    obtain ⟨S,h,e⟩ := ih
    let a := decide (k%2 = 0)
    have i : balanced k a = k/2 := by
      unfold balanced raw a
      by_cases e : k%2 = 0 <;> simp [e]
      omega
    have j : bump (balanced k) a 1 = balanced (k+1) := by
      funext b
      cases b <;> simp [balanced,raw,bump,a] <;> split <;> omega
    rw [← j]
    refine ⟨_,h.next a,?_⟩
    rw [best,i,update_step,update_step,pow_succ]
    omega

/-- At every block size at least three, the threshold itself is attained. -/
theorem stability_sharp (c : ℕ) (h : 3 ≤ c) :
    ∃ S, Realizes c S ∧ 4 * (S square - best c square) = 3 * (2:ℤ)^c := by
  obtain ⟨S,r,e⟩ := perturbed c h
  exact ⟨S,r.realizes (by simp [balanced,raw]; omega),e⟩

noncomputable def frequency (D : Diagram) (k : ℕ) : ℕ :=
  (univ.filter fun r => D.mass r = k).card

theorem frequency_eq (D : Diagram) (k : ℕ) :
    (D.frequency k : ℤ) = D.score (fun x => if x = k then 1 else 0) := by
  simp [frequency,score]

theorem Full.near_optimal (h : D.Full) (t : Formula D) (n : D.n = D.c+1)
    (l : 4 * (D.score square - best D.c square) < 3 * (2:ℤ)^D.c) (k : ℕ) :
    (D.frequency k : ℤ) = best D.c (fun x => if x = k then 1 else 0) := by
  have g : Realizes D.c D.score := ⟨D,t,rfl,n,(full_iff t).mpr h,rfl⟩
  rw [frequency_eq,g.stability.resolve_right (not_le_of_gt l)]

end Diagram

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
