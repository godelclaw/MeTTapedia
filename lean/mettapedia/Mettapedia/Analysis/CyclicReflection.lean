import Mathlib.Data.Fintype.Vector
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Reflection on even cyclic words

If a cyclic functional is bounded by the mean of the values obtained
by reflecting either half, its maximum at fixed even length occurs on
a word alternating one letter with its reflected letter. A single
half-length suffices. No divisibility by higher powers of two is needed.
-/

set_option autoImplicit false
open Finset

namespace Mettapedia.Analysis.CyclicReflection

variable {ι : Type*} (τ : ι → ι)

def mirror (w : List ι) := w.reverse.map τ

def alternating (i : ι) : ℕ → List ι
  | 0 => []
  | k+1 => i :: alternating (τ i) k

@[simp] theorem length_mirror (w : List ι) : (mirror τ w).length = w.length := by
  simp [mirror]

@[simp] theorem length_alternating (i : ι) (k : ℕ) :
    (alternating τ i k).length = k := by
  induction k generalizing i <;> simp [alternating, *]

theorem mirror_cons (i : ι) (w : List ι) :
    mirror τ (i::w) = mirror τ w ++ [τ i] := by simp [mirror]

variable {τ} {n : ℕ} {F : List ι → ℝ} {M : ℝ}

private theorem extend (ht : Function.Involutive τ)
    (hc : ∀ a b, F (a++b) = F (b++a))
    (hf : ∀ a b, a.length = n → b.length = n →
      2 * F (a++b) ≤ F (a ++ mirror τ a) + F (mirror τ b ++ b))
    (hm : ∀ w, w.length = 2*n → F w ≤ M)
    {k : ℕ} (hk : k+1 ≤ n) {i : ι} {w : List ι}
    (hw : (alternating τ i (k+1) ++ w).length = 2*n)
    (he : F (alternating τ i (k+1) ++ w) = M) :
    ∃ v, (alternating τ (τ i) (k+2) ++ v).length = 2*n ∧
        F (alternating τ (τ i) (k+2) ++ v) = M := by
  let d := n-(k+1)
  let a := alternating τ (τ i) k ++ w.take d
  let b := w.drop d
  simp only [List.length_append,length_alternating] at hw
  have ha : a.length = n-1 := by simp [a,d]; omega
  have hb : b.length = n := by simp [b,d]; omega
  have hp := hf (i::a) b (by simp; omega) hb
  have hj : (i :: a) ++ b = alternating τ i (k+1) ++ w := by
    simp [a,b,alternating]
  rw [hj,he] at hp
  have hx := hm (mirror τ b ++ b) (by simp [hb]; omega)
  have hy := hm ((i::a) ++ mirror τ (i::a)) (by simp [ha]; omega)
  have hz : F ((i::a) ++ mirror τ (i::a)) = M := by linarith
  rw [mirror_cons,← List.append_assoc,hc] at hz
  refine ⟨w.take d ++ mirror τ a, ?_, ?_⟩
  · simp only [List.length_append,length_alternating,List.length_take,length_mirror,ha]
    unfold d
    omega
  · simpa only [alternating,ht i,List.nil_append,List.cons_append,
      a,List.append_assoc] using hz

theorem maximum [Fintype ι] (ht : Function.Involutive τ)
    (hc : ∀ a b, F (a++b) = F (b++a))
    (hf : ∀ a b, a.length = n → b.length = n →
      2 * F (a++b) ≤ F (a ++ mirror τ a) + F (mirror τ b ++ b))
    (hn : 0 < n) (w : List ι) (hw : w.length = 2*n) :
    ∃ i, F w ≤ F (alternating τ i n ++ mirror τ (alternating τ i n)) := by
  classical
  let f (z : List.Vector ι (2*n)) := F z.1
  obtain ⟨v, _, hmax⟩ := exists_max_image univ f
    ⟨⟨w,hw⟩,mem_univ _⟩
  let M := F v.1
  have hm (l : List ι) (hl : l.length = 2*n) : F l ≤ M := hmax ⟨l,hl⟩ (mem_univ _)
  have hr (k : ℕ) (hk : k+1 ≤ n) :
      ∃ i u, (alternating τ i (k+1) ++ u).length = 2*n ∧
        F (alternating τ i (k+1) ++ u) = M := by
    induction k with
    | zero =>
      have he := v.2
      cases h : v.1 with
      | nil => rw [h] at he; simp at he; omega
      | cons i u =>
        exact ⟨i,u,by rw [h] at he; exact he,congrArg F h.symm⟩
    | succ k ih =>
      obtain ⟨i,u,hu,he⟩ := ih (by omega)
      exact ⟨τ i, extend ht hc hf hm (by omega) hu he⟩
  have hp := hr (n-1) (by omega)
  rw [Nat.sub_add_cancel hn] at hp
  obtain ⟨i,u,hu,he⟩ := hp
  have hl : u.length = n := by simp at hu; omega
  have hj := hf (alternating τ i n) u (by simp) hl
  have hx := hm (mirror τ u ++ u) (by simp [hl]; omega)
  exact ⟨i, by linarith only [hm w hw,hj,hx,he]⟩

theorem alternating_cycle (ht : Function.Involutive τ) (i : ι) (n : ℕ) :
    alternating τ i n ++ mirror τ (alternating τ i n) = alternating τ i (2*n) := by
  induction n generalizing i with
  | zero => simp [alternating, mirror]
  | succ n ih =>
    rw [alternating,mirror_cons,List.cons_append,← List.append_assoc,ih]
    rw [show 2*(n+1)=2*n+1+1 by omega, alternating]
    congr 1
    clear ih
    induction n with
    | zero => simp [alternating]
    | succ n ih =>
      rw [show 2*(n+1)=2*n+1+1 by omega, alternating, alternating]
      simp only [List.cons_append,ht i]
      rw [ih]
      simp only [alternating,ht i]

end Mettapedia.Analysis.CyclicReflection
