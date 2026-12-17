import Mettapedia.Combinatorics.WitnessRigidity.DecoderClosure
import Mettapedia.Combinatorics.WitnessRigidity.DecoderRank

/-!
# Writing compressed codes on Hamming balls

Cubes of small Hamming weight determine all low-degree identities.
If both bitness of a writer and a complete round trip extend, the
writer must be injective on the whole input cube. This argument applies
to every coding of any domain that contains the ball.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Observation

variable {X I J K : Type*} [Field K] [Fintype I] [DecidableEq I]
  {p : X → Finset I} {n d e : ℕ}

omit [Fintype I] [DecidableEq I] in
theorem ball_determines (K : Type*) [Field K]
    (all : ∀ s : Finset I, #s ≤ n → ∃ x, p x = s) : Determines K p n := by
  intro z f deg zero
  induction z using Finset.strongInductionOn with
  | _ s ih =>
    by_cases small : #s ≤ n
    · exact zero s (all s small)
    have h := deg s (not_le.mp small)
    rw [sum_eq_single s] at h
    · exact (mul_eq_zero.mp h).resolve_left (by simp)
    · intro t ht ne
      rw [ih t (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp ht,ne⟩),mul_zero]
    simp

variable [Fintype J] [DecidableEq J] {c : X → Finset J}

theorem Determines.no_shrink (det : Determines K p n) (inj : Function.Injective p)
    (read : Decodes (bits K p) c d) (write : EncodesAt (bits K p) c e)
    (binary : e+e ≤ n) (identity : d*e ≤ n) (pos : 1 ≤ d*e) :
    Fintype.card I ≤ Fintype.card J := by
  have r : Decodes (bits K c) p e := by
    refine ⟨inj,?_⟩
    rintro _ ⟨i,rfl⟩
    exact write i
  obtain ⟨q,hq⟩ := r.extend (det.mono binary)
  have he : EncodesAt (bits K c) p d := fun i => read.read _ ⟨i,rfl⟩
  have full := hq.injective he (det.mono identity) pos
  have count := Fintype.card_le_of_injective q full
  rw [Fintype.card_finset,Fintype.card_finset] at count
  exact (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp count

theorem power_zero_eq {V : Set (X → K)} {f : X → K} (h : f ∈ power V 0) (x y : X) :
    f x = f y := by
  have law : LinearLaw (fun g : X → K => g x = g y) := by
    constructor
    · rfl
    · intro a b ha hb; exact congrArg₂ (· + ·) ha hb
    intro c a ha; exact congrArg (c * ·) ha
  apply power_induction law _ h
  intro m hm u _
  obtain rfl : m = 0 := by omega
  simp

theorem ball_write (all : ∀ s : Finset I, #s ≤ n → ∃ x, p x = s)
    (inj : Function.Injective p) (short : Fintype.card J < Fintype.card I)
    (read : Decodes (bits K p) c d) (write : EncodesAt (bits K p) c e)
    (nd : 2 ≤ d) (hn : 0 < n) : n < d*e := by
  have ne : 0 < e := by
    by_contra! h
    obtain rfl : e = 0 := by omega
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt short)
    obtain ⟨x,hx⟩ := all ∅ (by simp)
    obtain ⟨y,hy⟩ := all {i} (by rw [card_singleton]; exact hn)
    have eq : c x = c y := by
      ext j
      simpa [bit] using (congrArg (· = (1:K)) (power_zero_eq (write j) x y)).to_iff
    have g := congrArg p (read.inj eq)
    simp [hx,hy] at g
  by_contra! h
  have b : e+e ≤ n := by rw [← two_mul]; exact (Nat.mul_le_mul_right _ nd).trans h
  exact short.not_ge ((ball_determines K all).no_shrink inj read write b h (Nat.mul_pos (by omega) ne))

abbrev Ball (I : Type*) (n : ℕ) := {s : Finset I // s.card ≤ n}

theorem ball_affine (K : Type*) [Field K] (I : Type*) [Fintype I] [DecidableEq I] (hn : 0 < n) :
    width (bits K (Subtype.val : Ball I n → Finset I)) 1 = ↑(Fintype.card I) := by
  let z : Ball I n := ⟨∅,by simp⟩
  have : Nonempty (Ball I n) := ⟨z⟩
  exact affine_optimal K Subtype.val_injective fun i =>
    ⟨z,⟨{i},by rw [card_singleton]; exact hn⟩,notMem_empty _,rfl⟩

theorem ball_interpolation (f : Ball I n → K) :
    f ∈ power (bits K Subtype.val) n := by
  classical
  let g (s : Finset I) := if h : s.card ≤ n then f ⟨s,h⟩ else 0
  have e : f = fun x => g x.val := by ext x; simp [g,x.property]
  have deg : DegreeLE g (Fintype.card I) := fun s h => False.elim ((card_le_univ s).not_gt h)
  rw [e]
  apply deg.test Subtype.val (power_law _ _)
  intro s _
  by_cases sm : #s ≤ n
  · exact power_mono sm (read_monomial K _ s)
  have z : (fun x : Ball I n => monomial K s x.val) = 0 := by
    funext x
    exact ite_eq_right (fun hs => sm ((card_le_card hs).trans x.property))
  rw [z]
  exact Submodule.zero_mem _

end Mettapedia.Combinatorics.WitnessRigidity.Observation
