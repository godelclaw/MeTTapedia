import Mettapedia.Combinatorics.WitnessRigidity.PrefixRankAdvance

/-!
# Exact width from prefix ranks

For positive word length and positive width, all prefix rank tests
together are sufficient. An entire family of observations can share
one program, with the starting state selecting the observation.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrefixRank
open Matrix Finset
open scoped Classical

variable {E K : Type*} {n m q w : ℕ}
variable [Field K]

theorem run_cons (A : E → Matrix (Fin w) (Fin w) K) (B : Layers E K n w)
    (x : Word E (n+1)) :
    run (Fin.cons (α := fun _ => E → Matrix (Fin w) (Fin w) K) A B) x =
      A (x 0) * run B (Fin.tail x) := by
  simp [run,List.ofFn_succ,Fin.tail]

variable [Fintype E] [Nonempty E]

theorem Shared.program (j : Fin w) {f : Fin w → Word E (n+1) → K} (h : Shared f w) :
    ∃ M : Layers E K (n+1) w, ∀ i x, f i x = run M x i j := by
  induction n with
  | zero =>
    refine ⟨fun _ a => Matrix.of fun i _ => f i (fun _ => a), ?_⟩
    intro i x
    have e : (fun _ : Fin 1 => x 0) = x := by funext l; rw [Subsingleton.elim l 0]
    simp [run,e]
  | succ n ih =>
    let _ : Nonempty (Fin w) := ⟨j⟩
    obtain ⟨A,g,hg,eq⟩ := step h
    obtain ⟨B,hB⟩ := ih hg
    refine ⟨Fin.cons (α := fun _ => E → Matrix (Fin w) (Fin w) K) A B, ?_⟩
    intro i x
    have first := eq i (x 0) (Fin.tail x)
    rw [cons, Fin.cons_self_tail] at first
    rw [first,run_cons,Matrix.mul_apply]
    exact sum_congr rfl fun l _ => by rw [hB]

theorem Bounded.realizes (len : 0 < n) (pos : 0 < w) {f : Word E n → K}
    (h : Bounded f w) : Realizes f w := by
  cases n with
  | zero => omega
  | succ n =>
    let j : Fin w := ⟨0,pos⟩
    have sh : Shared (fun _ : Fin w => f) w := by
      intro m hm
      exact (rank_submatrix_le (cut f m) (Prod.snd (α := Fin w)) id).trans (h m hm)
    obtain ⟨M,ok⟩ := sh.program j
    exact ⟨M,j,j,ok j⟩

theorem realizes_iff (len : 0 < n) (pos : 0 < w) (f : Word E n → K) :
    Realizes f w ↔ Bounded f w :=
  ⟨Realizes.bounded, Bounded.realizes len pos⟩

theorem Limit.exact (len : 0 < n) (pos : 0 < w) {R L : Type*} [CommRing R] [Field L]
    {i : R →+* L} {v : R →+* K} (inj : Function.Injective i) {f : Word E n → K}
    (h : Limit R L i v f w) : Realizes f w :=
  (h.bounded inj).realizes len pos

end Mettapedia.Combinatorics.WitnessRigidity.PrefixRank
