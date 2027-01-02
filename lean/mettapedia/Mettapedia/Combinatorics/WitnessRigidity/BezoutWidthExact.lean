import Mettapedia.Combinatorics.WitnessRigidity.BezoutWidthCuts

/-!
# Joining separately witnessed cut factorizations

A commutative Bézout ring allows a fresh choice of generators at
each cut. This gives one ordered product realizing the entire table.
The cut factorizations are existential and need no coherence data.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BezoutWidth
open Finset Matrix PrefixRank
open scoped Classical

variable {A B R : Type*} [CommRing R] {w : ℕ}

variable {E : Type*} [Fintype E] [Nonempty E] {n : ℕ} [IsBezout R]

theorem step [Fintype A] {f : A → Word E (n+1) → R} (h : Together f w) :
    ∃ (L : E → Matrix A (Fin w) R) (g : Fin w → Word E n → R),
      Together g w ∧ ∀ u a y, f u (PrefixRank.cons a y) = ∑ i, L a u i * g i y := by
  obtain ⟨L,C,eq⟩ := (recoverable_iff _).mpr (first h)
  exact ⟨fun a => Matrix.of fun u i => L (u,a) i,C * front f,mix h C,
    fun u a y => congrArg (fun M => M (u,a) y) eq⟩

theorem Together.program (j : Fin w) {f : Fin w → Word E (n+1) → R}
    (h : Together f w) :
    ∃ M : Layers E R (n+1) w, ∀ i x, f i x = run M x i j := by
  induction n with
  | zero =>
    refine ⟨fun _ a => Matrix.of fun i _ => f i (fun _ => a), ?_⟩
    intro i x
    have e : (fun _ : Fin 1 => x 0) = x := by funext l; rw [Subsingleton.elim l 0]
    simp [run,e]
  | succ n ih =>
    obtain ⟨A,g,hg,eq⟩ := step h
    obtain ⟨B,hB⟩ := ih hg
    refine ⟨Fin.cons (α := fun _ => E → Matrix (Fin w) (Fin w) R) A B, ?_⟩
    intro i x
    have first := eq i (x 0) (Fin.tail x)
    rw [PrefixRank.cons,Fin.cons_self_tail] at first
    rw [first]
    simp only [hB,run,List.ofFn_succ,List.prod_cons,Fin.cons_zero,Fin.cons_succ,Matrix.mul_apply,
      Fin.tail]

theorem realizes (len : 0 < n) (pos : 0 < w) (f : Word E n → R) :
    Realizes f w ↔ Tests f w := by
  refine ⟨necessary,fun h => ?_⟩
  cases n with
  | zero => omega
  | succ n =>
    let j : Fin w := ⟨0,pos⟩
    have ht : Together (fun _ : Fin w => f) w :=
      fun m hm => (h m hm).sub Prod.snd id
    obtain ⟨M,ok⟩ := ht.program j
    exact ⟨M,j,j,ok j⟩

theorem polynomial {D : ℕ} (len : 0 < n) (pos : 0 < w)
    {f : MvPolynomial (Fin n) R} (small : InBox D f) :
    AnyDegree f w ↔ Tests (table D f) w := by
  rw [any_iff small,realizes len pos]

end Mettapedia.Combinatorics.WitnessRigidity.BezoutWidth
