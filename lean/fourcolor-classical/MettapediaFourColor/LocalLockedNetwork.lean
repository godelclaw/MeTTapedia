import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import MettapediaFourColor.LocalSharedExterior

/-!
# Propagation on prescribed edit regions

An index labels an occurrence of a sign field. For each spatial edge,
a graph on the indices says where its matching bit must stay unchanged.
A fixed matching is specified by giving equal lower and upper bounds.
An unconstrained index uses the empty graph and the ambient graph.

The least realization propagates only compulsory edges. To optimize
one index, add a matching there and copy each of its edges in its own
component. All added edges come from a single matching, even where
their components overlap.
-/

namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

structure Plan (V ι : Type) where
  sign : ι → V → F2
  lower : ι → SimpleGraph V
  upper : ι → SimpleGraph V
  locks : Sym2 V → SimpleGraph ι

namespace Plan
variable {V ι : Type} {G B : SimpleGraph V} {P : Plan V ι}
  {i j t : ι} {x y : V} {M : ι → SimpleGraph V}

structure Run (G : SimpleGraph V) (P : Plan V ι) (M : ι → SimpleGraph V) : Prop where
  state : ∀ i, State G (M i) (P.sign i)
  low : ∀ i, P.lower i ≤ M i
  high : ∀ i, M i ≤ P.upper i
  fixed : ∀ ⦃i j x y⦄, (P.locks s(x, y)).Adj i j → (M i).Adj x y → (M j).Adj x y

theorem Run.along (h : Run G P M) (w : (P.locks s(x, y)).Reachable i j) :
    (M i).Adj x y → (M j).Adj x y := by
  obtain ⟨w⟩ := w
  induction w with
  | nil => exact id
  | cons a _ ih => exact fun m => ih (h.fixed a m)

def base (G : SimpleGraph V) (P : Plan V ι) (i : ι) : SimpleGraph V where
  Adj x y := ∃ j, (P.locks s(x, y)).Reachable i j ∧
    ((req G (P.sign j)).Adj x y ∨ (P.lower j).Adj x y)
  symm := by
    constructor
    rintro x y ⟨j,w,e⟩
    exact ⟨j,by rw [Sym2.eq_swap]; exact w,e.imp (fun a => a.symm) (fun a => a.symm)⟩
  loopless := by
    constructor
    rintro x ⟨_,_,e⟩
    exact e.elim (fun a => a.ne rfl) (fun a => a.ne rfl)

theorem Run.contains (h : Run G P M) (i : ι) : base G P i ≤ M i := by
  rintro x y ⟨j,w,e⟩
  exact h.along w.symm (e.elim (fun a => forced (h.state j) a) (fun a => h.low j a))

def Clear (G : SimpleGraph V) (P : Plan V ι) : Prop :=
  ∀ i, PairingChange G (base G P i) ∧ base G P i ≤ P.upper i

theorem Run.clear (h : Run G P M) : Clear G P :=
  fun i => ⟨⟨(h.contains i).trans (h.state i).sub,
    fun _ _ _ a b => (h.state i).unique (h.contains i a) (h.contains i b)⟩,
    (h.contains i).trans (h.high i)⟩

theorem Clear.run (a : Clear G P) : Run G P (base G P) := by
  refine ⟨fun i => ⟨(a i).1.sub,(a i).1.unique,fun _ _ g k d =>
    k ⟨i,.refl _,.inl ⟨g,d⟩⟩⟩,fun i _ _ e => ⟨i,.refl _,.inr e⟩,fun i => (a i).2,?_⟩
  rintro i j x y e ⟨k,w,d⟩
  exact ⟨k,e.symm.reachable.trans w,d⟩

theorem feasible_iff : (∃ M, Run G P M) ↔ Clear G P :=
  ⟨fun ⟨_,h⟩ => h.clear,fun a => ⟨_,a.run⟩⟩

/-- An edge available at t must fit everywhere its bit would travel. -/
def residual (G : SimpleGraph V) (P : Plan V ι) (t : ι) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ∀ i, (P.locks s(x, y)).Reachable t i →
    (P.upper i).Adj x y ∧ Free (base G P i) x ∧ Free (base G P i) y
  symm := by
    constructor
    rintro x y ⟨e,k⟩
    refine ⟨e.symm,fun i w => ?_⟩
    rw [Sym2.eq_swap] at w
    obtain ⟨d,a,b⟩ := k i w
    exact ⟨d.symm,b,a⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def spread (P : Plan V ι) (t : ι) (B : SimpleGraph V) (i : ι) : SimpleGraph V where
  Adj x y := B.Adj x y ∧ (P.locks s(x, y)).Reachable t i
  symm := by
    constructor
    rintro x y ⟨e,w⟩
    exact ⟨e.symm,by rw [Sym2.eq_swap]; exact w⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem home (P : Plan V ι) (t : ι) (B : SimpleGraph V) : spread P t B t = B :=
  le_antisymm (fun _ _ e => e.1) fun _ _ e => ⟨e,.refl _⟩

theorem Clear.lift (a : Clear G P) (b : PairingChange (residual G P t) B) :
    Run G P (fun i => base G P i ⊔ spread P t B i) := by
  have d := a.run
  have safe {i : ι} {x y : V} (e : (spread P t B i).Adj x y) :=
    (b.sub e.1).2 i e.2
  refine ⟨?_,fun i => (d.low i).trans le_sup_left,?_,?_⟩
  · intro i
    refine ⟨?_,?_,fun _ _ g k => (d.state i).signs g fun e => k (.inl e)⟩
    · exact sup_le (d.state i).sub (fun _ _ e => (b.sub e.1).1)
    rintro x y z (e|e) (f|f)
    · exact (d.state i).unique e f
    · exact ((safe f).2.1 _ e).elim
    · exact ((safe e).2.1 _ f).elim
    exact b.unique e.1 f.1
  · exact fun i => sup_le (d.high i) (fun _ _ e => (safe e).1)
  rintro i j x y link (e|e)
  · exact .inl (d.fixed link e)
  exact .inr ⟨e.1,e.2.trans link.reachable⟩

theorem Run.remainder (h : Run G P M) (t : ι) :
    PairingChange (residual G P t) (M t \ base G P t) := by
  refine ⟨?_,fun _ _ _ a b => (h.state t).unique a.1 b.1⟩
  have vacant {i : ι} {x y : V} (m : (M t).Adj x y)
      (off : ¬(base G P t).Adj x y) (w : (P.locks s(x, y)).Reachable t i) :
      Free (base G P i) x := by
    intro z e
    have d := (h.state i).unique (h.contains i e) (h.along w m)
    subst z
    exact off (h.clear.run.along w.symm e)
  rintro x y ⟨e,n⟩
  refine ⟨(h.state t).sub e,fun i w =>
    ⟨h.high i (h.along w e),vacant e n w,vacant e.symm (fun b => n b.symm) ?_⟩⟩
  rw [Sym2.eq_swap]
  exact w

theorem at_iff (a : Clear G P) (t : ι) (N : SimpleGraph V) :
    (∃ M, Run G P M ∧ M t = N) ↔
      ∃ B, PairingChange (residual G P t) B ∧ N = base G P t ⊔ B := by
  constructor
  · rintro ⟨M,h,rfl⟩
    exact ⟨_,h.remainder t,(sup_sdiff_cancel_right (h.contains t)).symm⟩
  rintro ⟨B,b,rfl⟩
  exact ⟨_,a.lift b,by rw [home]⟩

end Plan
end
end FourColor.Augment.Local
