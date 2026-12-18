import MettapediaFourColor.LocalConflict
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Contracting the states with the same signs

A permitted set of edges may be specified by cardinality, by containment
in a ball, or by both. For unrestricted walks the realizability test uses
only compulsory clashes. Changing signs while retaining every edge is free.
-/

namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type} {G M N A B : SimpleGraph V} {p q : V → F2}

abbrev Region (V : Type) := Finset (Sym2 V) → Prop

def Fits (ok : Region V) (r : V → V → Prop) :=
  ∃ E, ok E ∧ ∀ x y, r x y → s(x,y) ∈ E

def Width (k : ℕ) : Region V := fun E => E.card ≤ k

def Radius (G : SimpleGraph V) (k : ℕ) : Region V :=
  fun E => ∃ c, ∀ x y, s(x,y) ∈ E → G.dist c x ≤ k ∧ G.dist c y ≤ k

abbrev Actual (G : SimpleGraph V) :=
  {z : SimpleGraph V × (V → F2) // State G z.1 z.2}

abbrev Field (G : SimpleGraph V) := {p // Good G p}

def Walk (ok : Region V) (a b : Actual G) :=
  Relation.ReflTransGen (fun u v : Actual G => Fits ok (Change u.val.1 v.val.1)) a b

def Route (ok : Region V) (a b : Field G) :=
  Relation.ReflTransGen (fun u v : Field G =>
    Fits ok (Clash (req G u.val) (req G v.val))) a b

def view (a : Actual G) : Field G := ⟨_,good a.property⟩

def root (p : Field G) : Actual G := ⟨(_,p.val),base p.property⟩

variable {ok : Region V} {a b c : Actual G}

theorem Walk.rev (h : Walk ok a b) : Walk ok b a := by
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨E,k,e⟩ := step
    exact .head ⟨E,k,fun x y t => e x y (Or.symm t)⟩ ih

theorem project (h : Walk ok a b) : Route ok (view a) (view b) := by
  induction h with
  | refl => exact .refl
  | @tail x y _ step ih =>
    obtain ⟨E,k,e⟩ := step
    exact .tail ih ⟨E,k,fun i j t => e i j (necessary x.property y.property i j t)⟩

variable (unit : ∀ x y : V, G.Adj x y → ok {s(x,y)}) [Finite V]

include unit in
theorem peel (t : State G N p) (h : State G M p) (sub : N ≤ M) :
    Walk ok (⟨(M,p),h⟩ : Actual G) ⟨(N,p),t⟩ := by
  let _ := Fintype.ofFinite V
  generalize eq : M.edgeFinset.card = n
  induction n using Nat.strong_induction_on generalizing M with
  | _ n ih =>
    by_cases same : M ≤ N
    · obtain rfl := le_antisymm same sub
      exact .refl
    change ¬ (∀ ⦃x y⦄, M.Adj x y → N.Adj x y) at same
    push Not at same
    obtain ⟨x,y,e,miss⟩ := same
    let D : SimpleGraph V := M.deleteEdges {s(x,y)}
    have d : ∀ {i j}, D.Adj i j ↔ M.Adj i j ∧ s(i,j) ≠ s(x,y) := by
      intro i j
      simp [D,deleteEdges_adj]
    have nd : N ≤ D := by
      intro i j a
      refine d.mpr ⟨sub a,fun he => miss ?_⟩
      change s(x,y) ∈ N.edgeSet
      rw [← he]
      exact a
    have dm : D < M :=
      lt_of_le_not_ge (fun _ _ z => (d.mp z).1) (fun u => (d.mp (u e)).2 rfl)
    have st : State G D p :=
      ⟨fun _ _ a => h.sub (dm.le a),fun _ _ _ a b => h.unique (dm.le a) (dm.le b),
        fun _ _ g k => t.signs g fun a => k (nd a)⟩
    clear_value D
    have lt : D.edgeFinset.card < M.edgeFinset.card :=
      Finset.card_lt_card (edgeFinset_strict_mono dm)
    refine .head ⟨{s(x,y)},unit x y (h.sub e),?_⟩
      (ih _ (lt.trans_eq eq) (M := D) st nd (by rfl))
    rintro i j (⟨a,b⟩|⟨a,b⟩)
    · exact Finset.mem_singleton.mpr (Classical.byContradiction fun z => b (d.mpr ⟨a,z⟩))
    · exact (b (dm.le a)).elim

include unit in
theorem collapse (a : Actual G) : Walk ok a (root (view a)) := by
  rcases a with ⟨⟨M,p⟩,s⟩
  exact peel unit (base (good s)) s (forced s)

include unit in
theorem realize {u v : Field G} (h : Route ok u v) : Walk ok (root u) (root v) := by
  induction h with
  | refl => exact .refl
  | @tail x y _ step ih =>
    obtain ⟨E,k,e⟩ := step
    let l : Actual G := ⟨(_,x.val),padded x.property y.property⟩
    let r : Actual G := ⟨(_,y.val),padded y.property x.property⟩
    have jump : Walk ok l r :=
      .single ⟨E,k,fun i j z => e i j (padded_diff _ _ _ _ z)⟩
    exact ih.trans ((collapse unit l).rev.trans (jump.trans (collapse unit r)))

include unit in
theorem unrestricted_iff (a b : Actual G) :
    Walk ok a b ↔ Route ok (view a) (view b) :=
  ⟨project,fun h => (collapse unit a).trans ((realize unit h).trans (collapse unit b).rev)⟩

end
end FourColor.Augment.Local
