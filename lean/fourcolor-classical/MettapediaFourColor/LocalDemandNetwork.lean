import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import MettapediaFourColor.LocalSharedDeparture

/-!
# Minimum-change witnesses on an arbitrary network of sign fields

Each vertex of T carries a field on the same graph G. A link asks for
exactly the compulsory matching changes between the two fields. Propagate
each compulsory edge of G along every link where that edge must stay.
An inconsistent meeting of two propagated demands is the only obstruction.
No tree assumption or bound on the number of fields is needed.
-/

namespace FourColor.Augment.Local.Departure
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable
variable {V ι : Type} {G : SimpleGraph V} {T : SimpleGraph ι}
  {q : ι → V → F2} {i j : ι} {x y : V} {M : ι → SimpleGraph V}

inductive Demand (G : SimpleGraph V) (T : SimpleGraph ι) (q : ι → V → F2) :
    ι → V → V → Prop
  | seed {i : ι} {x y : V} : (req G (q i)).Adj x y → Demand G T q i x y
  | carry {i j : ι} {x y : V} : Demand G T q i x y → T.Adj i j →
      ¬Clash (req G (q i)) (req G (q j)) x y → Demand G T q j x y

theorem Demand.sub (d : Demand G T q i x y) : G.Adj x y := by
  induction d with
  | seed e => exact e.1
  | carry _ _ _ ih => exact ih

theorem Demand.flip (d : Demand G T q i x y) : Demand G T q i y x := by
  induction d with
  | seed e => exact .seed e.symm
  | carry _ a k ih =>
    refine .carry ih a ?_
    rintro (⟨b,h⟩|⟨b,h⟩)
    · exact k (.inl ⟨b.symm,h.symm⟩)
    exact k (.inr ⟨b.symm,h.symm⟩)

def least (G : SimpleGraph V) (T : SimpleGraph ι) (q : ι → V → F2) (i : ι) :
    SimpleGraph V where
  Adj := Demand G T q i
  symm := ⟨fun _ _ h => h.flip⟩
  loopless := ⟨fun _ h => h.sub.ne rfl⟩

def Consistent (G : SimpleGraph V) (T : SimpleGraph ι) (q : ι → V → F2) :=
  ∀ ⦃i x y z⦄, Demand G T q i x y → Demand G T q i x z → y = z

structure Realizes (G : SimpleGraph V) (T : SimpleGraph ι) (q : ι → V → F2)
    (M : ι → SimpleGraph V) : Prop where
  state : ∀ i, State G (M i) (q i)
  link : ∀ ⦃i j⦄, T.Adj i j → Exact G (q i) (q j) (M i) (M j)

theorem Realizes.lower (h : Realizes G T q M) (i : ι) : least G T q i ≤ M i := by
  intro x y e
  change Demand G T q i x y at e
  induction e with
  | seed e => exact forced (h.state _) e
  | carry _ a k ih =>
    exact Classical.byContradiction fun off => k (((h.link a).2.2 _ _).mp (.inl ⟨ih,off⟩))

theorem Realizes.consistent (h : Realizes G T q M) : Consistent G T q :=
  fun i _ _ _ a b => (h.state i).unique (h.lower i a) (h.lower i b)

theorem Consistent.realize (h : Consistent G T q) : Realizes G T q (least G T q) := by
  have valid (i : ι) : State G (least G T q i) (q i) :=
    ⟨fun _ _ a => Demand.sub a,fun _ _ _ a b => h a b,
     fun _ _ g k d => k (Demand.seed ⟨g,d⟩)⟩
  refine ⟨valid,fun i j a => ⟨valid i,valid j,fun x y =>
    ⟨?_,necessary (valid i) (valid j) x y⟩⟩⟩
  intro e
  by_contra no
  rcases e with ⟨d,k⟩|⟨d,k⟩
  · exact k (Demand.carry d a no)
  exact k (Demand.carry d a.symm (fun b => no b.symm))

theorem network_iff :
    (∃ M, Realizes G T q M) ↔ Consistent G T q :=
  ⟨fun ⟨_,h⟩ => h.consistent,fun h => ⟨_,h.realize⟩⟩

/-- All choices beyond the forced part are constant along every link. -/
theorem Realizes.extra_step (h : Realizes G T q M) (a : T.Adj i j) :
    M i \ least G T q i ≤ M j \ least G T q j := by
  rintro x y ⟨m,off⟩
  have no : ¬Clash (req G (q i)) (req G (q j)) x y := by
    rintro (⟨u,_⟩|⟨_,v⟩)
    · exact off (Demand.seed u)
    exact exclude (h.state i) v m
  exact ⟨Classical.byContradiction fun n => no (((h.link a).2.2 x y).mp (.inl ⟨m,n⟩)),
    fun d => off (Demand.carry d a.symm (fun z => no z.symm))⟩

theorem Realizes.along (h : Realizes G T q M) (w : T.Reachable i j) :
    M i \ least G T q i = M j \ least G T q j := by
  obtain ⟨w⟩ := w
  induction w with
  | nil => rfl
  | cons a _ ih => exact (le_antisymm (h.extra_step a) (h.extra_step a.symm)).trans ih

end
end FourColor.Augment.Local.Departure
