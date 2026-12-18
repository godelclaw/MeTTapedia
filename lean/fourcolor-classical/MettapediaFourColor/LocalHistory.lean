import MettapediaFourColor.LocalSlide

/-!
# Rank policy for a sequence of matching moves

The record is the smallest number of free vertices seen so far.
A new low becomes binding immediately. Signs may be reassigned on a
step, including a step on which the matching does not change.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {G M N : SimpleGraph V} {p : V → F2}

abbrev HState (G : SimpleGraph V) := Actual G × ℕ
abbrev value (a : Actual G) := rank a.val.1

def Leg (ok : Region V) (a b : Actual G) := Fits ok (Change a.val.1 b.val.1)

def StrictPath (ok : Region V) (a b : Actual G) :=
  Relation.ReflTransGen (fun u v => Leg ok u v ∧ value v < value u) a b

def NeutralPath (ok : Region V) (a b : Actual G) :=
  Relation.ReflTransGen (fun u v => Leg ok u v ∧ value v ≤ value u) a b

def Paid (ok : Region V) (spare : ℕ) (a b : HState G) :=
  Leg ok a.1 b.1 ∧ b.2 = min a.2 (value b.1) ∧ value b.1 ≤ a.2 + 2 * spare

def Buffered (ok : Region V) (spare : ℕ) (a b : Actual G) :=
  ∃ r, Relation.ReflTransGen (Paid ok spare) (a,value a) (b,r)

variable {a b : Actual G} {ok : Region V}

theorem StrictPath.neutral (h : StrictPath ok a b) : NeutralPath ok a b :=
  by
    induction h with
    | refl => exact .refl
    | tail _ k ih => exact .tail ih ⟨k.1,k.2.le⟩

theorem NeutralPath.paid (h : NeutralPath ok a b) (s : ℕ) :
    Relation.ReflTransGen (Paid ok s) (a,value a) (b,value b) := by
  induction h with
  | refl => exact .refl
  | tail _ k ih =>
    exact .tail ih ⟨k.1,(min_eq_right k.2).symm,k.2.trans (Nat.le_add_right _ _)⟩

theorem neutral_iff : NeutralPath ok a b ↔ Buffered ok 0 a b := by
  refine ⟨fun h => ⟨_,h.paid 0⟩,?_⟩
  rintro ⟨r,h⟩
  suffices ∀ z, Relation.ReflTransGen (Paid ok 0) (a,value a) z →
      NeutralPath ok a z.1 ∧ z.2 = value z.1 from (this (b,r) h).1
  intro z t
  induction t with
  | refl => exact ⟨.refl,rfl⟩
  | tail _ k ih =>
    have le := k.2.2
    rw [ih.2,Nat.mul_zero,Nat.add_zero] at le
    exact ⟨.tail ih.1 ⟨k.1,le⟩,k.2.1.trans (by rw [ih.2,min_eq_right le])⟩

theorem Buffered.walk {s : ℕ} (h : Buffered ok s a b) : Walk ok a b := by
  obtain ⟨r,h⟩ := h
  suffices ∀ z, Relation.ReflTransGen (Paid ok s) (a,value a) z → Walk ok a z.1 from this _ h
  intro z t
  induction t with
  | refl => exact .refl
  | tail _ k ih => exact .tail ih k.1

theorem Buffered.more {s t : ℕ} (h : Buffered ok s a b) (le : s ≤ t) :
    Buffered ok t a b := by
  obtain ⟨r,h⟩ := h
  suffices ∀ z, Relation.ReflTransGen (Paid ok s) (a,value a) z →
      Relation.ReflTransGen (Paid ok t) (a,value a) z from ⟨r,this _ h⟩
  intro z p
  induction p with
  | refl => exact .refl
  | tail _ k ih => exact .tail ih ⟨k.1,k.2.1,k.2.2.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left 2 le) _)⟩

abbrev now (s : State G M p) : Actual G := ⟨(M,p),s⟩

theorem available (small : rank N < rank M) :
    ∃ x y, Free M x ∧ N.Adj x y := by
  by_contra! h
  have sub : Finset.univ.filter (Free M) ⊆ Finset.univ.filter (Free N) := by
    intro x e
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun j => h x j (Finset.mem_filter.mp e).2⟩
  exact small.not_ge (Finset.card_le_card sub)

/-- Steps to an optimum with the given signs. A different optimum may
be cheaper to reach than a specified one. -/
theorem optimize (s : State G M p) :
    ∃ T, ∃ t : State G T p, rank T = deficit G p ∧ NeutralPath (Touching G) (now s) (now t) := by
  let N := best G p
  have n := best_legal (good s)
  generalize eq : size (N \ M) = k
  induction k using Nat.strong_induction_on generalizing M with
  | _ k ih =>
    rcases (minimum s).eq_or_lt with h|h
    · exact ⟨M,s,h.symm,.refl⟩
    obtain ⟨x,y,f,e⟩ := available h
    obtain ⟨T,a,d,c,l⟩ := slide s n f e
    obtain ⟨B,t,u,v⟩ := ih _ (l.trans_eq eq) a rfl
    exact ⟨B,t,u,.head (show Leg (Touching G) (now s) (now a) ∧
      value (now a) ≤ value (now s) from ⟨c,d⟩) v⟩

end
end FourColor.Augment.Local
