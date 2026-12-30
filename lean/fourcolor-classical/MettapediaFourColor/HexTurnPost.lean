import MettapediaFourColor.HexTurnFinish

/-!
# Shade comparisons at both ends of a path
-/
namespace FourColor.HexTurn
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open FourColor.Augment.Local.Port.Wheel.Parallel
open FourColor.Augment.Local.Port.Dual.Moment
open FourColor.Augment.Local.Port.Dual
open Fin.NatCast
variable {V : Type} {G : SimpleGraph V} {R : Data G}
  {l r p q : V → F2} {x y u v : V} {z : Fin 5 → V} {c : F2}

/-- A comparison is an obligation on actual unchanged neighbours. -/
def Posts (G : SimpleGraph V) (l r : V → F2) (c : F2) (x u v : V) :=
  G.Adj x u ∧ G.Adj x v ∧ l u = r u ∧ l v = r v ∧ r u = c ∧ r v = c

theorem posts_iff : CoverAt G l r c p x ↔ ∀ ⦃u v⦄, Posts G l r c x u v → p u = p v :=
  ⟨fun h _ _ a => h a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2,
    fun h _ _ a b f g i j => h ⟨a,b,f,g,i,j⟩⟩

/-- At a middle the same comparison is present in both orientations. -/
def Shaft (G : SimpleGraph V) (l r : V → F2) (c : F2) (p : V → F2) :=
  ∀ ⦃x⦄, Mark l r x → ¬ Tip G l r x → CoverAt G l r c p x

def Mouths (G : SimpleGraph V) (l r w : V → F2) (c : F2) (p : V → F2) :=
  ∀ ⦃x⦄, Mark l r x → Tip G l r x → w x = c → CoverAt G l r c p x

def FrameShade (G : SimpleGraph V) (l r : V → F2) (c : F2) (p : V → F2) :=
  OutsideShade G l r c p ∧ Shaft G l r c p

def KeepsEnds (G : SimpleGraph V) (l r w : V → F2) (c : F2) (p : V → F2) :=
  FrameShade G l r c p ∧ Mouths G l r w c p

variable [G.LocallyFinite] [Finite V] (geo : WheelGeometricDomain.Data R) (h : Wires G l r)

include geo h

theorem Wires.shaft_of_shading {w : V → F2} (keep : ∀ i, l i = r i → w i = r i)
    (alt : AlternatingOn G l r w) (s : Shading G w c p) : Shaft G l r c p := by
  intro i di mid a b ia ib fa fb ca cb
  have wa : w a = c := (keep a fa).trans ca
  have wb : w b = c := (keep b fb).trans cb
  by_cases eq : a = b
  · rw [eq]
  obtain ⟨j,ij,dj,ja,jb⟩ := h.across geo di mid ia ib fa fb (ca.trans cb.symm) eq
  rcases one_of_two (alt di dj ij) c with u|u
  · exact common_bit (s ia u.symm wa) (s ib u.symm wb)
  exact common_bit (s ja u.symm wa) (s jb u.symm wb)

/-- The input shade assignment may be kept on all the agreed sites. -/
theorem Wires.ends_iff {w : V → F2} (keep : ∀ i, l i = r i → w i = r i)
    (alt : AlternatingOn G l r w) :
    KeepsEnds G l r w c p ↔ ∃ q, Shading G w c q ∧ ∀ i, l i = r i → q i = p i := by
  constructor
  · rintro ⟨⟨outside,shaft⟩,ends⟩
    refine fill_shades outside keep alt ?_
    intro i d a
    by_cases t : Tip G l r i
    · exact ends d t a
    exact shaft d t
  rintro ⟨q,s,agree⟩
  have transport (i : V) (e : CoverAt G l r c q i) : CoverAt G l r c p i := by
    intro a b ia ib fa fb ca cb
    rw [← agree a fa,← agree b fb]
    exact e ia ib fa fb ca cb
  refine ⟨⟨?_,fun i d m => transport i (h.shaft_of_shading geo keep alt s d m)⟩,?_⟩
  · intro a b fa fb ab ca cb
    rw [← agree a fa,← agree b fb]
    exact s ab ((keep a fa).trans ca) ((keep b fb).trans cb)
  intro i _ _ e
  apply transport
  intro a b ia ib fa fb ca cb
  exact common_bit (s ia e ((keep a fa).trans ca)) (s ib e ((keep b fb).trans cb))

theorem Wires.end_test :
    HalfField G r c ↔ ∃ p, KeepsEnds G l r r c p := by
  have alt : AlternatingOn G l r r := fun _ _ i j a => h.stripe geo i j a
  constructor
  · rintro ⟨_,p,s⟩
    exact ⟨p,(h.ends_iff geo (fun _ _ => rfl) alt).mpr ⟨p,s,fun _ _ => rfl⟩⟩
  rintro ⟨p,k⟩
  obtain ⟨q,s,_⟩ := (h.ends_iff geo (fun _ _ => rfl) alt).mp k
  exact ⟨h.t,q,s⟩

end
end FourColor.HexTurn
