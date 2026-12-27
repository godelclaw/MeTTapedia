import MettapediaFourColor.LocalPortSpreadDye

/-!
# Refine every triangle at once and insert a lens at each marked side
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Sheets
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {p : V → F2} {x y z : V}

variable {U : Type}

def rep (p : V → F2) (d : G.Dart) :=
  if p d.fst = p d.snd ∨ p d.fst = 0 then d else d.symm

abbrev Point (G : SimpleGraph V) (p : V → F2) (U : Type) :=
  U ⊕ Set.range (rep (G := G) p)

def mid (p : V → F2) (d : G.Dart) : Point G p U := .inr ⟨rep p d,d,rfl⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem shared (p : V → F2) (d : G.Dart) :
    mid (U := U) p d = mid p d.symm ↔ p d.fst ≠ p d.snd := by
  simp only [mid,Sum.inr.injEq,Subtype.mk.injEq,rep,show d.symm.fst = d.snd from rfl,
    show d.symm.snd = d.fst from rfl,
    Dart.symm_symm]
  have no : d ≠ d.symm := fun h => d.adj.ne (congrArg (fun e : G.Dart => e.fst) h)
  have diff := (show ∀ x y : F2, x ≠ y → (x = 0 ↔ y ≠ 0) by decide +kernel) (p d.fst) (p d.snd)
  split_ifs <;> grind

/-- Each triangle has one vertex of G as its name. Each dart out of
that vertex names a side. The two orientations of a side give its
two old end points. -/
inductive Join (p : V → F2) (endPt : G.Dart → U) :
    Point G p U → Point G p U → Prop
  | ray (d : G.Dart) : Join p endPt (.inl (endPt d)) (mid p d)
  | other (d : G.Dart) : Join p endPt (.inl (endPt d.symm)) (mid p d)
  | corner (d e : G.Dart) (same : d.fst = e.fst) (diff : d.snd ≠ e.snd) :
      Join p endPt (mid p d) (mid p e)
  | lens (d : G.Dart) (mark : p d.fst = p d.snd) :
      Join p endPt (mid p d) (mid p d.symm)

def mesh (p : V → F2) (endPt : G.Dart → U) := fromRel (Join p endPt)

def tint (p : V → F2) (f : Place V → Place V → ℕ) : Point G p U → Ink
  | .inl _ => 0
  | .inr d => dye (read p f d.val.fst d.val.snd)

variable {f : Place V → Place V → ℕ}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem tint_mid (t : Palette (offers G p) 3 f) (d : G.Dart) :
    tint (U := U) p f (mid (G := G) p d) = dye (read p f d.fst d.snd) := by
  change dye (read p f (rep p d).fst (rep p d).snd) = _
  unfold rep
  split
  · rfl
  next h => exact ((reverse t d.adj).mpr (not_or.mp h).1).symm

end Sheets

end
end FourColor.Augment.Local.Port.Height
