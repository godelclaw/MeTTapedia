import MettapediaFourColor.LocalPortWindowCount
import MettapediaFourColor.LocalPortFaceClass

/-!
# Opening a site shared by several pentagonal windows

For windows covering the rim, a common site accepts a centre exactly
when its colour occurs just once in each window. The tests refer to
one colouring of the actual exterior.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open Ten
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {a : Ink}
  {k : ℕ} [NeZero k] {z : Fin k → W} {s : Ten.Site → Fin k}
  {i j l : Ten.Site} {w v : Word 5} {t : Ten.Phase} {e : Ten.Palette}

namespace PlanarCuts
open Pentagon
variable {J : Type} {S : J → Ten.Site → Fin k}

namespace Windows
variable [Fintype W] {r : W → Ink} {E : J → Ten.Palette}
  {c d : J → Ten.Phase} (b : Windows H p z S)


abbrev Spans (S : J → Ten.Site → Fin k) := ∀ x, ∃ i j, S i j = x

abbrev Tests (u : J → Ten.Site) (c : J → Ten.Phase) :=
  ∀ i, Ten.only (Ten.row (c i)) (u i)

include b in
theorem test [Nonempty J] (frame : Frame p z S E) (spans : Spans S) {x : Fin k}
    (u : J → Ten.Site) (atSite : ∀ i, S i (u i) = x)
    (h : q ∈ sector H p z S) :
    Cycle.freeAt (q ∘ z) x ↔ Tests u (read z S E q) := by
  let C := read z S E q
  have eq (i j) : q (z (S i j)) = E i (Ten.row (C i) j) :=
    congrFun (b.decoded frame h i) j
  constructor
  · rintro ⟨a,free⟩
    obtain ⟨i⟩ := ‹Nonempty J›
    obtain ⟨j,hj⟩ := (b.disk i).full q (inside.mp h).1 a
    have single (l) (hl : q (z l) = a) : l = x :=
      Classical.byContradiction fun ne => free l ne hl.symm
    have ha : q (z x) = a := by rw [← single _ hj]; exact hj
    intro m t same
    have atx : S m t = x := single _ (calc
      q (z (S m t)) = E m (Ten.row (C m) t) := eq m t
      _ = E m (Ten.row (C m) (u m)) := congrArg (E m) same
      _ = q (z (S m (u m))) := (eq m _).symm
      _ = a := by rw [atSite,ha])
    exact (b.disk m).distinct (congrArg z (atx.trans (atSite m).symm))
  intro ok
  refine ⟨q (z x),fun l ne e => ?_⟩
  obtain ⟨m,t,rfl⟩ := spans l
  have st : t = u m := ok m t ((E m).injective (by
    change E m (Ten.row (C m) t) = E m (Ten.row (C m) (u m))
    rw [← eq,← eq,atSite]
    exact e.symm))
  exact ne ((congrArg (S m) st).trans (atSite m))

end Windows
end PlanarCuts


end
end FourColor.Augment.Local.Port.Dual
