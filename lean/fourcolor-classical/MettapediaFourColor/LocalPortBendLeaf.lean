import MettapediaFourColor.LocalPortBendTerminals

/-!
# Changing a non-root corner

Suppose one triple has a common colour A. A non-root corner of
the other triple takes the partner A' of A. The centre opposite
the changed corner can take A'. On the side of the change, only
the root still has the other low bit, so its partner is available.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Bend
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open Crown (ink)
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W}
  {b c : W → F2} {i j : W}

variable {x y k w s t : W} {a : Bool} {d : W → F2} {r : Fin 3 → W}
variable {v : Fin 7 → W} {j' : Fin 3}

private def topSide (j : Fin 6) := j.val ≤ 3
private def bottomSide (j : Fin 6) := 3 ≤ j.val ∨ j.val = 0

private theorem positions :
    ∀ a : Bool, ∀ j : Fin 3, j ≠ 0 →
      ∀ i : Fin 3, i ≠ 0 → i ≠ j →
        (topSide (pos (!a) j) → ¬topSide (pos (!a) i)) ∧
        (¬topSide (pos (!a) j) → ¬bottomSide (pos (!a) i)) := by
  unfold topSide bottomSide
  decide

private theorem other_side : ∀ a : Bool, ∀ j : Fin 3, j ≠ 0 →
    topSide (pos (!a) j) → ¬bottomSide (pos (!a) j) := by
  unfold topSide bottomSide
  decide

theorem leaf {word : Word 6} {A : Ink} (ne : j' ≠ 0)
    (mark : bit (ink 2) A = code a)
    (equal : ∀ i, word (pos a i) = A)
    (changed : word (pos (!a) j') = A + ink 2)
    (others : ∀ i, i ≠ j' → bit (ink 2) (word (pos (!a) i)) = code (!a)) :
    Fill word := by
  let R := word (pos (!a) 0)
  have old : bit (ink 2) R = code (!a) := others _ ne.symm
  have diff (u : Ink) : u + ink 2 ≠ u :=
    (show ∀ u : Ink, u + ink 2 ≠ u by decide +kernel) u
  have separate {u v : Ink} (hu : bit (ink 2) u = code a)
      (hv : bit (ink 2) v = code (!a)) : u ≠ v :=
    fun e => distinct a (hu.symm.trans ((congrArg _ e).trans hv))
  have va : bit (ink 2) (A + ink 2) = code a := (same_bit _ _).trans mark
  have vr : bit (ink 2) (R + ink 2) = code (!a) := (same_bit _ _).trans old
  have opp (i : Fin 6) (avoid : i ≠ pos (!a) j') : A + ink 2 ≠ word i := by
    obtain ⟨u,t,rfl⟩ := index_split i
    rcases (show ∀ a u : Bool, u = a ∨ u = !a by decide) a u with e|e
    · rw [e,equal]; exact diff A
    subst u
    exact separate va (others _ (fun h => avoid (congrArg _ h)))
  have own (i : Fin 6) (side :
      (topSide (pos (!a) j') ∧ topSide i) ∨ (¬topSide (pos (!a) j') ∧ bottomSide i)) :
      R + ink 2 ≠ word i := by
    obtain ⟨u,t,rfl⟩ := index_split i
    rcases (show ∀ a u : Bool, u = a ∨ u = !a by decide) a u with e|e
    · rw [e,equal]; exact (separate mark vr).symm
    subst u
    by_cases zero : t = 0
    · rw [zero]; exact diff R
    by_cases change : t = j'
    · rw [change,changed]; exact (separate va vr).symm
    have place := positions a j' ne t zero change
    exact (side.elim (fun h => place.1 h.1 h.2) (fun h => place.2 h.1 h.2)).elim
  by_cases top : topSide (pos (!a) j')
  · have l (i) (p : topSide i) := own i (.inl ⟨top,p⟩)
    have r (i) (p : bottomSide i) :=
      opp i (fun e => other_side a j' ne top (e ▸ p))
    unfold topSide at l
    unfold bottomSide at r
    exact ⟨_,_,(separate va vr).symm,l 0 (by decide),l 1 (by decide),l 2 (by decide),
      l 3 (by decide),r 3 (by decide),r 4 (by decide),r 5 (by decide),r 0 (by decide)⟩
  have l (i) (p : topSide i) := opp i (fun e => top (e ▸ p))
  have r (i) (p : bottomSide i) := own i (.inr ⟨top,p⟩)
  unfold topSide at l
  unfold bottomSide at r
  exact ⟨_,_,separate va vr,l 0 (by decide),l 1 (by decide),l 2 (by decide),
    l 3 (by decide),r 3 (by decide),r 4 (by decide),r 5 (by decide),r 0 (by decide)⟩


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Bend
