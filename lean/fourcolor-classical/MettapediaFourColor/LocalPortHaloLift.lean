import MettapediaFourColor.LocalPortHaloBand

/-!
# Colour both disks from one capped antiprism

The two disks may use different colours at their poles. They
agree on the entire belt with a single actual smaller colouring.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Halo
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Ring
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open LowFaces EndPiece
variable {I : Type} {s : Equiv.Perm I} {i j : I}

open Place FiniteAntiprism
variable {n : ℕ}

def inflate (s : Equiv.Perm I) (w : Bool → I → Ink) (h : Bool → Ink) (t : Site I) :=
  spread s (w t.1) (h t.1) t.2

theorem together {w : Bool → I → Ink} {h : Bool → Ink} (stars : ∀ b, Star s (w b) (h b))
    (ok : Belt s (w false) (w true)) : Vertex.Proper (band s) (inflate s w h) := by
  have one : ∀ {i j}, Rail s i j → inflate s w h i ≠ inflate s w h j := by
    intro i j e
    cases e with
    | disk b k => exact (stars b).fill k
    | cross i => exact ok.straight i
    | diag i => exact ok.slant i
  exact fun _ _ e => e.2.elim one (fun k => (one k).symm)

theorem restore {p : AntiprismDarts.Vertex (Fin (n + 5)) → Ink}
    (ok : Vertex.Proper (FiniteAntiprism.graph n) p) :
    ∃ b, Vertex.Proper (band (cycle n)) b ∧
      (∀ j, b (j,pole) = p (.inr j)) ∧ (∀ j i, b (j,u i) = p (.inl (j,i))) ∧
      ∀ j i, b (j,c i) = b (j,u (cycle n i)) := by
  let w (j : Bool) (i : Fin (n + 5)) := p (.inl (j,i))
  let h (j : Bool) := p (.inr j)
  have st (j : Bool) : Star (cycle n) (w j) (h j) := by
    constructor
    · intro i
      apply ok
      cases j
      · exact (AntiprismDarts.top_adj _ _ _ _ _).mpr (.inl rfl)
      exact (AntiprismDarts.bottom_adj _ _ _ _ _).mpr (.inl rfl)
    exact fun i => (ok (AntiprismDarts.pole_adj _ _ _ j i)).symm
  have link : Belt (cycle n) (w false) (w true) :=
    ⟨(st false).ring,(st true).ring,fun i => ok (AntiprismDarts.belt_adj _ _ _ i),
      fun i => ok ((AntiprismDarts.cross_adj _ _ _ _ i).mpr (.inr rfl))⟩
  exact ⟨_,together st link,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem coloured (n : ℕ) : Islands.Sides.paintable (band (cycle n)) := by
  obtain ⟨p⟩ := FiniteAntiprism.all_four_colourable n
  let e := Fintype.equivFinOfCardEq (by decide : Fintype.card Ink = 4)
  have ok : Vertex.Proper (FiniteAntiprism.graph n) (fun i => e.symm (p i)) :=
    fun _ _ h => e.symm.injective.ne (p.valid h)
  obtain ⟨b,q,_⟩ := restore ok
  exact ⟨b,q⟩

theorem conflict (n : ℕ) (gap : (n + 5) % 3 ≠ 0) :
    Islands.Sides.paintable (band (cycle n)) ∧
    ∀ w, Vertex.Proper (band (cycle n)) w → ∀ k d,
      total d (inkSet w k) < total d (marked (I := Fin (n + 5))) :=
  ⟨coloured n,fun _ ok => shortfall ok (no_fixed n) (full_lap n) gap⟩
end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Halo
