import MettapediaFourColor.LocalPortShoreProfile

/-!
# A single common crossing is equivalent to omitting one colour on the six marks
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Shore
open Fence Dual.Moment.Phase.Region.Splice.Barrier
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G M B H : SimpleGraph V} [DecidableRel G.Adj]
  {p : V → F2} {a : F2} {R S D : Finset V} {x y : V}

def Misses (G : SimpleGraph V) (p : V → F2) :=
  ∃ B K, Full G B ∧ Full (G \ B) K ∧
    ∀ ⦃i j⦄, (req G p).Adj i j → ¬ B.Adj i j

theorem Tight.five_iff (t : Tight G p a R) (g : Geometry G)
    (s : State G M p) (r : rank M = 2) (six : size (req G p) = 6)
    (b : Full G B) :
    ports B R = 5 ↔ ∀ ⦃i j⦄, (req G p).Adj i j → ¬ B.Adj i j := by
  have l := t.per_colour g s r b
  have k := t.other.per_colour g s r b
  have f : ports B Rᶜ = ports B R := by
    rw [ports,Dual.Moment.Phase.Region.Splice.Barrier.flip]; rfl
  constructor
  · intro five i j e
    by_cases v : p i = a
    · exact (no_touch b.sub t.1).mp (by omega) e v
    exact (no_touch b.sub t.other.1).mp (by omega) e
      ((show ∀ x y : F2, x ≠ y → x = y+1 by decide +kernel) _ _ v)
  intro h
  have z := (no_touch b.sub t.1).mpr fun _ _ e _ => h e
  omega

omit [DecidableEq V] [DecidableRel G.Adj] [Fintype V] in
theorem exchange (b : Full G B) (h : Full (G \ B) H) : Full (G \ H) B :=
  ⟨⟨fun _ _ e => ⟨b.sub e,fun f => (h.sub f).2 e⟩,b.unique⟩,b.hit⟩

theorem Tight.omission (t : Tight G p a R) (g : Geometry G)
    (s : State G M p) (r : rank M = 2) (six : size (req G p) = 6)
    (b : Full G B) (h : Full (G \ B) H) :
    Misses G p ∨ (ports B R = 3 ∧ ports H R = 3 ∧ ports ((G \ B) \ H) R = 3) := by
  rcases t.one_three_five g s r six b h with u|⟨_,_,_,z|z|z⟩
  · exact .inr u
  · exact .inl ⟨B,H,b,h,(t.five_iff g s r six b).mp z⟩
  · exact .inl ⟨H,B,lift_full h,exchange b h,(t.five_iff g s r six (lift_full h)).mp z⟩
  let k := third g b h
  exact .inl ⟨_,B,lift_full k,exchange b k,(t.five_iff g s r six (lift_full k)).mp z⟩

theorem Tight.omits_iff (t : Tight G p a R) (g : Geometry G)
    (s : State G M p) (r : rank M = 2) (six : size (req G p) = 6) :
    Join G R ↔ Misses G p := by
  constructor
  · intro u
    obtain ⟨B,H,b,h,z⟩ := (single_iff g).mp u
    exact (t.omission g s r six b h).resolve_right fun v => by
      have := v.2.1
      omega
  rintro ⟨B,H,b,h,off⟩
  have l := (t.five_iff g s r six b).mpr off
  have eq := additive b.sub R
  have := t.nine six
  exact join_iff.mpr ⟨B,b,passage_of_full g b h (t.odd g) (by omega)⟩

theorem Tight.independent {b : F2} (t : Tight G p a R) (u : Tight G p b S) (g : Geometry G)
    (s : State G M p) (r : rank M = 2) (six : size (req G p) = 6) :
    Join G R ↔ Join G S :=
  (t.omits_iff g s r six).trans (u.omits_iff g s r six).symm

end Shore

end
end FourColor.Augment.Local.Port.Height
