import MettapediaFourColor.LocalPortBlinkOuter
import MettapediaFourColor.LocalPortMomentStar
import MettapediaFourColor.LocalPortMomentDistinct
import MettapediaFourColor.LocalPortFloodOrigin

/-!
# Preparing an alternating hexagonal rim with two touching fives
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Blink
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore
variable {W : Type} {G : SimpleGraph W} {x y u v : W} {p q : W → Ink}
  {a b c d t : Ink} {z : Fin 5 → W} {S : Finset (W → Ink)} {i : Fin 5}
variable {n : ℕ} {r : W → Ink}
variable {w : Fin 5 → W}
open Port.Dual.Moment
variable [G.LocallyFinite] {R : Data G} {h : W} {b6 : Fin 6 → W}
open RimWord Triangle
variable {v7 : Fin 7 → W} {P : (W → Ink) → Prop}

theorem turn_rows (r : RimAt R x z) (geo : WheelGeometricDomain.Data R)
    (div : Divides (holeAt G x) z) : Disk G x z := by
  refine ⟨⟨r.spoke,r.edge geo.triangular,fun _ e => r.covers e⟩,?_,?_⟩
  · intro j k e
    by_cases hj : j + 1 = k
    · exact .inl hj.symm
    exact .inr (by_contra fun hk => r.no_chord geo _ _ hj (Ne.symm hk) e)
  intro j
  have eq : start z j = fun i => z (i + j) := by funext l; unfold start; rw [add_comm]
  rw [eq]
  exact Height.Flood.shift_divides div _

omit [G.LocallyFinite] in
theorem distinct_four {s : Fin 6 → Ink} (full : Moment.Full s)
    (l : s 2 = s 4) (m : s 3 = s 5) : Names (s 0) (s 1) (s 2) (s 3) := by
  let f : Fin 4 → Ink := ![s 0, s 1, s 2, s 3]
  have sur : Function.Surjective f := by
    intro w
    obtain ⟨i,e⟩ := full w
    fin_cases i
    exacts [⟨0,e⟩,⟨1,e⟩,⟨2,e⟩,⟨3,e⟩,⟨2,l.trans e⟩,⟨3,m.trans e⟩]
  have inj := (Fintype.bijective_iff_surjective_and_card f).mpr ⟨sur,by decide⟩
  have d (i j : Fin 4) (ne : i ≠ j) := inj.injective.ne ne
  exact ⟨d 0 1 (by decide),d 0 2 (by decide),d 0 3 (by decide),
    d 1 2 (by decide),d 1 3 (by decide),d 2 3 (by decide)⟩

omit [G.LocallyFinite] in
theorem lone {s : Fin 5 → Ink} (full : Moment.Full s)
    (i j k t : Fin 5) (d : s i ≠ s j) (e : s i ≠ s k) (f : s k = s t)
    (u : Fin 5) (all : ∀ l, l = i ∨ l = j ∨ l = k ∨ l = t ∨ l = u) :
    ∀ l, s l = s i → l = i := by
  let r : Fin 4 → Ink := ![s i,s j,s k,s u]
  have sur : Function.Surjective r := by
    intro w
    obtain ⟨l,h⟩ := full w
    rcases all l with rfl|rfl|rfl|rfl|rfl
    exacts [⟨0,h⟩,⟨1,h⟩,⟨2,h⟩,⟨2,f.trans h⟩,⟨3,h⟩]
  have inj := (Fintype.bijective_iff_surjective_and_card r).mpr ⟨sur,by decide⟩
  have g : s i ≠ s u := inj.injective.ne (show (0 : Fin 4) ≠ 3 by decide)
  intro l h
  rcases all l with rfl|rfl|rfl|rfl|rfl
  exacts [rfl,(d h.symm).elim,(e h.symm).elim,(e (h.symm.trans f.symm)).elim,(g h.symm).elim]


end
end FourColor.Augment.Local.Port.Vertex.Tally.Blink
