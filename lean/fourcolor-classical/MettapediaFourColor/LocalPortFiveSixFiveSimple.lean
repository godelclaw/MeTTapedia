import MettapediaFourColor.LocalPortFiveSixFiveTrace

/-!
# Why the nine exposed vertices are distinct

Two sites on one closed star are distinct by the rotation.
The first five boundary sites cannot see the hub. Sites zero
and four also cannot see Y. The sole remaining pair, zero
and four, would close a chordless four-cycle through X and Z.
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling.FiveSixFive
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment Pricing
open PlanarCuts.Measure PlanarCuts.Measure.Nine
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast

variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {z : Fin 9 → W} {f : Fin 4 → W} {v u : W}

attribute [local instance] widths decEdge

abbrev onStar (i : Fin 4) (s : S) := s = .inr i ∨ ∃ j, slot i j = s

theorem Rows.local_unique (r : Rows R z f) {i : Fin 4} {s t : S}
    (a : onStar i s) (b : onStar i t) (eq : paste z f s = paste z f t) : s = t := by
  rcases a with rfl|⟨j,rfl⟩ <;> rcases b with rfl|⟨k,rfl⟩
  · rfl
  · exact ((r.row i).spoke k).ne eq |>.elim
  · exact ((r.row i).spoke j).symm.ne eq |>.elim
  · exact congrArg (slot i) ((r.row i).dist eq)

abbrev hidden (i : Fin 4) (s : S) :=
  (i = 0 ∧ s ∈ ([.inl 0,.inl 1,.inl 2,.inl 3,.inl 4] : List S)) ∨
  (i = 2 ∧ (s = .inl 0 ∨ s = .inl 4))

abbrev separate (s t : S) :=
  (∃ i : Fin 4, hidden i s ∧ ∃ j, slot i j = t) ∨ (s = .inl 0 ∧ t = .inl 4)

theorem site_pairs (s t : S) :
    (∃ i, onStar i s ∧ onStar i t) ∨ separate s t ∨ separate t s := by
  decide +revert +kernel

variable [G.LocallyFinite] (r : Rows R z f) (geo : WheelGeometricDomain.Data R)
include r geo

theorem Rows.invisible {i : Fin 4} {s : S} (off : hidden i s) :
    ¬G.Adj (f i) (paste z f s) := by
  rcases off with ⟨rfl,m⟩|⟨rfl,rfl|rfl⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl
    exacts [r.x.no_chord geo 0 2 (by decide) (by decide),
      r.x.no_chord geo 0 3 (by decide) (by decide),
      r.y.no_chord geo 0 3 (by decide) (by decide),
      r.zed.no_chord geo 0 2 (by decide) (by decide),
      r.zed.no_chord geo 0 3 (by decide) (by decide)]
  · exact r.x.no_chord geo 4 2 (by decide) (by decide)
  · exact r.zed.no_chord geo 1 3 (by decide) (by decide)

theorem Rows.ends_ne : z 0 ≠ z 4 := by
  intro eq
  have far : ¬G.Adj (f 0) (z 0) := r.x.no_chord geo 0 2 (by decide) (by decide)
  have miss : ¬G.Adj (f 1) (f 3) := r.hub.no_chord geo 0 2 (by decide) (by decide)
  have across : G.Adj (f 3) (z 0) := eq.symm ▸ (show G.Adj (f 3) (z 4) from r.zed.spoke 3)
  exact (geo.four_cycle_chord (f 0) (f 1) (z 0) (f 3)
    (r.hub.spoke 0) (r.x.spoke 2) across.symm (r.hub.spoke 2).symm
    (fun e => (by decide : (0 : Fin 5) ≠ 2) (r.x.dist e))
    (fun e => (by decide : (0 : Fin 7) ≠ 2) (r.hub.dist e))).elim far miss

theorem Rows.injective : Function.Injective (paste z f) := by
  have no {s t : S} (sep : separate s t) : paste z f s ≠ paste z f t := by
    rcases sep with ⟨i,h,j,rfl⟩|⟨rfl,rfl⟩
    · intro e
      apply r.invisible geo h
      rw [e]
      exact (r.row i).spoke j
    · exact r.ends_ne geo
  intro s t e
  rcases site_pairs s t with ⟨i,a,b⟩|d|d
  · exact r.local_unique a b e
  · exact (no d e).elim
  · exact (no d e.symm).elim

end FourColor.Augment.Local.Port.Dual.Rolling.FiveSixFive
