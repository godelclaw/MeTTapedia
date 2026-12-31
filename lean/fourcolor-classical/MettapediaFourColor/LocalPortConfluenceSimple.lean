import MettapediaFourColor.LocalPortConfluenceTrace

/-!
# Distinctness of the ten exposed vertices

A repeated site would identify two neighbours on one rotation,
draw a chord of a rotation, or close a chordless four-cycle.
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling.Confluence
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment Pricing
open PlanarCuts.Measure PlanarCuts.Measure.Decagon
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast

variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {z : Fin 10 → W} {f : Fin 5 → W} {v u : W}

attribute [local instance] widths decEdge

abbrev onStar (i : Fin 5) (s : S) := s = .inr i ∨ ∃ j, slot i j = s

theorem Rows.local_unique (r : Rows R z f) {i : Fin 5} {s t : S}
    (a : onStar i s) (b : onStar i t) (eq : paste z f s = paste z f t) : s = t := by
  rcases a with rfl|⟨j,rfl⟩ <;> rcases b with rfl|⟨k,rfl⟩
  · rfl
  · exact ((r.row i).spoke k).ne eq |>.elim
  · exact ((r.row i).spoke j).symm.ne eq |>.elim
  · exact congrArg (slot i) ((r.row i).dist eq)

abbrev hidden (i : Fin 5) (s : S) :=
  (i = 0 ∧ s ∈ ([.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6] : List S)) ∨
  (i = 2 ∧ s = .inl 0) ∨ (i = 3 ∧ s = .inl 2) ∨ (i = 4 ∧ s = .inl 4)

abbrev farPair (s t : S) :=
  hidden 0 s ∧ ∃ i j : Fin 7, i + 1 ≠ j ∧ j + 1 ≠ i ∧ i ≠ j ∧
    patch.edge (crown id i) s ∧ patch.edge (crown id j) t

abbrev separate (s t : S) :=
  (∃ i : Fin 5, hidden i s ∧ ∃ j, slot i j = t) ∨ farPair s t

theorem site_pairs (s t : S) :
    (∃ i, onStar i s ∧ onStar i t) ∨ separate s t ∨ separate t s := by
  decide +revert +kernel

variable [G.LocallyFinite] (r : Rows R z f) (geo : WheelGeometricDomain.Data R)
include r geo

theorem Rows.invisible {i : Fin 5} {s : S} (off : hidden i s) :
    ¬G.Adj (f i) (paste z f s) := by
  rcases off with ⟨rfl,m⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    exacts [r.x.no_chord geo 0 2 (by decide) (by decide),
      r.x.no_chord geo 0 3 (by decide) (by decide),
      r.y.no_chord geo 0 3 (by decide) (by decide),
      r.y.no_chord geo 0 4 (by decide) (by decide),
      r.mid2.no_chord geo 0 3 (by decide) (by decide),
      r.zed.no_chord geo 0 2 (by decide) (by decide),
      r.zed.no_chord geo 0 3 (by decide) (by decide)]
  · exact r.x.no_chord geo 4 2 (by decide) (by decide)
  · exact r.y.no_chord geo 5 3 (by decide) (by decide)
  · exact r.mid2.no_chord geo 5 3 (by decide) (by decide)

theorem Rows.ends_ne {s t : S} (far : farPair s t) : paste z f s ≠ paste z f t := by
  rintro eq
  obtain ⟨hide,i,j,p,q,ne,a,b⟩ := far
  have off := r.invisible geo hide
  have spoke (l : Fin 7) : paste z f (crown id l) = crown (paste z f) l := by
    fin_cases l <;> rfl
  have left := r.link a
  have right := r.link b
  rw [spoke] at left
  rw [spoke,←eq] at right
  have apart : f 0 ≠ paste z f s := by
    intro e
    have common : ∀ a : S, hidden 0 a → ∃ k, onStar k (.inr 0) ∧ onStar k a := by
      decide +kernel
    obtain ⟨k,c,d⟩ := common s hide
    have eqs := r.local_unique c d e
    subst s
    exact (by decide : ¬ hidden 0 (.inr 0)) hide
  exact (geo.four_cycle_chord _ _ _ _ (r.hub.spoke i) left right.symm (r.hub.spoke j).symm
    apart (fun e => ne (r.hub.dist e))).elim off (r.hub.no_chord geo i j p q)

theorem Rows.injective : Function.Injective (paste z f) := by
  have no {s t : S} (sep : separate s t) : paste z f s ≠ paste z f t := by
    rcases sep with ⟨i,h,j,rfl⟩|far
    · intro e
      apply r.invisible geo h
      rw [e]
      exact (r.row i).spoke j
    · exact r.ends_ne geo far
  intro s t e
  rcases site_pairs s t with ⟨i,a,b⟩|d|d
  · exact r.local_unique a b e
  · exact (no d e).elim
  · exact (no d e.symm).elim

end FourColor.Augment.Local.Port.Dual.Rolling.Confluence
