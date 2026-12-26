import MettapediaFourColor.LocalPortBendTriples

/-!
# Three distinct paths to a change of layer

Every path between distinct terminals in the first partition must
leave the common graph. If only one vertex can be the first exit,
three distinct neighbours of that vertex are needed. When there
are only three, the paths account for each neighbour exactly once.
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


abbrev Common (H : SimpleGraph W) (b c : W → F2) := graph H b ⊓ graph H c

theorem assign {n : ℕ} (both : Span H b r) (split : Apart H c r)
    (tag : ∀ i, b (r i) = b x ∧ c (r i) = b x)
    (stable : ∀ i, b i = b x → i ≠ x → c i = b x)
    (v : Fin n → W) (cover : ∀ i, H.Adj x i → b i = b x → ∃ j, v j = i) :
    ∃ f : Fin 3 → Fin n, Function.Injective f ∧
      ∀ i, (Common H b c).Reachable (r i) (v (f i)) := by
  have arm (i : Fin 3) : ∃ j, (Common H b c).Reachable (r i) (v j) := by
    have step {u} (path : (graph H b).Reachable (r i) u) :
        (Common H b c).Reachable (r i) u ∨
          ∃ j, (Common H b c).Reachable (r i) (v j) := by
      rw [reachable_iff_reflTransGen] at path
      induction path with
      | refl => exact .inl .rfl
      | @tail j l _ e ih =>
        rcases ih with hit | done
        · have bj := (mono (hit.mono (show Common H b c ≤ graph H b from
              inf_le_left))).symm.trans (tag i).1
          have cj := (mono (hit.mono (show Common H b c ≤ graph H c from
              inf_le_right))).symm.trans (tag i).2
          by_cases h : l = x
          · obtain ⟨k,eq⟩ := cover j (h ▸ e.1.symm) bj
            exact .inr ⟨k,eq.symm ▸ hit⟩
          exact .inl (hit.trans (Adj.reachable
            ⟨e,e.1,cj.trans (stable l (e.2.symm.trans bj) h).symm⟩))
        exact .inr done
    obtain hit | done := step (both i (i + 1))
    · exact ((show ∀ i : Fin 3, i ≠ i + 1 by decide) i
        (split _ _ (hit.mono inf_le_right))).elim
    exact done
  choose f track using arm
  refine ⟨f,fun i j e => split _ _ ?_,track⟩
  have hi := track i
  rw [e] at hi
  exact (hi.trans (track j).symm).mono inf_le_right

structure Arms (H : SimpleGraph W) (b c : W → F2) (r v : Fin 3 → W) : Prop where
  route : ∀ j, ∃ i, (Common H b c).Reachable (r i) (v j)
  separate : Apart H c v

theorem arms (both : Span H b r) (split : Apart H c r)
    (tag : ∀ i, b (r i) = b x ∧ c (r i) = b x)
    (stable : ∀ i, b i = b x → i ≠ x → c i = b x)
    (v : Fin 3 → W) (cover : ∀ i, H.Adj x i → b i = b x → ∃ j, v j = i) :
    Arms H b c r v := by
  obtain ⟨f,inj,track⟩ := assign both split tag stable v cover
  have onto := Finite.surjective_of_injective inj
  constructor
  · intro j
    obtain ⟨i,rfl⟩ := onto j
    exact ⟨i,track i⟩
  intro i j path
  obtain ⟨u,rfl⟩ := onto i
  obtain ⟨v,rfl⟩ := onto j
  exact congrArg f (split _ _ (((track u).mono inf_le_right).trans
    (path.trans ((track v).mono inf_le_right).symm)))


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Bend
