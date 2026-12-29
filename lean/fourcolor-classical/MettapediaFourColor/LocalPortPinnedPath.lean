import MettapediaFourColor.LocalPortCubeNative
import MettapediaFourColor.LocalPortDiameterCross

/-!
# Keep the two end vertices and vertices with two neighbours
-/
namespace FourColor.Augment.Local.Port.Vertex.Pinned
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W}

variable {K : SimpleGraph W} {s t x : W}

/-- Branches count distinct neighbours even for an infinite graph. -/
def Arms (K : SimpleGraph W) (x : W) :=
  ∃ i j, i ≠ j ∧ K.Adj x i ∧ K.Adj x j

def Keep (K : SimpleGraph W) (s t x : W) :=
  x = s ∨ x = t ∨ Arms K x

def trim (K : SimpleGraph W) (s t : W) : SimpleGraph W where
  Adj i j := K.Adj i j ∧ Keep K s t i ∧ Keep K s t j
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem sub (K : SimpleGraph W) (s t : W) : trim K s t ≤ K := fun _ _ h => h.1

theorem keeps (r : (trim K s t).Reachable s x) : Keep K s t x := by
  rw [reachable_iff_reflTransGen] at r
  cases r with
  | refl => exact .inl rfl
  | tail _ e => exact e.2.2

private theorem walk (r : K.Reachable s x) (t : W) :
    (trim K s t).Reachable s x ∨
      (¬Keep K s t x ∧ ∃ i, (trim K s t).Reachable s i ∧ K.Adj i x) := by
  rw [reachable_iff_reflTransGen] at r
  induction r with
  | refl => exact .inl .rfl
  | @tail y x _ e ih =>
    rcases ih with ok | ⟨no,j,path,a⟩
    · by_cases k : Keep K s t x
      · exact .inl (ok.trans (Adj.reachable (G := trim K s t) ⟨e,keeps ok,k⟩))
      exact .inr ⟨k,y,ok,e⟩
    have eq : j = x := by
      by_contra ne
      exact no (.inr (.inr ⟨j,x,ne,a.symm,e⟩))
    exact .inl (eq ▸ path)

theorem trimmed (r : K.Reachable s t) : (trim K s t).Reachable s t := by
  exact (walk r t).resolve_right (fun k => k.1 (.inr (.inl rfl)))

theorem has_arms (r : (trim K s t).Reachable s x) (i : x ≠ s) (j : x ≠ t) :
    Arms K x := ((keeps r).resolve_left i).resolve_left j

end
end FourColor.Augment.Local.Port.Vertex.Pinned
