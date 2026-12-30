import MettapediaFourColor.LocalPortSpinGuard

/-!
# Any number of changes touching exactly one rim site leaves the hole blocked
-/
namespace FourColor.Augment.Local.Port.Vertex.Spin
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Cube Loom

variable {n : ℕ} {H : SimpleGraph (Point n)}

theorem isolated_next : ∀ i, ∃ k : Fin 5, face i (lip k) ≠ nextFace i (lip k) ∧
    ∀ j, face i (lip j) ≠ nextFace i (lip j) → j = k := by decide +kernel

theorem isolated_prior : ∀ i, ∃ k : Fin 5, face i (lip k) ≠ oldFace i (lip k) ∧
    ∀ j, face i (lip j) ≠ oldFace i (lip j) → j = k := by decide +kernel

theorem circuit (h : Bounds H) (i : Fin 4) :
    Solitary H Rim (before i) (after i) ∧ Solitary H Rim (before i) (prior i) ∧
      (after i : Point n → Ink) ≠ prior i ∧
      ∀ p, Solitary H Rim (before i) p → p = after i ∨ p = prior i := by
  refine ⟨⟨single h i,?_⟩,⟨return_step h i,?_⟩,?_,
    fun _ e => (guarded h i).only (single h i) (return_step h i) e⟩
  · obtain ⟨k,t,b⟩ := isolated_next i
    refine ⟨_,⟨⟨k,rfl⟩,t⟩,?_⟩
    rintro _ ⟨⟨j,rfl⟩,d⟩
    rw [b j d]
  · obtain ⟨k,t,b⟩ := isolated_prior i
    refine ⟨_,⟨⟨k,rfl⟩,by rw [prior_foot]; exact t⟩,?_⟩
    rintro _ ⟨⟨j,rfl⟩,d⟩
    rw [prior_foot] at d
    rw [b j d]
  · have u : ∀ j, nextFace j (rowAt j 0) ≠ oldFace j (rowAt j 0) := by decide +kernel
    intro a
    have d := congrFun a (foot (rowAt i 0))
    rw [prior_foot] at d
    exact u _ d

theorem inside (h : Bounds H) (i : Fin 4) {p : Point n → Ink}
    (e : Solitary H Rim (before i) p) : Zone before p := by
  rcases (circuit h i).2.2.2 p e with rfl|rfl
  · by_cases s : i = 3
    · rw [s,next_zero]
      exact .left (.row 0)
    · unfold after nextFace nextSegment
      rw [ite_eq_right s,ite_eq_right s]
      exact .row _
  · unfold prior
    split
    · exact .right (.row _)
    · exact .row _

theorem locked (h : Bounds H) {p : Point n → Ink}
    (l : ReflTransGen (Solitary H Rim) (before 0) p) : Full Rim p := by
  apply Zone.full (r := before) complete
  induction l with
  | refl => exact .row _
  | tail _ e ih => exact Zone.stay h ih (fun b i => inside b i) e

def source (n : ℕ) : SimpleGraph (Point n) where
  Adj x y := (net n chosen).Adj x y ∨
    (x = foot 0 ∧ Rim y) ∨ (y = foot 0 ∧ Rim x)
  symm := ⟨by
    rintro _ _ (h|h)
    · exact .inl h.symm
    · exact .inr h.symm⟩
  loopless := ⟨by
    rintro _ (h|⟨rfl,i,e⟩|⟨rfl,i,e⟩)
    · exact h.ne rfl
    all_goals
      have d : ∀ i, lip i ≠ 0 := by decide +kernel
      exact d i (Sum.inl.inj (Option.some.inj e))⟩

theorem no_finish {p q : Point n → Ink}
    (l : ReflTransGen (Solitary (net n chosen) Rim) (before 0) p)
    (keep : ∀ i, Rim i → p i = q i) : ¬Vertex.Proper (source n) q := by
  obtain ⟨i,a,b⟩ := locked limits l (q (foot 0))
  exact fun ok => ok (show (source n).Adj i (foot 0) from .inr (.inr ⟨rfl,a⟩))
    ((keep i a).symm.trans b)

end
end FourColor.Augment.Local.Port.Vertex.Spin
