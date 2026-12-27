import MettapediaFourColor.StraightLift

/-!
# A fixed colour split gains nothing from releasing the pairs
-/
namespace FourColor.Augment.Local.Straight
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open SimpleGraphDartRotation
open FourColor.Augment.Local.Port
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} {G : SimpleGraph V} {n : ℕ}

namespace Strip
variable (s : Strip G 1)

/-- The witness on the smaller map can change once, before the
two original vertices are put back. -/
def Once (q : s.Label → Ink) :=
  ∃ r, (r = q ∨ Vertex.Step s.quotient q r) ∧ s.FixedOutside r

variable {s} (t : s.Seat) {q : s.Label → Ink} {f g : V → Ink}

theorem agrees (h : ∀ i, s.Off i → f i = g i) (fit : (s.window t).Fill f) :
    (s.window t).Fill g := by
  obtain ⟨a,y,p⟩ := fit
  refine ⟨a,y,?_⟩
  have u := s.side 0 (Nat.zero_le _)
  have v := s.side 1 le_rfl
  simp only [Window.Fit,window,h _ u.1,h _ u.2,h _ v.1,h _ v.2,
    h _ s.back_off.1,h _ s.back_off.2.1,h _ s.back_off.2.2] at p ⊢
  exact p

theorem fixed_iff (ok : Vertex.Proper s.quotient q) :
    s.FixedOutside q ↔ (s.window t).Fill (q ∘ s.label) := by
  constructor
  · rintro ⟨g,e⟩
    exact agrees t (f := g) e ⟨_,_,fit_of_complete t g⟩
  exact recover t (exposed t (s.read q ok)).1

theorem compress (ok : Vertex.Proper s.quotient q)
    (live : (s.window t).Quick (q ∘ s.label)) : s.Once q := by
  rcases live with f | ⟨d,nz,r,clear,f⟩
  · exact ⟨_,.inl rfl,(fixed_iff t ok).mpr f⟩
  by_cases off : s.Off r
  · refine ⟨_,.inr ⟨d,nz,s.label r,rfl⟩,(fixed_iff t (Vertex.flip_proper ok)).mpr ?_⟩
    rwa [flip_lifts t clear off]
  refine ⟨_,.inl rfl,(fixed_iff t ok).mpr (agrees t ?_ f)⟩
  intro i oi
  have no : ¬ (Vertex.chains s.opened (q ∘ s.label) d).Reachable r i := by
    intro reach
    rw [reachable_iff_reflTransGen] at reach
    have eq {j} (p : Relation.ReflTransGen
        (Vertex.chains s.opened (q ∘ s.label) d).Adj r j) : r = j := by
      induction p with
      | refl => rfl
      | tail _ e ih => exact (off (ih.symm ▸ e.1.2.1)).elim
    exact off ((eq reach).symm ▸ oi)
  simp [Vertex.flip,no]

theorem once_iff (ok : Vertex.Proper s.quotient q) :
    s.Once q ↔ (s.window t).Rescue (q ∘ s.label) := by
  have h := exposed t (s.read q ok)
  rw [← Window.quick_iff h.1 h.2]
  refine ⟨?_,compress t ok⟩
  rintro ⟨r,rfl|⟨d,nz,x,rfl⟩,f⟩
  · exact .inl ((fixed_iff t ok).mp f)
  refine Window.quick_of_within h.1 h.2 (exposed t (s.read _ (Vertex.flip_proper ok))).1
    ?_ nz ((fixed_iff t (Vertex.flip_proper ok)).mp f)
  intro v
  simp only [Vertex.flip,Function.comp_apply]
  split <;> simp

end Strip

end
end FourColor.Augment.Local.Straight
