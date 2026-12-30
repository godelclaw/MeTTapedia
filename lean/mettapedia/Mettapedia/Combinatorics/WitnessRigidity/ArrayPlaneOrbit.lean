import Mettapedia.Combinatorics.WitnessRigidity.ArrayPlaneLimit

/-!
# Sampling a translation invariant family up to one additional orbit
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayPlane
open Finset Nibble Real
open scoped Classical

noncomputable section

variable {V E X Y : Type} {H : E → Finset V} {v u : V} {e f : E}
variable {S L U : Finset V} {A B R : Finset E} {k t j n l : ℕ}
variable {D δ ρ h a b x y ε p z η : ℝ} {μ : X → ℝ} {F : X → Finset V}

variable {d s m q w u' : ℕ} {α β γ : ℝ}


variable {G A I : Type} [Fintype G] [Fintype A] [AddGroup G]
variable {P : Finset A} {f : G → A → A}

def Stable (f : G → A → A) (P : Finset A) :=
  ∀ t, ∀ a ∈ P, f t a ∈ P

theorem portion (f : G → A → A) (hh : ∀ t u a, f t (f u a) = f (t+u) a)
    (hz : ∀ a, f 0 a = a) (hn : n ≤ Fintype.card A) :
    ∃ P : Finset A, Stable f P ∧ n ≤ P.card ∧ P.card ≤ n+Fintype.card G := by
  let T := univ.filter (fun P : Finset A => Stable f P ∧ n ≤ P.card)
  have he : T.Nonempty := by
    refine ⟨univ,mem_filter.mpr ⟨mem_univ _,fun _ _ _ => mem_univ _,?_⟩⟩
    rwa [card_univ]
  obtain ⟨P,hP,hmin⟩ := exists_min_image T Finset.card he
  obtain ⟨hs,hc⟩ := (mem_filter.mp hP).2
  refine ⟨P,hs,hc,?_⟩
  rcases P.eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨a,ha⟩ := h
  let O := univ.image (fun t => f t a)
  have hu : Stable f (P \ O) := by
    intro t b hb
    obtain ⟨hb,hb'⟩ := mem_sdiff.mp hb
    refine mem_sdiff.mpr ⟨hs t b hb,fun h => hb' ?_⟩
    obtain ⟨u,_,hu⟩ := mem_image.mp h
    refine mem_image.mpr ⟨-t+u,mem_univ _,?_⟩
    rw [← hh,hu,hh,neg_add_cancel,hz]
  have hl : (P \ O).card < n := by
    by_contra! h
    have hh := hmin _ (mem_filter.mpr ⟨mem_univ _,hu,h⟩)
    have he : a ∈ O := mem_image.mpr ⟨0,mem_univ _,hz _⟩
    exact (card_lt_card (show P \ O ⊂ P from
      ⟨sdiff_subset,fun h' => (mem_sdiff.mp (h' ha)).2 he⟩)).not_ge hh
  exact card_le_card_sdiff_add_card.trans
    (Nat.add_le_add hl.le (card_image_le.trans_eq card_univ))

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayPlane
