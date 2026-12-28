import Mettapedia.Combinatorics.WitnessRigidity.SkipHostsConflict

/-!
# A fixed number of induced matchings covers all arcs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipHosts
open Finset CrossMass CrossRead SkipLaw SkipTrace SkipEdge SkipMask SkipSparse SkipLoad SkipProgram
open scoped Classical

variable {V A : Type*}

noncomputable section


variable [Fintype A] {G : A → A → Prop} {k : ℕ} {p q : A × A} {i j : A}

abbrev Dye := Fin 40401

def Separates (G : A → A → Prop) (S : Finset (A × A)) (f : A × A → Dye) :=
  ∀ p ∈ S, ∀ q ∈ S, Conflict G p q → f p = f q → p = q

theorem paint (hg : Sparse G k) (S : Finset (A × A)) (hs : S ⊆ arcs G) :
    ∃ f, Separates G S f := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp [Separates]⟩
  | @insert p S hp ih =>
    have hu := (subset_insert p S).trans hs
    obtain ⟨f,hf⟩ := ih hu
    have hh : ((touches G (closed G p)).image f).card < (univ : Finset Dye).card := by
      exact lt_of_le_of_lt (card_image_le.trans (neighborhood hg p)) (by simp [Dye])
    obtain ⟨d,_,hd⟩ := exists_mem_notMem_of_card_lt_card hh
    let g (q : A × A) := if q = p then d else f q
    have he (q : A × A) (hq : q ∈ S) : g q = f q := ite_eq_right (show q ≠ p from fun h => hp (h ▸ hq))
    have hn (q : A × A) (hq : q ∈ S) (hc : Conflict G p q) : g p ≠ g q := by
      rw [he q hq,show g p = d by simp [g]]
      intro h
      exact hd (mem_image.mpr ⟨q,near hc (hu hq),h.symm⟩)
    refine ⟨g,?_⟩
    intro u hs₁ v hs₂ hc he'
    rcases mem_insert.mp hs₁ with rfl|hu' <;> rcases mem_insert.mp hs₂ with rfl|hv
    · rfl
    · exact (hn _ hv hc he').elim
    · exact (hn _ hu' (hc.flip hg) he'.symm).elim
    · rw [he _ hu',he _ hv] at he'
      exact hf _ hu' _ hv hc he'

theorem palette_mem {B : Type*} {f : A × A → B} {c : B} (hp : p ∈ palette G f c) :
    p ∈ arcs G ∧ f p = c := mem_filter.mp hp

theorem matching {f : A × A → Dye} {side : A → Bool} (hd : Across G side)
    (hf : Separates G (arcs G) f) (c : Dye) : Induced G (palette G f c) := by
  have he {p q} (hp : p ∈ palette G f c) (hq : q ∈ palette G f c)
      (h : Conflict G p q) : p = q :=
    hf _ (palette_mem hp).1 _ (palette_mem hq).1 h
      ((palette_mem hp).2.trans (palette_mem hq).2.symm)
  refine ⟨fun _ hp => mem_arcs.mp (palette_mem hp).1,?_,?_,?_⟩
  · intro p hp hx
    exact hd _ _ (mem_arcs.mp (palette_mem hp).1) (congrArg side hx)
  · intro p hp q hq i hu hv
    exact he hp hq ⟨i,i,hu,hv,Or.inl rfl⟩
  · intro p hp q hq i j hu hv h
    exact he hp hq ⟨i,j,hu,hv,Or.inr h⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipHosts
