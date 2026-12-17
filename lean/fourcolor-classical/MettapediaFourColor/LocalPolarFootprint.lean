import MettapediaFourColor.LocalPolarMarch

/-! From changes of port choices to small matching moves -/
namespace FourColor.Augment.Local.Polar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
variable {n : ℕ}

section
variable {X : Type} {G M N : SimpleGraph X} {p q : X → F2}

theorem changed_size [Fintype X] {A : Finset X} (s : State G M p)
    (h : ∀ ⦃x y⦄, M.Adj x y → ¬N.Adj x y → x ∈ A) :
    2 * size (M \ N) ≤ A.card := by
  classical
  have t : PairingChange G (M \ N) :=
    ⟨sdiff_le.trans s.sub,fun _ _ _ a b => s.unique a.1 b.1⟩
  have k := count t
  have u : Aᶜ ⊆ Finset.univ.filter (Free (M \ N)) := by
    intro x e
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ z =>
      (Finset.mem_compl.mp e) (h z.1 z.2)⟩
  have d := Finset.card_le_card u
  rw [Finset.card_compl] at d
  unfold rank at k
  omega

def Localized (G : SimpleGraph X) (k r : ℕ) : Region X := fun E =>
  Width k E ∧ Radius G r E

attribute [local instance] Classical.propDecidable

private def used [Fintype X] (H : SimpleGraph X) := H.edgeFinset

theorem zone [Finite X] {A : Finset X} {k r : ℕ} {a b : Actual G} {w : X}
    (h : ∀ ⦃x y⦄, Change a.val.1 b.val.1 x y → x ∈ A) (f : A.card ≤ 2 * k + 1)
    (t : ∀ x ∈ A, G.dist w x ≤ r) : Leg (Localized G (2 * k) r) a b := by
  classical
  let _ := Fintype.ofFinite X
  let M := a.val.1
  let N := b.val.1
  let E := used (M \ N) ∪ used (N \ M)
  have d : E.card ≤ 2 * k := by
    have e := changed_size (N := N) (A := A) a.property (fun _ _ u v => h (.inl ⟨u,v⟩))
    have z := changed_size (N := M) (A := A) b.property (fun _ _ u v => h (.inr ⟨u,v⟩))
    refine (Finset.card_union_le _ _).trans ?_
    change size (M \ N) + size (N \ M) ≤ _
    change 2 * size (M \ N) ≤ _ at e
    change 2 * size (N \ M) ≤ _ at z
    omega
  have e (x y) : s(x,y) ∈ E ↔ Change a.val.1 b.val.1 x y := by
    simp only [E,used,M,N,Finset.mem_union,mem_edgeFinset,Change]
    rfl
  exact ⟨E,⟨d,w,fun x y u =>
    ⟨t x (h ((e x y).mp u)),t y (h ((e y x).mp (by rwa [Sym2.eq_swap])))⟩⟩,fun x y => (e x y).mpr⟩

end

theorem different_tag {p q : V n → Option T} {s t : V n → F2}
    (u : Accept p s) (v : Accept q t) {x y : V n}
    (h : Change u.net v.net x y) : p x ≠ q x := by
  intro e
  rcases h with ⟨⟨j,f,rfl⟩,d⟩|⟨⟨j,f,rfl⟩,d⟩
  · exact d ((v.uses x j).mpr (e ▸ f))
  exact d ((u.uses x j).mpr (e.symm ▸ f))

end
end FourColor.Augment.Local.Polar
