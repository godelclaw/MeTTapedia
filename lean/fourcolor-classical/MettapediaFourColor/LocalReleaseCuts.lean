import MettapediaFourColor.LocalPairBridge

/-!
# Separating cuts count necessary releases

Let the editable graph consist of free edits outside B together with
overlaps of B and M. Each barrier separating the exposed pair that cannot
be crossed by a free edit must use an overlap. Distinct barriers give a
lower bound when no overlap can cross two of them.
-/

namespace FourColor.Augment.Local.Route
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G M B A K : SimpleGraph V} {p : V → F2} {x y : V}

theorem release_path [Finite V] (s : State G M p) (k : Full (G \ B) K) (f : fixes A M K)
    (ne : x ≠ y) (ends : ∀ i, Free M i ↔ i = x ∨ i = y) :
    ((A \ B) ⊔ (M ⊓ B)).Reachable x y := by
  let _ := Fintype.ofFinite V
  have v : Full G K := ⟨⟨k.sub.trans sdiff_le,k.unique⟩,k.hit⟩
  have region : fixes ((A \ B) ⊔ (M ⊓ B)) M K := by
    intro i j outside
    refine ⟨fun e => (f (fun a => outside (.inl ⟨a,(k.sub e).2⟩))).mp e,?_⟩
    intro e
    have off : ¬B.Adj i j := fun b => outside (.inr ⟨e,b⟩)
    exact (f (fun a => outside (.inl ⟨a,off⟩))).mpr e
  have h := (difference ⟨s.sub,s.unique⟩ v region).even
  rwa [need_pair ne ends,even_pair] at h

theorem crosses_release [Finite V] (s : State G M p) (k : Full (G \ B) K) (f : fixes A M K)
    (ne : x ≠ y) (ends : ∀ i, Free M i ↔ i = x ∨ i = y)
    (S : V → Prop) (closed : stays (A \ B) S) (start : S x) (stop : ¬S y) :
    ∃ i j, S i ∧ ¬S j ∧ M.Adj i j ∧ B.Adj i j := by
  by_contra absent
  have h : stays ((A \ B) ⊔ (M ⊓ B)) S := by
    rintro i j hi (e|e)
    · exact closed hi e
    exact Classical.byContradiction fun hj => absent ⟨i,j,hi,hj,e⟩
  exact stop (h.walk start (release_path s k f ne ends))

theorem release_lower [Fintype V] (s : State G M p) (k : Full (G \ B) K) (f : fixes A M K)
    (ne : x ≠ y) (ends : ∀ i, Free M i ↔ i = x ∨ i = y)
    {I : Type} [Fintype I] (S : I → V → Prop)
    (closed : ∀ a, stays (A \ B) (S a)) (start : ∀ a, S a x) (stop : ∀ a, ¬S a y)
    (separate : ∀ a b i j, M.Adj i j → B.Adj i j → S a i → ¬S a j →
      (S b i ∧ ¬S b j ∨ S b j ∧ ¬S b i) → a = b) :
    Fintype.card I ≤ (M ⊓ B).edgeFinset.card := by
  choose i j h t m b using fun a => crosses_release s k f ne ends (S a)
    (closed a) (start a) (stop a)
  let pick : I → Sym2 V := fun a => s(i a, j a)
  have inject : Function.Injective pick := by
    intro u v e
    apply separate u v (i u) (j u) (m u) (b u) (h u) (t u)
    rcases Sym2.eq_iff.mp e with ⟨r,l⟩|⟨r,l⟩
    · exact .inl (by rw [r,l]; exact ⟨h v,t v⟩)
    exact .inr (by rw [r,l]; exact ⟨h v,t v⟩)
  have sub : Finset.univ.image pick ⊆ (M ⊓ B).edgeFinset := by
    intro z e
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp e
    exact mem_edgeFinset.mpr ⟨m a,b a⟩
  simpa only [Finset.card_image_of_injective _ inject,Finset.card_univ] using
    Finset.card_le_card sub

end
end FourColor.Augment.Local.Route
