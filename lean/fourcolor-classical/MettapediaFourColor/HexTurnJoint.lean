import MettapediaFourColor.HexTurnDualMove
import MettapediaFourColor.HexTurnReconcile

/-!
# Jointly prescribed bits on the two opposite edges
-/
namespace FourColor.HexTurn.Net
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {I A B : Type} {a : I → Fin 3 → A} {b : I → Fin 3 → B}

theorem gap_choice (x : Fin 3 → F2) (want : F2)
    (v : ∃ t, gap x t = 1) : ∃ t, gap x t = want := by
  rcases (by decide : ∀ t : F2, t = 0 ∨ t = 1) want with rfl|rfl
  · exact (by decide +kernel : ∀ u : Fin 3 → F2, ∃ t, gap u t = 0) x
  exact v

variable [Fintype I] [Fintype A] [Fintype B]

/-- On each hexagon we may choose in advance the requested difference
on each side independently. The indices must then agree. There are no
edges internal to either palette, so the exchange problem has empty
within-palette graphs. -/
theorem Sheet.joint (s : Sheet a b) (paired : Paired a b)
    (da : ∀ i, Function.Injective (a i)) (db : ∀ i, Function.Injective (b i))
    (p q : I → F2) :
    ∃ (x : A → F2) (y : B → F2) (k : I → Fin 3),
      ∀ i, eval a x i (k i) = p i ∧ eval b y i (k i) = q i := by
  let G := (⊥ : SimpleGraph (A ⊕ B))
  let D := fun _ : A ⊕ B => False
  let col := fun t : A ⊕ B => Sum.elim (fun _ => (0 : F2)) (fun _ => (1 : F2)) t
  let M := fun (_ : I) (_ : Fin 3) => True
  let L := fun i => Sum.inl (β := B) ∘ a i
  let R := fun i => Sum.inr (α := A) ∘ b i
  have quiet (f) : Quiet G D col f := fun _ _ _ _ h => False.elim h
  have clean (f c) : Clean G D col c f := fun _ _ _ _ h => False.elim h
  have change : Exchange G D col L R M := by
    intro k _ i t _ ne
    rcases s.edit k i with ⟨x,h,g⟩|⟨y,h,g⟩
    · exact .inl ⟨Sum.elim x (fun _ => 0),quiet _,h,g⟩
    exact .inr ⟨Sum.elim (fun _ => 0) y,quiet _,h t ne,fun j _ => g j⟩
  obtain ⟨x,hx⟩ := s.shade (reflect paired) da
  obtain ⟨y,hy⟩ := s.reverse.shade paired db
  choose r hr using fun i => gap_choice (x ∘ a i) (p i) (hx i)
  choose t ht using fun i => gap_choice (y ∘ b i) (q i) (hy i)
  have f : Plan G D col 0 L M (fun i _ => p i) r :=
    ⟨Sum.elim x (fun _ => 0),clean _ _,fun i => ⟨trivial,hr i⟩⟩
  have g : Plan G D col 1 R M (fun i _ => q i) t :=
    ⟨Sum.elim (fun _ => 0) y,clean _ _,fun i => ⟨trivial,ht i⟩⟩
  obtain ⟨k,⟨u,_,l⟩,v,_,r'⟩ := change.reconcile f g
  exact ⟨u ∘ Sum.inl,v ∘ Sum.inr,k,fun i => ⟨(l i).2,(r' i).2⟩⟩

end
end FourColor.HexTurn.Net
