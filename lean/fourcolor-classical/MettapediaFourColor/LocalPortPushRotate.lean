import MettapediaFourColor.LocalPortPush

/-!
# Directed palette moves and copying a different opening

For a single palette permutation, separation in the directed
graph suffices. For two openings each direction of propagation
is the reverse of the other. In particular, if no compatible
mixture exists then every alignment of the two palettes forces
all four paths between the two marked edges.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Push
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} {p q r : W → Ink} {x y u v : W}

theorem reverse_path (path : From G p q x y) : From G q p y x := by
  induction path with
  | refl => exact .refl
  | tail h a ih =>
    exact Relation.ReflTransGen.head ⟨a.1.symm,a.2.symm⟩ ih

theorem relabel (d : Defect G x y p) (σ : Ink ≃ Ink) : Defect G x y (σ ∘ p) :=
  ⟨congrArg σ d.1,fun _ _ e h => d.2 e (σ.injective h)⟩

theorem rotate (d : Defect G x y p) (σ : Ink ≃ Ink)
    (miss : ¬ From G p (σ ∘ p) x y) : Vertex.Proper G (patch G p (σ ∘ p) x) := by
  apply restore d
  intro i j e a b h
  rcases (relabel d σ).2 e h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact miss b
  exact miss a

theorem rotate_iff (d : Defect G x y p) (e : G.Adj x y) (σ : Ink ≃ Ink) :
    (∃ r, Vertex.Proper G r ∧ Mix p (σ ∘ p) r) ↔
      ¬ (From G p (σ ∘ p) x y ∧ From G p (σ ∘ p) y x) := by
  rw [copy_iff d e (relabel d σ) e]
  have a : From G p (σ ∘ p) x x := .refl
  have b : From G p (σ ∘ p) y y := .refl
  tauto

/-- A region containing one tip and closed under the proposed
colour requests certifies a repair without computing a search. -/
theorem inside {S : W → Prop} (start : S x)
    (closed : ∀ ⦃i j⦄, S i → G.Adj i j → q i = p j → S j)
    (h : From G p q x y) : S y := by
  induction h with
  | refl => exact start
  | tail _ a ih => exact closed ih a.1 a.2

theorem region (d : Defect G x y p) (σ : Ink ≃ Ink) {S : W → Prop}
    (start : S x) (stop : ¬ S y)
    (closed : ∀ ⦃i j⦄, S i → G.Adj i j → σ (p i) = p j → S j) :
    Vertex.Proper G (fun i => if S i then σ (p i) else p i) := by
  intro i j e
  dsimp only
  split_ifs with a b b
  · intro h
    rcases d.2 e (σ.injective h) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact stop b
    exact stop a
  · exact fun h => b (closed a e h)
  · exact fun h => a (closed b e.symm h.symm)
  intro h
  rcases d.2 e h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact a start
  exact b start

theorem rectangle (d : Defect G x y p) (e : G.Adj x y) (k : Defect G u v q)
    (f : G.Adj u v) (no : ¬ ∃ r, Vertex.Proper G r) (σ : Ink ≃ Ink) :
    (From G p (σ ∘ q) x u ∧ From G p (σ ∘ q) x v) ∧
    (From G p (σ ∘ q) y u ∧ From G p (σ ∘ q) y v) := by
  by_contra miss
  obtain ⟨r,h,_⟩ := (copy_iff d e (relabel k σ) f).mpr miss
  exact no ⟨r,h⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Push
