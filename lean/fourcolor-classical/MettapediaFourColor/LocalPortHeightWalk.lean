import MettapediaFourColor.LocalPortHeightArms

/-!
# A lower bound with arbitrary intermediate exchanges

The edited sets may be disconnected. Only the before and after
assignments at each step must satisfy the open-edge equations.
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {x y i j k l : V} {p q : Sym2 V → Ink} {a : Ink} {d : ℕ} {w : V → ℤ}

theorem Gauge.cost (g : Gauge G x y d w) (cubic : ∀ i, G.degree i = 3)
    (o : Opened G x y p) (u : Opened G x y q) (live : a ≠ 0)
    (s : Uniform G x y a p) (t : ¬ Uniform G x y a q) :
    d ≤ changes G p q := by
  have gap := ((o.zero _ _ o.edge).mpr rfl).trans ((u.zero _ _ o.edge).mpr rfl).symm
  have b := bound g a gap
  rw [at_ends cubic o u live (g.left.trans g.right.symm),g.left] at b
  have h := mul_le_mul_of_nonneg_left (drop cubic o u live s t) (Int.ofNat_nonneg d)
  omega

def Edit (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) (k : ℕ)
    (p q : Sym2 V → Ink) :=
  Opened G x y q ∧ changes G p q ≤ k

theorem Gauge.keep (g : Gauge G x y d w) (cubic : ∀ i, G.degree i = 3)
    (start : EqualArms G x y p a) {k : ℕ} (limit : k < d)
    (walk : Relation.ReflTransGen (Edit G x y k) p q) :
    Opened G x y q ∧ Uniform G x y a q := by
  induction walk with
  | refl => exact ⟨entry start.toSingle,uniform start⟩
  | tail _ step ih =>
    exact ⟨step.1,Classical.byContradiction fun t => limit.not_ge
      ((g.cost cubic ih.1 step.1 start.live ih.2 t).trans step.2)⟩

theorem Gauge.required (g : Gauge G x y d w) (cubic : ∀ i, G.degree i = 3)
    (start : EqualArms G x y p a) {k : ℕ}
    (walk : Relation.ReflTransGen (Edit G x y k) p q)
    (e : G.Adj x i) (f : G.Adj x j) (iy : i ≠ y) (jy : j ≠ y)
    (split : q s(x, i) ≠ q s(x, j)) : d ≤ k := by
  by_contra! h
  have u := (g.keep cubic start h walk).2
  exact split ((u _ _ e (.inl rfl) (by simpa [start.edge.ne] using iy)).trans
    (u _ _ f (.inl rfl) (by simpa [start.edge.ne] using jy)).symm)

theorem Gauge.kempe (g : Gauge G x y d w) (cubic : ∀ i, G.degree i = 3)
    (start : EqualArms G x y p a) {k : ℕ}
    (walk : Relation.ReflTransGen (fun r t => Move G x y r t ∧ changes G r t ≤ k) p q)
    (e : G.Adj x i) (f : G.Adj x j) (iy : i ≠ y) (jy : j ≠ y)
    (split : q s(x, i) ≠ q s(x, j)) : d ≤ k := by
  apply g.required cubic start _ e f iy jy split
  suffices t : Opened G x y q ∧ Relation.ReflTransGen (Edit G x y k) p q from t.2
  clear split
  induction walk with
  | refl => exact ⟨entry start.toSingle,.refl⟩
  | tail _ step ih =>
    obtain ⟨⟨_,_,ch⟩,le⟩ := step
    have o := ch.opened ih.1
    exact ⟨o,ih.2.tail ⟨o,le⟩⟩

end
end FourColor.Augment.Local.Port.Height
