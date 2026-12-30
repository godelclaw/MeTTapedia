import MettapediaFourColor.LocalPortTallyPieces

/-!
# Bit tests supported off a chosen vertex
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {W : Type} {G : SimpleGraph W} {X Y : W → Prop} {x i j : W}

structure Split (x : W) (X Y : W → Prop) : Prop where
  left : ¬ X x
  right : ¬ Y x
  apart : ∀ i, X i → ¬Y i
  full : ∀ i, i ≠ x → ¬X i → Y i

variable [Fintype W]

theorem plant_out (b : ↥(away G x Y) → F2) (off : ¬ Y i) :
    plant G x Y b i = 0 := by
  simp [plant, off]

theorem plant_rim (b : ↥(away G x Y) → F2) (adj : G.Adj x i) :
    plant G x Y b i = 0 := by
  have h : ¬ (Y i ∧ ¬ near G x (piece G Y i)) :=
    fun m => m.2 ⟨i,self G m.1,adj⟩
  simp [plant,h]

theorem plant_equal (b : ↥(away G x Y) → F2)
    (ij : G.Adj i j) (hi : Y i) (hj : Y j) : plant G x Y b i = plant G x Y b j := by
  have e := same ij hi hj
  simp only [plant, LinearMap.coe_mk, AddHom.coe_mk]
  split
  next h =>
    rw [dite_eq_left (show Y j ∧ ¬ near G x (piece G Y j) from ⟨hj,e ▸ h.2⟩)]
    exact congrArg b (Subtype.ext e)
  next h =>
    rw [dite_eq_right (show ¬ (Y j ∧ ¬ near G x (piece G Y j)) from
      fun t => h ⟨hi,e.symm ▸ t.2⟩)]

theorem Split.test (s : Split x X Y) (b : ↥(away G x Y) → F2) :
    Steady G (fun i => ¬ X i) (plant G x Y b) := by
  intro i j ij hi hj
  by_cases a : i = x
  · subst i; rw [plant_out b s.right,plant_rim b ij]
  by_cases c : j = x
  · subst j; rw [plant_out b s.right,plant_rim b ij.symm]
  exact plant_equal b ij (s.full i a hi) (s.full j c hj)

def sample (G : SimpleGraph W) (X : W → Prop) :
    (↥(pieces G X) ⊕ ↥(vertices (fun i => ¬ X i))) → W :=
  Sum.elim (anchor G X) Subtype.val

theorem decide_bits (a b : W → F2) (h : Steady G X a) (k : Steady G X b)
    (e : ∀ i, a (sample G X i) = b (sample G X i)) : a = b := by
  funext i
  by_cases d : X i
  · let C : ↥(pieces G X) := ⟨_,present G d⟩
    have h' : anchor G X C ∈ piece G X i := selected C
    exact (h'.2 a h).trans ((e (.inl C)).trans (h'.2 b k).symm)
  refine e (.inr ⟨i, ?_⟩)
  simp [vertices,d]

end
end FourColor.Augment.Local.Port.Vertex.Tally
