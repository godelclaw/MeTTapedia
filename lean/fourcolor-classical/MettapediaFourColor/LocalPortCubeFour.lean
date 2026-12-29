import MettapediaFourColor.LocalPortCubeFrame

/-!
# Four distinct relative frames are required of any successful destination
-/
namespace FourColor.Augment.Local.Port.Vertex.Cube
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W}

open Vertex.Exchange.Star.Double

def Spectrum (H : SimpleGraph W) (p q : W → Ink) :=
  ∀ s : Bool, ∃ a b : Fin 3, a ≠ b ∧ Occurs H p q s a ∧ Occurs H p q s b

theorem relabel (s a) (finish : Vertex.Proper H q) (fill : Chamber.Fill (q ∘ z)) :
    Vertex.Proper H (rename s a ∘ q) ∧ Chamber.Fill ((rename s a ∘ q) ∘ z) := by
  have keep {x y : Ink} (ne : x ≠ y) : rename s a x ≠ rename s a y :=
    fun eq => ne (injective s a eq)
  obtain ⟨x,y,k,h0,h1,h2,h3,k3,k4,k5,k0⟩ := fill
  exact ⟨fun _ _ ij => keep (finish ij),rename s a x,rename s a y,keep k,
    keep h0,keep h1,keep h2,keep h3,keep k3,keep k4,keep k5,keep k0⟩

theorem four (disk : Contour.Integrates H) (ring : Rim H z)
    (ok : Vertex.Proper H p) (word : p ∘ z = doubleWord) (both : Linked H p z)
    (finish : Vertex.Proper H q) (fill : Chamber.Fill (q ∘ z)) :
    Spectrum H p q := by
  intro s
  have next (a : Fin 3) : ∃ b, b ≠ a ∧ Occurs H p q s b := by
    obtain ⟨go,f⟩ := relabel s a finish fill
    exact classify ok finish (turns disk ring ok word both go f)
  obtain ⟨a,_,h⟩ := next 0
  obtain ⟨b,ne,t⟩ := next a
  exact ⟨a,b,ne.symm,h,t⟩

/-- Either one component is enough or every filling uses at least two
frames in each orientation. This applies to arbitrary recolourings,
including those outside the initial Kempe class. -/
theorem choice (disk : Contour.Integrates H) (ring : Rim H z)
    (ok : Vertex.Proper H p) (word : p ∘ z = doubleWord) :
    (∃ q, Vertex.Step H p q ∧ Chamber.Fill (q ∘ z)) ∨
    (Linked H p z ∧ ∀ q, Vertex.Proper H q → Chamber.Fill (q ∘ z) → Spectrum H p q) := by
  by_cases both : Linked H p z
  · exact .inr ⟨both,fun _ => four disk ring ok word both⟩
  exact .inl (direct word both)

end
end FourColor.Augment.Local.Port.Vertex.Cube
