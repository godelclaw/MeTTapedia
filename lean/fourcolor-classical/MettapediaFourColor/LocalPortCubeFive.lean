import MettapediaFourColor.LocalPortCubeTwo

/-!
# The nine edge comparisons and the fifth relative frame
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

/-- Every edge to be read is part of an actual triangle. -/
def Triangles (H : SimpleGraph W) :=
  ∀ ⦃i j⦄, H.Adj i j → ∃ k, H.Adj j k ∧ H.Adj k i

def FullSide (H : SimpleGraph W) (p q : W → Ink) :=
  ∃ s, ∀ a, Occurs H p q s a

def Nine (H : SimpleGraph W) (p q : W → Ink) :=
  ∀ a b : Ink, a ≠ 0 → b ≠ 0 → ∃ i j, H.Adj i j ∧ name p i j = a ∧ name q i j = b

theorem nine_iff : Nine H p q ↔ ¬Gap H p q := by
  constructor
  · rintro all ⟨a,b,x,y,no⟩
    obtain ⟨i,j,h,e,d⟩ := all a b x y
    exact no h e d
  intro no a b x y
  by_contra! h
  exact no ⟨a,b,x,y,fun i j => h i j⟩

private theorem agrees {i j k} {a b : Fin 3} (ok : Vertex.Proper H p)
    (finish : Vertex.Proper H q) (e : H.Adj i j) (d : H.Adj j k) (t : H.Adj k i)
    (x : name p i j = rename false a (name q i j))
    (y : name p i j = rename true b (name q i j)) :
    Fits p q false a i j k ∨ Fits p q true b i j k := by
  have check : ∀ i j k l : Ink, i ≠ 0 → j ≠ 0 → i+j ≠ 0 → k ≠ 0 → l ≠ 0 → k+l ≠ 0 →
      ∀ a b, i = rename false a k → i = rename true b k →
        j = rename false a l ∨ j = rename true b l := by decide +kernel
  rcases check _ _ _ _ (regular.mpr (ok e)) (regular.mpr (ok d))
    (by rw [sum]; exact regular.mpr (ok t)) (regular.mpr (finish e))
    (regular.mpr (finish d)) (by rw [sum]; exact regular.mpr (finish t)) a b x y with h|h
  · exact .inl ⟨x,h,by rw [← sum p i j k,← sum q i j k,linear,x,h]⟩
  exact .inr ⟨y,h,by rw [← sum p i j k,← sum q i j k,linear,y,h]⟩

theorem fifth (tri : Triangles H) (ok : Vertex.Proper H p)
    (finish : Vertex.Proper H q) (all : Nine H p q) : FullSide H p q := by
  by_cases e : ∀ a, Occurs H p q false a
  · exact ⟨_,e⟩
  push Not at e
  obtain ⟨a,no⟩ := e
  refine ⟨true,?_⟩
  intro b
  obtain ⟨x,y,u,v,s,t⟩ :=
    (show ∀ a b, ∃ x y, x ≠ 0 ∧ y ≠ 0 ∧ x = rename false a y ∧
      x = rename true b y by decide +kernel) a b
  obtain ⟨i,j,ij,rfl,rfl⟩ := all x y u v
  obtain ⟨k,jk,ki⟩ := tri ij
  rcases agrees ok finish ij jk ki s t with r|r
  · exact (no ⟨i,j,k,ij,jk,ki,r⟩).elim
  exact ⟨i,j,k,ij,jk,ki,r⟩

theorem nine (finish : Vertex.Proper H q) (full : FullSide H p q) : Nine H p q := by
  obtain ⟨s,h⟩ := full
  intro a b na nb
  obtain ⟨c,rfl⟩ := (show ∀ s a b, a ≠ 0 → b ≠ 0 → ∃ c, a = rename s c b by
    decide +kernel) s a b na nb
  obtain ⟨i,j,k,x,y,t,h0,h1,h2⟩ := h c
  have get : ∀ a b u : Ink, a ≠ 0 → b ≠ 0 → a+b ≠ 0 → u ≠ 0 → a=u ∨ b=u ∨ a+b=u :=
    by decide +kernel
  rcases get _ _ _ (regular.mpr (finish x)) (regular.mpr (finish y))
    (by rw [sum]; exact regular.mpr (finish t)) nb with d|d|d
  · exact ⟨_,_,x,by rw [h0,d],d⟩
  · exact ⟨_,_,y,by rw [h1,d],d⟩
  rw [sum] at d
  exact ⟨_,_,t,by rw [h2,d],d⟩

end
end FourColor.Augment.Local.Port.Vertex.Cube
