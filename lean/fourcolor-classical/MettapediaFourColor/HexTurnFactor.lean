import MettapediaFourColor.HexTurnTest

/-!
# Two independent tests determine exact extension on the chosen palettes
-/
namespace FourColor.HexTurn
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Finset
variable {V I : Type} {G : SimpleGraph V} {D : V → Prop}
  {l p q : V → F2} {a b : I → Fin 3 → V} {k u : I → Fin 3}
  {M : I → Fin 3 → Prop} {d e : I → Fin 3 → F2} {i : I} {r : Fin 3}

open FourColor.Augment.Local Port.Dual
variable {shape : I → Shape} {S : I → V → Prop}

def Reserved (G : SimpleGraph V) (D : V → Prop) (l : V → F2) :=
  ∃ p, Proper G p ∧ ∀ x, ¬ D x → (p x).1 = l x

def LeftPlan (G : SimpleGraph V) (D : V → Prop) (l : V → F2)
    (a : I → Fin 3 → V) (shape : I → Shape) :=
  OneSide G D l 0 a shape (fun j => j.request.1)

def RightPlan (G : SimpleGraph V) (D : V → Prop) (l : V → F2)
    (b : I → Fin 3 → V) (shape : I → Shape) :=
  OneSide G D l 1 b shape (fun j => j.request.2)

/-- The necessity direction uses the complete neighbour lists alone. -/
theorem Layout.project (h : Layout G D a b shape) (alt : Alternates D l a b)
    (ok : Reserved G D l) : LeftPlan G D l a shape ∧ RightPlan G D l b shape := by
  obtain ⟨p,hp,eq⟩ := ok
  let t (x : V) := (p x).2
  have clear : Clear G D l t := by
    intro x y dx dy xy b a
    exact hp x xy (Prod.ext ((eq _ dx).trans (b.trans (eq _ dy).symm)) a)
  have both (i : I) : ∃ k, (shape i).permits k ∧
      gap (t ∘ a i) k = (shape i).request.1 ∧ gap (t ∘ b i) k = (shape i).request.2 := by
    obtain ⟨w,site⟩ := h.used i
    exact ((shape i).same_site (t ∘ a i) (t ∘ b i)).mp
      ((Shape.full_iff_satisfies alt (p := p) (t := t)
        (fun x d => Prod.ext (eq x d) rfl) _ i).mp (site.read hp))
  have side (c : F2) : Clean G D l c t :=
    fun _ _ d e xy u v => clear d e xy (u.trans v.symm)
  constructor
  · refine ⟨t,side _,?_⟩
    intro i
    obtain ⟨r,m,x,_⟩ := both i
    exact (local_iff _ _ (by intro h; rw [h];rfl) _).mpr ⟨r,m,x⟩
  refine ⟨t,side _,?_⟩
  intro i
  obtain ⟨r,m,_,y⟩ := both i
  exact (local_iff _ _ (by intro h; rw [h];rfl) _).mpr ⟨r,m,y⟩

theorem Layout.combine [Finite V] (h : Layout G D a b shape) (alt : Alternates D l a b)
    (left : Plan G D l 0 a (fun i => (shape i).permits) (fun i _ => (shape i).request.1) k)
    (right : Plan G D l 1 b (fun i => (shape i).permits) (fun i _ => (shape i).request.2) k) :
    Reserved G D l := by
  obtain ⟨p,cp,hp⟩ := left
  obtain ⟨q,cq,hq⟩ := right
  let t := fun v => if l v = 0 then p v else q v
  have clear : Clear G D l t := by
    intro x y dx dy xy eq
    rcases (by decide : ∀ a : F2, a = 0 ∨ a = 1) (l y) with i|i
    · simpa only [t,eq,i,ite_true] using cp dx dy xy (eq.trans i) i
    simpa only [t,eq,i,ite_eq_right one_ne_zero] using cq dx dy xy (eq.trans i) i
  have ok : Accept a b shape t := by
    intro i
    have x : t ∘ a i = p ∘ a i := by
      funext j
      simp [t,(alt i j).2.2.1]
    have y : t ∘ b i = q ∘ b i := by
      funext j
      simp [t,(alt i j).2.2.2]
    rw [x,y]
    exact ((shape i).same_site _ _).mpr ⟨k i,(hp i).1,(hp i).2,(hq i).2⟩
  obtain ⟨v,out,g⟩ := (h.extends_iff alt clear).mpr ok
  exact ⟨v,g,fun x d => congrArg Prod.fst (out _ d)⟩

/-- Two separate existence questions suffice. The witnesses they
return need not select the same comparisons. -/
theorem Openings.factor [Finite V] [Finite I]
    (h : Openings G D a b shape S) (alt : Alternates D l a b)
    (plane : ∀ i, Divides (removeSites G (S i)) (rim (a i) (b i))) :
    Reserved G D l ↔ LeftPlan G D l a shape ∧ RightPlan G D l b shape := by
  refine ⟨h.layout.project alt,?_⟩
  rintro ⟨x,y⟩
  obtain ⟨_,u⟩ := OneSide.plan (val := fun j => j.request.1) rfl x
  obtain ⟨_,v⟩ := OneSide.plan (val := fun j => j.request.2) rfl y
  obtain ⟨_,r,s⟩ := (h.exchange alt plane).reconcile u v
  exact h.layout.combine alt r s

end
end FourColor.HexTurn
