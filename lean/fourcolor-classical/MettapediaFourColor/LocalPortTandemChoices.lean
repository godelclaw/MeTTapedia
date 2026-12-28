import MettapediaFourColor.LocalPortTandemJoin

/-!
# The exact information exchanged across the join
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Tandem
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
open Ternary Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

/-- Two sets pass when neither is empty and their union contains
at least two different values. -/
def Compatible {α : Type} (L R : α → Prop) :=
  (∃ i, L i) ∧ (∃ j, R j) ∧ ∃ x y, (L x ∨ R x) ∧ (L y ∨ R y) ∧ x ≠ y

theorem compatible_iff {α : Type} (L R : α → Prop) :
    Compatible L R ↔ ∃ i j, L i ∧ R j ∧ i ≠ j := by
  constructor
  · rintro ⟨⟨a,h⟩,⟨b,k⟩,x,y,u,v,ne⟩
    by_cases ab : a = b
    · subst b
      have use {d} (m : L d ∨ R d) (n : d ≠ a) : ∃ i j, L i ∧ R j ∧ i ≠ j :=
        m.elim (fun t => ⟨d,a,t,k,n⟩) (fun t => ⟨a,d,h,t,n.symm⟩)
      by_cases e : x = a
      · exact use v (fun g => ne (e.trans g.symm))
      exact use u e
    exact ⟨a,b,h,k,ab⟩
  rintro ⟨i,j,a,b,n⟩
  exact ⟨⟨i,a⟩,⟨j,b⟩,i,j,.inl a,.inr b,n⟩

def choices (w : Word 10) (i : Fin 10) (p b : Ink) :=
  ∃ a t, Wing w i a b t ∧ p ≠ a ∧ p ≠ b

/-- Only choices made with the very same centre can be joined.
The other colours of a wing may be recovered afterwards. -/
theorem fill_iff (w : Word 10) :
    Fill w ↔ ∃ p, p ≠ w 0 ∧ Compatible (choices w 1 p) (choices w (-1) p) := by
  constructor
  · rintro ⟨p,a,b,t,d,c,r,p0,bc,l,h,pa,pb,pd,pc⟩
    exact ⟨p,p0,(compatible_iff _ _).mpr ⟨b,c,⟨a,t,l,pa,pb⟩,⟨d,r,h,pd,pc⟩,bc⟩⟩
  rintro ⟨p,p0,j⟩
  obtain ⟨b,c,⟨a,t,l,pa,pb⟩,⟨d,r,h,pd,pc⟩,bc⟩ := (compatible_iff _ _).mp j
  exact ⟨p,a,b,t,d,c,r,p0,bc,l,h,pa,pb,pd,pc⟩

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Tandem
