import Mettapedia.Combinatorics.WitnessRigidity.PalettePlanes

/-!
# Which readings can a small image support?
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Palette

open Lift

variable {I : Type} {Y : Type*} [AddCommGroup Y] [Module F Y] {P : Input I → Y}
    {A : Set Y} {r : Y → F}

def LinearPlus (r : Y → F) := ∀ u v, r (u+v) = r u + r v - r 0

def Varies (A : Set Y) (r : Y → F) := ∃ x ∈ A, ∃ y ∈ A, r x ≠ r y

def Blocks (A : Set Y) :=
  ∀ r : Y → F, LinearPlus r → Varies A r → ∀ c : F, ∃ x ∈ A, r x = c

def Wide (A : Set Y) :=
  ∀ r : Y → F, LinearPlus r → Varies A r →
    ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ r x ≠ 0 ∧ r y = r x

omit [Module F Y] in
theorem compose_read (h : Quadratic P) (r0 : LinearPlus r) :
    Quadratic (fun p => r (P p-P 0)) := by
  let L : Y →+ F := ⟨⟨fun y => r y - r 0,sub_self _⟩,fun x y => by
    change r (x+y)-r 0 = (r x-r 0)+(r y-r 0)
    rw [r0]; ring⟩
  have t (u v) : polar (fun x => r (P x-P 0)) u v = L (polar P u v) := by
    simp only [polar,map_sub]
    change _ = (r (P (u+v))-r 0) - (r (P u)-r 0) - ((r (P v)-r 0) - (r (P 0)-r 0))
    have f (x : Y) : r (x-P 0) = r x - r (P 0) + r 0 := by
      have g := r0 (x-P 0) (P 0)
      rw [sub_add_cancel] at g
      linear_combination -g
    simp only [f]
    ring
  intro u v w
  rw [t,t,t,h,map_add]

omit [Module F Y] in
theorem small_blocks [Fintype I] {k : ℕ} (prev : Floor Y (Fintype.card I - 1) k)
    (h : Quadratic P) (s : Separating P) (lt : (P '' legal I).ncard < k+k) :
    Blocks (changes P) := by
  rintro r a ⟨_,⟨p,hp,rfl⟩,_,⟨y,hy,rfl⟩,ne⟩ c
  by_contra! n
  apply lt.not_ge
  apply doubling prev h s (compose_read h a) (fun _ _ g => by rw [g])
    (c := c) (fun x hx => n _ ⟨x,hx,rfl⟩)
  by_contra! g
  exact ne ((g p hp).trans (g y hy).symm)

theorem wide_of_blocks [Fintype I] (m : 3 ≤ Fintype.card I)
    (h : Quadratic P) (s : Separating P) (b : Blocks (changes P)) : Wide (changes P) := by
  intro r a n
  by_contra! e
  have k : Small P (fun p => r (P p-P 0)) := by
    intro c cn x u y v z f
    by_contra g
    have d := e _ ⟨x,u,rfl⟩ _ ⟨y,v,rfl⟩ (fun u => g (sub_left_inj.mp u))
    exact d (fun k => cn (z.symm.trans k)) (f.trans z.symm)
  obtain ⟨c,l⟩ := k.pair m h s (compose_read h a)
  obtain ⟨_,⟨p,g,rfl⟩,f⟩ := b r a n c
  exact l p f

end Palette
end Mettapedia.Combinatorics.WitnessRigidity
