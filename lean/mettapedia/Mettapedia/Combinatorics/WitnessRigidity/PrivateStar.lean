import Mettapedia.Combinatorics.WitnessRigidity.PrivateGraph

/-!
# Private families when a continuation reads one bit
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrivateFaces
open Finset CrossRead RereadGap Priced
open scoped Classical

noncomputable section

variable {A : Type*} [Fintype A] {U : Finset (Bits A)} {x y z : Bits A}

def oneBit (A : Type*) [Fintype A] :=
  univ.image (fun i : A => univ.erase i)

def IsolatedBits (U : Finset (Bits A)) :=
  ∀ x ∈ U, ∃ i, ∀ y ∈ U, y i = x i → y = x

theorem private_bits :
    Private (face (oneBit A)) (fun _ _ => (0 : ℕ)) U ↔ IsolatedBits U := by
  constructor
  · intro h x hx
    obtain ⟨⟨S,d⟩,⟨hs,hd⟩,hu⟩ := h x hx
    change S ∈ oneBit A at hs
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    refine ⟨i,fun y hy he => hu y hy ⟨mem_image_of_mem _ (mem_univ i),?_⟩ le_rfl⟩
    intro j hj
    have hu : j = i := by simpa using hj
    exact hu.symm ▸ (he.trans (hd i (by simp)))
  · intro h x hx
    obtain ⟨i,hi⟩ := h x hx
    exact ⟨(univ.erase i,x),⟨mem_image_of_mem _ (mem_univ i),fun _ _ => rfl⟩,
      fun y hy hz _ => hi y hy (hz.2 i (by simp))⟩

omit [Fintype A] in
theorem choices (h : IsolatedBits U) :
    ∃ f : ↥U → A, ∀ x y : U, y.val (f x) = x.val (f x) → y = x := by
  choose f hf using fun x : U => h x x.property
  exact ⟨f,fun x y he => Subtype.ext (hf x y y.property he)⟩

omit [Fintype A] in
theorem choice_injective (hu : 3 ≤ U.card) {f : ↥U → A}
    (h : ∀ x y : U, y.val (f x) = x.val (f x) → y = x) : Function.Injective f := by
  intro x y he
  by_contra hn
  have hc : ({x,y} : Finset ↥U).card < (univ : Finset ↥U).card := by
    rw [card_univ,Fintype.card_coe,card_pair hn]
    omega
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card hc
  simp at hz
  have h₁ : z.val (f x) ≠ x.val (f x) := fun h' => hz.1 (h x z h')
  have h₂ : z.val (f y) ≠ y.val (f y) := fun h' => hz.2 (h y z h')
  apply hn
  apply h y x
  rw [he] at h₁
  revert h₁ h₂
  cases z.val (f y) <;> cases x.val (f y) <;> cases y.val (f y) <;> simp

theorem single_bound (ha : 2 ≤ Fintype.card A) (h : IsolatedBits U) :
    U.card ≤ Fintype.card A := by
  by_cases hu : 3 ≤ U.card
  · obtain ⟨f,hf⟩ := choices h
    simpa using Fintype.card_le_of_injective f (choice_injective hu hf)
  omega

def toggle (x : Bits A) (i : A) : Bits A := fun j => if j = i then !(x j) else x j

def star (x : Bits A) := univ.image (toggle x)

theorem maximal_star (h : IsolatedBits U) (hu : 3 ≤ U.card)
    (he : U.card = Fintype.card A) : ∃ c : Bits A, U = star c := by
  obtain ⟨f,hf⟩ := choices h
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨choice_injective hu hf,by rwa [Fintype.card_coe]⟩)
  let c : Bits A := fun i => !((e.symm i).val i)
  have hc (i) : toggle c i = (e.symm i).val := by
    funext j
    by_cases hj : j = i
    · simp [hj,toggle,c]
    · have hne : (e.symm i).val j ≠ (e.symm j).val j := by
        intro hh
        apply hj
        apply e.symm.injective
        apply Eq.symm
        apply hf
        change (e.symm i).val (e (e.symm j)) = _
        simpa [show f (e.symm j) = j from e.apply_symm_apply j] using hh
      simp only [toggle,ite_eq_right hj,c]
      revert hne
      cases (e.symm i).val j <;> cases (e.symm j).val j <;> simp
  refine ⟨c,?_⟩
  ext x
  constructor
  · intro hx
    exact mem_image.mpr ⟨e ⟨x,hx⟩,mem_univ _,by rw [hc,e.symm_apply_apply]⟩
  · intro hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rw [hc]
    exact (e.symm i).property

end

end Mettapedia.Combinatorics.WitnessRigidity.PrivateFaces
