import MettapediaFourColor.LocalCrownBase
import MettapediaFourColor.LocalCrownBelts

/-! # Projecting a small cut from the cyclic cover to its quotient -/
namespace FourColor.Augment.Local.Crown
open SimpleGraph Cover
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {I : Type} {σ : Equiv.Perm I}

theorem matching_lift (σ : Equiv.Perm I) : Lifts (graph σ) near Prod.snd := by
  intro x y h
  let e := (jump σ x y).prodCongr (Equiv.swap x y)
  refine ⟨e,e.injective,?_⟩
  rintro ⟨i,a⟩ rfl
  change Equiv.swap a y a = y ∧ (graph σ).Adj (i,a) (jump σ a y i,Equiv.swap a y a)
  rw [Equiv.swap_apply_left]
  exact ⟨rfl,h,rfl⟩

abbrev Rim (σ : Equiv.Perm I) (S : Finset (I × X)) (C : Finset (Sym2 (I × X))) :=
  ∀ ⦃x y⦄, x ∈ S → y ∉ S → (graph σ).Adj x y → s(x,y) ∈ C

variable [Fintype I] [DecidableEq I] {S : Finset (I × X)} {C : Finset (Sym2 (I × X))}

theorem Rim.flip (h : Rim σ S C) : Rim σ Sᶜ C := by
  intro x y m n e
  rw [Sym2.eq_swap]
  exact h (by simpa using n) (Finset.mem_compl.mp m) e.symm

omit [DecidableEq I] in
theorem Rim.size (h : Rim σ S C) : (Cover.border (graph σ).Adj S).card ≤ C.card := by
  apply Finset.card_le_card_of_injOn (fun e => s(e.1,e.2))
  · rintro ⟨x,y⟩ m
    obtain ⟨a,b,c⟩ := mem_border.mp m
    exact h a b c
  rintro ⟨x,y⟩ m ⟨u,v⟩ n t
  rcases Sym2.eq_iff.mp t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  exact ((mem_border.mp m).2.1 (mem_border.mp n).1).elim

private theorem quiet (cy : Cyclic σ) (h : Rim σ S C) (k : C.card ≤ 5) :
    5 < (S.image Prod.snd)ᶜ.card ∨ 5 < (Sᶜ.image Prod.snd)ᶜ.card := by
  by_contra! no
  let A (b : Bool) := if b then S else Sᶜ
  have cut (b : Bool) : Rim σ (A b) C := by cases b <;> first | exact h.flip | exact h
  have touch (b : Bool) (d : Fin 3) : ∃ i x, x ∈ belt d ∧ (i,x) ∈ A b := by
    have low : ((A b).image Prod.snd)ᶜ.card ≤ 5 := by
      cases b <;> first | exact no.2 | exact no.1
    by_contra! n
    have sub : (belt d).toFinset ⊆ ((A b).image Prod.snd)ᶜ := by
      intro x m
      apply Finset.mem_compl.mpr
      intro e
      obtain ⟨⟨i,y⟩,p,rfl⟩ := Finset.mem_image.mp e
      exact n i y (List.mem_toFinset.mp m) p
    have := (sizes d).trans ((Finset.card_le_card sub).trans low)
    omega
  have leave (j : Fin 3 × Bool) : ∃ x y, (graph σ).Adj x y ∧
      (x.2, y.2) ∈ along j.1 ∧ x ∈ A j.2 ∧ y ∉ A j.2 := by
    by_contra! n
    obtain ⟨i,x,t,s⟩ := touch j.2 j.1
    obtain ⟨l,y,m,e⟩ := touch (!j.2) j.1
    have d := constant cy (fun u => u ∈ A j.2) j.1 n i x t s l y m
    obtain ⟨j,q⟩ := j
    cases q <;> simp_all only [A,Bool.not_false,Bool.not_true,Bool.false_eq_true,
      ↓reduceIte,Finset.mem_compl]
    contradiction
  choose x y e p a b using leave
  have f : Function.Injective (fun i => s(x i,y i)) := by
    rintro ⟨d,r⟩ ⟨t,s⟩ w
    rcases Sym2.eq_iff.mp w with ⟨u,v⟩|⟨u,v⟩
    · have m := p (d,r)
      rw [u,v] at m
      have z : d = t := (separate d t _ m).1 (p (t,s))
      subst t
      have a₁ := a (d,r)
      have a₂ := a (d,s)
      rw [u] at a₁
      cases r <;> cases s <;> first | rfl | simp [A] at a₁ a₂; contradiction
    have m := p (d,r)
    rw [u,v] at m
    exact ((separate d t _ m).2 (p (t,s))).elim
  have bound := Finset.card_le_card_of_injOn (s := Finset.univ) (t := C)
    (fun i => s(x i,y i)) (fun i _ => cut i.2 (a i) (b i) (e i)) f.injOn
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at bound
  omega

def small (S : Finset (I × X)) (C : Finset (Sym2 (I × X))) :=
  S.card ≤ 5 ∧ (C.card ≤ 4 → S.card ≤ 2)

theorem shore (cy : Cyclic σ) (h : Rim σ S C) (k : C.card ≤ 5) : small S C ∨ small Sᶜ C := by
  have run (T : Finset (I × X)) (r : Rim σ T C) (z : 5 < (T.image Prod.snd)ᶜ.card) :
      small T C := by
    have d := descend (matching_lift σ) base_sharp z (r.size.trans k)
    exact ⟨d.1,fun v => d.2 (r.size.trans v)⟩
  exact (quiet cy h k).imp (run _ h) (run _ h.flip)

end
end FourColor.Augment.Local.Crown
