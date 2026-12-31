import MettapediaFourColor.LocalDoorNormal
import MettapediaFourColor.LocalDoorFold

/-!
# Breaking the equality in at most five permutation rounds

The first transposition, if needed, acts on both upper rim vertices
and the entire upper cap. The second aligns the internal paths in both
caps at once. The last three rounds come from one of four explicit scripts.
-/
namespace FourColor.Augment.Local.Port.Door
open SimpleGraph
set_option backward.isDefEq.respectTransparency false
variable {A B A' B' : Type} {D : Panel A} {E : Panel B} {w z : Field A B} {k : ℕ}
structure Mobile (D : Panel A) : Prop where
  stable : Stable D
  fits : ∀ n, Fits D n

theorem pole_mobile : Mobile Pole where
  stable := by
    intro σ x y a b p h
    simpa only [Pole,Function.comp_apply,ne_eq,σ.injective.eq_iff] using h
  fits := pole_fits

theorem band_mobile {V : Type} {G : SimpleGraph V} {s t : V} (e : Even G s t) (h : s ≠ t) :
    Mobile (Band G s t) :=
  ⟨band_stable G s t,band_fits e h⟩

private theorem choice {a b : C}
    (h : (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 2)) :
    ∃ σ : Perm, σ 0 = 0 ∧ σ a = 1 ∧ σ b = 2 := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨Equiv.refl _,rfl,rfl,rfl⟩
  · exact ⟨Equiv.swap 2 3,by decide,by decide,by decide⟩
  exact ⟨Equiv.swap 1 3,by decide,by decide,by decide⟩

theorem front (d : Mobile D) (e : Mobile E) (h : Valid D E w)
    (n : Normal w.stem) : Escape D E 5 w := by
  obtain ⟨x,y,l,r,s,t,f,g,k⟩ := n
  obtain ⟨σ,c,u,v⟩ := choice k
  let z : Field A B := ⟨fixed,σ ∘ w.north,w.south⟩
  have cap := d.stable σ h.2.1
  rw [x,y,c,u,v] at cap
  have lower := h.2.2
  rw [x,y,f,g] at lower
  have core : Core fixed := by unfold Core; decide
  have good : Valid D E z := ⟨core,cap,lower⟩
  refine .step (q := z) σ h ⟨?_,fun i => .inr rfl,fun _ => .inl rfl⟩
    (ready (d.fits true) (e.fits false) good)
  intro i
  fin_cases i
  · exact .inl x.symm
  · exact .inl y.symm
  · exact .inr u.symm
  · exact .inl l.symm
  · exact .inl f.symm
  · exact .inr v.symm
  · exact .inl r.symm
  · exact .inl g.symm
  · exact .inl s.symm
  exact .inl t.symm

theorem escape (d : Mobile D) (e : Mobile E) (h : Valid D E w) : Escape D E 5 w := by
  by_cases a : Closed w
  · obtain ⟨σ,n⟩ := normalise d.stable e.stable h a
    have g := h.paint d.stable e.stable σ
    have z : Escape D E 5 (w.paint σ) := by
      rcases n with n|n
      · exact front d e g n
      simpa using (front e d g.mirror n).mirror
    simpa using z.paint d.stable e.stable σ.symm
  exact .stop h a

end FourColor.Augment.Local.Port.Door
