import Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoiceFormula

/-!
# Which tests may be omitted on a promise of feasibility?
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoice
open Finset
open scoped Classical
variable {X Y P : Type*} [LinearOrder P]
variable {d : X → X → P} {e : Y → Y → P} {R : X → Y → Prop}
variable {s : Set X} {t : Finset Y} {a : P}

variable {U : Set (X × Y)} {g : Y → X} {f : X → Y}


def Legal (d : X → X → P) (e : Y → Y → P) (f : X → Y) :=
  ∀ x u, f x = f u ∨ e (f x) (f u) ≤ d x u

def Dual (d : X → X → P) (e : Y → Y → P) (g : Y → X) :=
  ∀ y v, g y = g v ∨ d (g y) (g v) < e y v

def Solves (d : X → X → P) (e : Y → Y → P) (b : X × Y → Bool) (f : X → Y) :=
  Rule d e (fun x y => b (x,y) = true) f

def Omit (d : X → X → P) (e : Y → Y → P) (U : Set (X × Y)) :=
  ∀ b : X × Y → Bool, ∃ f, ∀ c, (∀ z ∉ U, b z = c z) → feasible d e c → Solves d e c f

def Sparse (d : X → X → P) (e : Y → Y → P) (U : Set (X × Y)) :=
  ∀ g, Dual d e g → ∀ y v, (g y,y) ∈ U → (g v,v) ∈ U → y = v

theorem sufficient (hd : Sym d) (he : Sym e) (hw : Cuts d e)
    [Finite Y] [Nonempty Y] (hu : Sparse d e U) : Omit d e U := by
  intro b
  let R (x : X) (y : Y) := ∀ c, (∀ z ∉ U, b z = c z) → feasible d e c → c (x,y) = true
  rcases dichotomy hd he hw R with ⟨f,hf,ha⟩|⟨g,hg,hb⟩
  · exact ⟨f,fun c h hc => ⟨fun x => hf x c h hc,ha⟩⟩
  exfalso
  have blocked (y) : ∃ c, (∀ z ∉ U, b z = c z) ∧ feasible d e c ∧ c (g y,y) ≠ true := by
    simpa [R] using hg y
  have missing (c : X × Y → Bool) (h : ∀ z ∉ U, b z = c z) (v) (hv : c (g v,v) = true) :
      (g v,v) ∈ U := by
    by_contra hn
    obtain ⟨w,hw,_,hnw⟩ := blocked v
    exact hnw (((hw _ hn).symm.trans (h _ hn)).trans hv)
  obtain ⟨y⟩ := ‹Nonempty Y›
  obtain ⟨b₁,h₁,⟨f₁,ha,hl⟩,_⟩ := blocked y
  obtain ⟨v,hv,_⟩ := crossing (fun u w => hl (g u) (g w)) hb
  have h := ha (g v)
  rw [hv] at h
  obtain ⟨b₂,h₂,⟨f₂,hc,hm⟩,hn⟩ := blocked v
  obtain ⟨w,hw,_⟩ := crossing (fun u z => hm (g u) (g z)) hb
  have k := hc (g w)
  rw [hw] at k
  have heq := hu g hb v w (missing _ h₁ _ h) (missing _ h₂ _ k)
  exact hn (heq.symm ▸ k)

theorem necessary [Finite Y] [Nonempty Y] (hu : Omit d e U) : Sparse d e U := by
  intro g hg y v hy hv
  let b := fun z : X × Y => decide (g z.2 ≠ z.1)
  let c := fun w (z : X × Y) => decide (g z.2 ≠ z.1 ∨ z.2 = w)
  obtain ⟨f,hf⟩ := hu b
  have recover (w) (hm : (g w,w) ∈ U) : Solves d e (c w) f := by
    apply hf
    · rintro ⟨x,a⟩ hn
      by_cases h : a = w
      · subst a
        have hx : g w ≠ x := fun he => hn (he ▸ hm)
        simp [c,b,hx]
      simp [c,b,h]
    exact ⟨fun _ => w,fun x => by simp [c],fun _ _ => Or.inl rfl⟩
  have hl := (recover y hy).2
  obtain ⟨w,hw,_⟩ := crossing (fun u z => hl (g u) (g z)) hg
  have he (a) (ha : (g a,a) ∈ U) : w = a := by
    have hh := (recover a ha).1 (g w)
    simpa [c,hw] using hh
  exact (he _ hy).symm.trans (he _ hv)

theorem omit_iff [Finite Y] [Nonempty Y] (hd : Sym d) (he : Sym e) (hw : Cuts d e) :
    Omit d e U ↔ Sparse d e U := ⟨necessary,sufficient hd he hw⟩

end Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoice
