import MettapediaFourColor.HexTurnPanels

/-!
# The actual sites of the two palettes
-/
namespace FourColor.HexTurn.Net
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {V : Type} {G : SimpleGraph V} {D : V → Prop} {l : V → F2}

abbrev Colour (D : V → Prop) (l : V → F2) (z : F2) :=
  {v : V // ¬ D v ∧ l v = z}

variable (p : Panels G D) (s : Level G D l)

theorem Panels.labels (i t) (h : Level G D l) :
    l (p.mark i t) = l (p.mark i 0) := by
  have E (j) := ((p.read i j).flow h).1
  fin_cases t
  · rfl
  · exact (E 0).symm
  exact E 2

def Panels.direct (l : V → F2) (i : Face G D) : Bool :=
  decide (l (p.mark i 0) = 1)

include s in
theorem Panels.primary (i t) :
    ¬ D (p.one i t) ∧ ¬ D (p.two i t) ∧
    ((p.direct l i = true ∧ l (p.one i t) = 0 ∧ l (p.two i t) = 1) ∨
     (p.direct l i = false ∧ l (p.one i t) = 1 ∧ l (p.two i t) = 0)) := by
  have h := p.read i t
  obtain ⟨eq,ne,_⟩ := h.flow s
  have eq' := (h.next.flow s).2.2
  have E := (eq.trans eq').symm.trans (p.labels i t s)
  rw [p.labels i t s] at ne
  refine ⟨h.first.one,h.second.south,?_⟩
  rw [E]
  unfold Panels.direct
  exact (by decide : ∀ a b : F2, a ≠ b →
    (decide (a = 1) = true ∧ b = 0 ∧ a = 1) ∨
     (decide (a = 1) = false ∧ b = 1 ∧ a = 0)) _ _ ne

def Panels.chart : Chart (Face G D) (Colour D l 0) (Colour D l 1) V where
  left := ⟨Subtype.val,Subtype.val_injective⟩
  right := ⟨Subtype.val,Subtype.val_injective⟩
  apart := fun u v e => zero_ne_one (α := F2)
    (u.property.2.symm.trans ((congrArg l e).trans v.property.2))
  first := fun i r => ⟨if p.direct l i then p.one i r else p.two i r,by
    obtain ⟨a,b,⟨d,f,_⟩|⟨d,_,f⟩⟩ := p.primary s i r
    · simpa only [d,ite_true] using And.intro a f
    simpa only [d,Bool.false_eq_true,ite_false] using And.intro b f⟩
  second := fun i r => ⟨if p.direct l i then p.two i r else p.one i r,by
    obtain ⟨a,b,⟨d,_,f⟩|⟨d,f,_⟩⟩ := p.primary s i r
    · simpa only [d,ite_true] using And.intro b f
    simpa only [d,Bool.false_eq_true,ite_false] using And.intro a f⟩
  primary := p.direct l

theorem Panels.single (i r) : (p.chart s).single i r = p.one i r := by
  cases h : p.direct l i <;> simp [Chart.single,Panels.chart,h]

theorem Panels.double (i r) : (p.chart s).double i r = p.two i r := by
  cases h : p.direct l i <;> simp [Chart.double,Panels.chart,h]

theorem Panels.distinct (link : ∀ x, D x → Link G x) :
    (∀ i, Function.Injective ((p.chart s).first i)) ∧
    (∀ i, Function.Injective ((p.chart s).second i)) := by
  constructor
  · intro i j k e
    have := congrArg Subtype.val e
    cases h : p.direct l i <;>
      simp only [Panels.chart,h,Bool.false_eq_true,ite_true,ite_false] at this
    · exact p.two_inj link i this
    exact p.one_inj i this
  intro i j k e
  have := congrArg Subtype.val e
  cases h : p.direct l i <;>
      simp only [Panels.chart,h,Bool.false_eq_true,ite_true,ite_false] at this
  · exact p.one_inj i this
  exact p.two_inj link i this

theorem Panels.includes (link : ∀ x, D x → Link G x) :
    (p.chart s).Includes G D := by
  intro x y z a b c i j k h
  obtain ⟨u,t,rfl⟩ := p.position _ h.first.inside
  refine ⟨u,fun r => ?_⟩
  rw [p.single,p.double]
  have atR := p.read u r
  have m : p.mark u r ∈ group G D (p.mark u t) := by
    rw [p.set u t,← p.set u r]
    exact .inl rfl
  rw [h.group] at m
  rcases (show p.mark u r = p.mark u t ∨ p.mark u r = y ∨ p.mark u r = z from m) with e|e|e
  · rw [e] at atR
    exact .inl (h.contacts link atR)
  · rw [e] at atR
    exact .inr (.inl (h.next.contacts link atR))
  rw [e] at atR
  exact .inr (.inr (h.next.next.contacts link atR))

end
end FourColor.HexTurn.Net
