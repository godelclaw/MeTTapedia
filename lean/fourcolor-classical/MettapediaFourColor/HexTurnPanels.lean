import MettapediaFourColor.HexTurnContacts

/-!
# One entry per marked triangle
-/
namespace FourColor.HexTurn.Net
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {V : Type} {G : SimpleGraph V} {D : V → Prop} {l : V → F2}

abbrev Face (G : SimpleGraph V) (D : V → Prop) :=
  {s : Set V // ∃ x, D x ∧ group G D x = s}

structure Panels (G : SimpleGraph V) (D : V → Prop) where
  mark : Face G D → Fin 3 → V
  one : Face G D → Fin 3 → V
  two : Face G D → Fin 3 → V
  read : ∀ i r, Tile G D (mark i r) (mark i (step r)) (mark i (step (step r)))
    (one i r) (one i (step r)) (one i (step (step r)))
    (two i r) (two i (step r)) (two i (step (step r)))
  set : ∀ i r, group G D (mark i r) = i.val

theorem panels (packed : Packed G D) : Nonempty (Panels G D) := by
  choose x dx f using fun i : Face G D => i.property
  choose y z a b c u v w tile using fun i => packed (x i) (dx i)
  refine ⟨fun i => ![x i,y i,z i],fun i => ![a i,b i,c i],fun i => ![u i,v i,w i],?_,?_⟩
  · intro i r
    fin_cases r
    · exact tile i
    · exact (tile i).next
    exact (tile i).next.next
  intro i r
  fin_cases r
  · exact f i
  · exact (tile i).together.trans (f i)
  exact (tile i).next.together.trans ((tile i).together.trans (f i))

theorem inject_three {X : Type} (p : Fin 3 → X) (ne : ∀ t, p t ≠ p (step t)) :
    Function.Injective p := by
  intro i j eq
  rcases (by decide : ∀ i j, i = j ∨ i = step j ∨ j = step i) i j with h|h|h
  · exact h
  · exact (ne j (eq.symm.trans (congrArg _ h))).elim
  exact (ne i (eq.trans (congrArg _ h))).elim

variable (p : Panels G D)

theorem Panels.marked (i t) : D (p.mark i t) := (p.read i t).first.inside

theorem Panels.mark_inj (i) : Function.Injective (p.mark i) :=
  inject_three _ fun t => (p.read i t).first.adj.1.ne

theorem Panels.one_inj (i) : Function.Injective (p.one i) := by
  apply inject_three
  intro t eq
  have h := p.read i t
  exact h.first.free (eq.symm ▸ h.second.adj.2.2.1)

theorem Panels.two_inj (link : ∀ v, D v → Link G v) (i) : Function.Injective (p.two i) := by
  apply inject_three
  intro t
  have h := (p.read i t).next.next
  exact (h.flanks (link _ h.first.inside)).2.2

theorem Panels.same {i j : Face G D} {r s : Fin 3}
    (eq : p.mark i r = p.mark j s) : i = j ∧ r = s := by
  have e : i = j := Subtype.ext ((p.set i r).symm.trans
    ((congrArg (group G D) eq).trans (p.set j s)))
  subst j
  exact ⟨rfl,p.mark_inj i eq⟩

theorem Panels.position (x : V) (d : D x) :
    ∃ (i : Face G D) (t : Fin 3), p.mark i t = x := by
  let i : Face G D := ⟨group G D x,x,d,rfl⟩
  have e : x ∈ group G D (p.mark i 0) := (p.set i 0).symm ▸
    (show x ∈ i.val from .inl rfl)
  rw [(p.read i 0).group] at e
  rcases (show x = p.mark i 0 ∨ x = p.mark i 1 ∨ x = p.mark i 2 from e) with h|h|h
  · exact ⟨i,0,h.symm⟩
  · exact ⟨i,1,h.symm⟩
  exact ⟨i,2,h.symm⟩

def Panels.equiv : Marks (Face G D) ≃ {x // D x} :=
  Equiv.ofBijective (fun e => ⟨p.mark e.1 e.2,p.marked _ _⟩)
    ⟨fun _ _ h => Prod.ext (p.same (congrArg Subtype.val h)).1
      (p.same (congrArg Subtype.val h)).2,by
        rintro ⟨x,d⟩
        obtain ⟨i,r,e⟩ := p.position _ d
        exact ⟨(i,r),Subtype.ext e⟩⟩

end
end FourColor.HexTurn.Net
