import MettapediaFourColor.AugmentPaired

/-!
# Joining a branching family of exchanges

Take the actual remainder after a batch. Partition it into pieces
arranged in a rooted forest. A piece has a local alternating labelling.
Across the whole interface from a child to its parent, the difference
of the endpoint labels must be constant. The number of joining edges
and the number of children can both be arbitrary.
-/
namespace FourColor.Augment
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section

variable {V I K : Type} {G M N : SimpleGraph V} {q : V → F2}

structure Relay (G N : SimpleGraph V) (I : Type) where
  region : V → I
  up : I → I
  depth : I → ℕ
  order : ∀ i, up i ≠ i → depth (up i) < depth i
  label : V → F2
  localSign : ∀ x y, (residual G N).Adj x y → region x = region y → label x ≠ label y
  adjoining : ∀ x y, (residual G N).Adj x y → region x ≠ region y →
    up (region x) = region y ∨ up (region y) = region x
  agree : ∀ x y a b, (residual G N).Adj x y → (residual G N).Adj a b →
    region x = region a → region y = region b → region x ≠ region y →
    label x + label y = label a + label b

namespace Relay
variable (p : Relay G N I)

private def readings (i : I) (b : F2) :=
  ∃ x y, (residual G N).Adj x y ∧ p.region x = i ∧ p.region y = p.up i ∧
    b = p.label x + p.label y

open scoped Classical in
def seam (i : I) : F2 :=
  if h : ∃ b, p.readings i b then h.choose else 0

theorem read (x y) (e : (residual G N).Adj x y) (ne : p.region x ≠ p.region y)
    (a : p.up (p.region x) = p.region y) :
    p.seam (p.region x) = p.label x + p.label y := by
  have h : ∃ b, p.readings (p.region x) b := ⟨_,x,y,e,rfl,a.symm,rfl⟩
  unfold seam
  rw [dite_eq_left h]
  obtain ⟨u,v,k,hx,hy,b⟩ := h.choose_spec
  exact b.trans (p.agree _ _ _ _ k e hx (hy.trans a)
    (by rw [hx,hy,a]; exact ne))

open scoped Classical in
def phase (i : I) : F2 :=
  if h : p.up i = i then 0 else 1 + p.seam i + phase (p.up i)
termination_by p.depth i
decreasing_by exact p.order i h

def colour (x : V) := p.label x + p.phase (p.region x)

theorem cross (x y) (e : (residual G N).Adj x y) (ne : p.region x ≠ p.region y)
    (a : p.up (p.region x) = p.region y) : p.colour x ≠ p.colour y := by
  have n : p.up (p.region x) ≠ p.region x := fun k => ne (k.symm.trans a)
  unfold colour
  rw [phase, dite_eq_right n,p.read x y e ne a,a]
  exact (by decide +kernel : ∀ l r b : F2, l + (1 + (l+r) + b) ≠ r+b) _ _ _

theorem reconstruct (change : PairingChange G N) : State G N p.colour := by
  refine ⟨change.sub,change.unique,?_⟩
  intro x y g h
  have e : (residual G N).Adj x y := ⟨g,h⟩
  by_cases a : p.region x = p.region y
  · simpa only [colour,a,ne_eq,add_left_inj] using p.localSign _ _ e a
  exact (p.adjoining _ _ e a).elim (p.cross _ _ e a)
    (fun z => (p.cross _ _ e.symm (Ne.symm a) z).symm)

variable [Fintype V] (b : Batch G M K)

/-- The new colours, compatibility with all old observations and
strict descent follow from the same labelled decomposition. -/
theorem advance (s : State G M q) (j : Relay G b.result I) :
    State G b.result j.colour ∧ Compatible G M b.result q ∧ rank b.result < rank M :=
  let t := j.reconstruct (b.move s).toPairingChange
  ⟨t,b.joint s t⟩

theorem close [DecidableEq V] [DecidableRel G.Adj] (cubic : HasCubicIncidentEdgeTriples G)
    (s : State G M q) (j : Relay G b.result I)
    (cover : ∀ x, Free M x → b.active x) :
    TaitColorable G ∧ Compatible G M b.result q ∧ rank b.result < rank M := by
  classical
  obtain ⟨t,h⟩ := advance b s j
  refine ⟨terminal cubic t ?_,h⟩
  intro x f
  obtain ⟨k,d⟩ := (b.free_iff x).mp f
  exact d (cover x k)

end Relay
end
end FourColor.Augment
