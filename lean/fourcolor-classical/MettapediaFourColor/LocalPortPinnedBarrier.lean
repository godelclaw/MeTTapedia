import MettapediaFourColor.LocalPortPinnedFork

/-!
# A separator tied to the untouched terminals
-/
namespace FourColor.Augment.Local.Port.Vertex.Pinned
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W}

open Vertex.Exchange.Star.Double
variable {K L : SimpleGraph W} {i j : Fin 6} {x : W}

def Guard (H : SimpleGraph W) (p : W → Ink) (z : Fin 6 → W) (x : W) :=
  p x = ink 3 ∧ Rays H p x ∧ Anchor H p z x

def Blocks (H : SimpleGraph W) (p : W → Ink) (z : Fin 6 → W) :=
  Cube.Linked H p z ∧ ∀ i, i = 1 ∨ i = 2 →
    ∀ K, Joins H p z i K → ∃ x, K.Reachable (z i) x ∧ Guard H p z x

theorem PairAt.changeField {a : Ink} (pair : PairAt K p x a) (sub : K ≤ H)
    (same : ∀ i, p i = a → q i = a) : PairAt H q x a := by
  obtain ⟨r,s,ne,u,v,c,d⟩ := pair
  exact ⟨r,s,ne,sub u,sub v,same _ c,same _ d⟩

theorem join (l : Cube.Linked H p z) (pos : i = 1 ∨ i = 2) :
    Joins H p z i (channel H p i) := by
  refine ⟨le_rfl,?_⟩
  rcases pos with rfl|rfl
  · exact l.2
  exact l.1

theorem guard_crossing (disk : Divides H z) (word : p ∘ z = doubleWord)
    (pos : i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 1)
    (one : Joins H p z i K) (two : Joins H (mirror H p z) z j L) :
    ∃ x, K.Reachable (z i) x ∧ L.Reachable (z j) x ∧ Guard H p z x := by
  have ci : doubleWord i = ink 1 ∨ doubleWord i = ink 2 := by
    rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  have cj : doubleWord j = ink 1 ∨ doubleWord j = ink 2 := by
    rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  obtain ⟨x,a,b,c,d,e,f⟩ := crossing disk word (at_rim word) pos one two
    (fun _ => (at_colour ci).symm) (fun _ => (at_colour cj).symm)
  have h := e.changeField (q := p) one.subgraph fun _ u => u
  have k := f.changeField (q := p) two.subgraph fun _ u => (at_colour cj).mp u
  refine ⟨x,a,b,c,?_,(fixed c).mp d⟩
  rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨h,k⟩
  exact ⟨k,h⟩

theorem barrier (disk : Divides H z) (word : p ∘ z = doubleWord)
    (l : Cube.Linked H p z) (r : Cube.Linked H (mirror H p z) z) :
    Blocks H p z := by
  refine ⟨l,?_⟩
  rintro i (rfl|rfl) K a
  · obtain ⟨x,t,_,g⟩ := guard_crossing disk word (.inl ⟨rfl,rfl⟩) a (join r (.inr rfl))
    exact ⟨x,t,g⟩
  obtain ⟨x,t,_,g⟩ := guard_crossing disk word (.inr ⟨rfl,rfl⟩) a (join r (.inl rfl))
  exact ⟨x,t,g⟩

def Escape (H : SimpleGraph W) (p : W → Ink) (z : Fin 6 → W) :=
  ∃ q, Cube.Two H p q ∧ Chamber.Fill (q ∘ z)

/-- The first phase acts only on the unanchored 0–3 components.
The second is a single switch on the new field. -/
theorem escape (disk : Divides H z) (ok : Vertex.Proper H p) (word : p ∘ z = doubleWord)
    (clear : ¬ Blocks H p z) : Escape H p z := by
  have step {r : W → Ink} (f : Cube.Phase H p r (ink 3))
      (s : r ∘ z = doubleWord) (no : ¬ Cube.Linked H r z) : Escape H p z := by
    obtain ⟨q,⟨a,nz,i,rfl⟩,done⟩ := Cube.direct s no
    refine ⟨_,⟨_,a,r,f,nz,Vertex.flip_proper f.2.1,?_⟩,done⟩
    intro v
    unfold flip
    split <;> simp
  by_cases l : Cube.Linked H p z
  · exact step (mirrored ok z) (at_rim word) fun r => clear (barrier disk word l r)
  exact step ⟨by decide +kernel,ok,fun _ => .inl rfl⟩ word l

end
end FourColor.Augment.Local.Port.Vertex.Pinned
