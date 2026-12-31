import MettapediaFourColor.LocalCrossSamples

/-!
# Two stuck openings together separate the terminals

The north cap changes by exchanging 2 and 3. Neither input can be
repaired by a single partial permutation of any kind. Taking the first
input at some vertices and the second in new names at all remaining
vertices gives a proper assignment across the missing edge.
-/
namespace FourColor.Augment.Local.Port.Door.Twins
open SimpleGraph
set_option backward.isDefEq.respectTransparency false
open Node Place
noncomputable section
variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {s o t : V} {u z : W} {p q r : Field (Place V) (Place W)}

structure Row (G : SimpleGraph V) (s t : V) where
  walk : Even G s t
  diff : s ≠ t
  second : V
  near : G.Adj s second
  fold : V → Pocket
  front : fold s = 3
  back : fold t = 5
  inner : fold second = 4
  small : ∀ i, InRow (fold i)
  across : ∀ ⦃i j⦄, G.Adj i j → fold i ≠ fold j ∧ (fold i = 4 ∨ fold j = 4)

theorem Row.ready (a : Row G s t) : Substitute (Table true) (Band G s t) (index a.fold) :=
  distribute _ a.front a.back a.small fun _ _ e => ⟨(a.across e).1,fun _ => (a.across e).2⟩

def row (m : ℕ) : Row (pathGraph (2*m+3)) 0 ⟨2*m+2,by omega⟩ where
  walk := walk_even (k := 2*m+2) (m := m+1) (by omega)
  diff := by simp
  second := ⟨1,by omega⟩
  near := pathGraph_adj.mpr (.inl rfl)
  fold i := if i.val % 2 = 1 then 4 else if i.val = 2*m+2 then 5 else 3
  front := by simp
  back := by simp
  inner := by simp
  small i := by unfold InRow; split_ifs <;> simp
  across := by
    intro i j h
    rw [pathGraph_adj] at h
    split_ifs <;> first | simp; done | omega

def p₀ := init true true
def q₀ : Field Pocket Pocket :=
  ⟨![0,0,1,2,1,3,1,2,0,3],![0,3,1,2,0,2],![0,2,1,3,0,3]⟩
def r₀ : Field Pocket Pocket :=
  ⟨![0,1,1,2,1,3,2,0,0,3],![0,2,2,0,1,3],![0,2,2,3,0,3]⟩

def turn : Perm := Equiv.ofBijective (![1,2,0,3] : C → C)
  ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun i j => (by decide : ∀ a b, (![1,2,0,3] : C → C) a =
      (![1,2,0,3] : C → C) b → a = b) i j,rfl⟩)

set_option synthInstance.maxSize 4096 in
set_option maxSynthPendingDepth 128 in
theorem found :
    Valid (Table true) (Table true) p₀ ∧ Valid (Table true) (Table true) q₀ ∧
    Valid (Table true) (Table true) r₀ ∧
    (∀ i, r₀.stem i = p₀.stem i ∨ r₀.stem i = turn (q₀.stem i)) ∧
    (∀ i, r₀.north i = p₀.north i ∨ r₀.north i = turn (q₀.north i)) ∧
    (∀ i, r₀.south i = p₀.south i ∨ r₀.south i = turn (q₀.south i)) := by
  unfold Valid Core Table Pole
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide

variable (a : Row G s t) (b : Row H u z)

def fill (d : Field Pocket Pocket) := d.pull (index a.fold) (index b.fold)

theorem legal {d : Field Pocket Pocket} (ok : Valid (Table true) (Table true) d) :
    Valid (Band G s t) (Band H u z) (fill a b d) :=
  ⟨ok.1,a.ready ok.2.1,b.ready ok.2.2⟩

theorem stuck₀ : Stuck ((fill a b p₀).all ∘ site s a.second t z) := by
  have eq : (fill a b p₀).all ∘ site s a.second t z = first := by
    funext j
    fin_cases j <;> first | rfl | simp [fill,Field.pull,site,Field.all,index,
      a.front,a.inner,a.back,b.back,first,p₀,init,seed]
  rw [eq]
  exact stuck₁

theorem stuck₃ : Stuck ((fill a b q₀).all ∘ site s a.second t z) := by
  have eq : (fill a b q₀).all ∘ site s a.second t z = other := by
    funext j
    fin_cases j <;> first | rfl | simp [fill,Field.pull,site,Field.all,index,
      a.front,a.inner,a.back,b.back,other,q₀]
  rw [eq]
  exact stuck₂

end

end FourColor.Augment.Local.Port.Door.Twins
