import MettapediaFourColor.AugmentCut

/-!
# Shared phases for an arbitrary simultaneous matching change

An edge of the new remainder either survived in the old remainder or has
just been released. The former edges determine the components, the latter
the simultaneous tests. Each component carries one bit throughout the
whole GSLT route, including repeated calls on the same component.
-/

namespace FourColor.Augment
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type} (G M N : SimpleGraph V)

def common : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ¬M.Adj u v ∧ ¬N.Adj u v
  symm := ⟨fun _ _ h => ⟨h.1.symm,fun e => h.2.1 e.symm,fun e => h.2.2 e.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

structure PairingChange : Prop where
  sub : N ≤ G
  unique : ∀ ⦃x y z⦄, N.Adj x y → N.Adj x z → y = z

structure Move : Prop extends PairingChange G N where
  keep : ∀ x, Free N x → Free M x
  gain : ∃ x, Free M x ∧ ¬Free N x

variable [Fintype V]

def releases : List (Layer.Query V) :=
  ((Finset.univ.filter fun p : V × V => M.Adj p.1 p.2 ∧ ¬ N.Adj p.1 p.2).toList).map
    fun p => ⟨p.1,p.2,false⟩

theorem mem_release (a : Layer.Query V) :
    a ∈ releases M N ↔ M.Adj a.x a.y ∧ ¬ N.Adj a.x a.y ∧ a.equal = false := by
  cases a
  simp [releases, and_assoc,eq_comm]

def Compatible (q : V → F2) :=
  ∃ f, Layer.answers (common G M N) (fun _ => 0) q f (releases M N)

variable {G M N} {q : V → F2}

theorem exact_repair (s : State G M q) (m : PairingChange G N) :
    Compatible G M N q ↔ ∃ r, State G N r := by
  let K := common G M N
  have base : Layer.Alternates K (fun _ => 0) q :=
    fun _ _ h => s.signs h.1.1 h.1.2.1
  unfold Compatible
  rw [Layer.joint K _ q base]
  constructor
  · rintro ⟨r,old,new⟩
    refine ⟨r,m.sub,m.unique,?_⟩
    intro x y g n
    by_cases h : M.Adj x y
    · have a := new ⟨x,y,false⟩ ((mem_release M N _).mpr ⟨h,n,rfl⟩)
      simpa using a
    exact old ⟨⟨g,h,n⟩,rfl⟩
  · rintro ⟨r,t⟩
    refine ⟨r,fun x y h => t.signs h.1.1 h.1.2.2,?_⟩
    intro a ha
    obtain ⟨e,n,b⟩ := (mem_release M N a).mp ha
    simp [b,t.signs (s.sub e) n]

end
end FourColor.Augment
