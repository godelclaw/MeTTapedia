import MettapediaFourColor.LocalPortTrace

/-!
# Certifying an entire closed class with colour names suppressed

A row records all surviving incidences. Renaming is global. For every
row and active pair, a partition witnesses the actual components. The
transition test includes every component, even cycles missing the ports.
The conclusion concerns arbitrary finite walks of named colourings.
-/
namespace FourColor.Augment.Local.Port
open SimpleGraph Mettapedia.GraphTheory.FourColor Slots
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

def Palette (p : Ink → Ink) : Prop :=
  p 0 = 0 ∧ Function.Injective p ∧ Function.Surjective p ∧
  ∀ a b, exchangeInk (p a) (p b) = p (exchangeInk a b)

theorem Palette.comp {p q : Ink → Ink} (π : Palette p) (σ : Palette q) : Palette (p ∘ q) := by
  refine ⟨by simp [π.1,σ.1],π.2.1.comp σ.2.1,π.2.2.1.comp σ.2.2.1,?_⟩
  intro a b
  simp only [Function.comp_apply,π.2.2.2,σ.2.2.2]

variable {V : Type} {G : SimpleGraph V} {x y i j u v r : V}
  {f h : Sym2 V → Ink} {a : Ink} {d e : V → Fin 3 → Ink} {tag : V → V} {height : V → ℕ}
  {c : Chart G} {p : Ink → Ink}

def tint (p : Ink → Ink) (d : V → Fin 3 → Ink) (i : V) (t : Fin 3) := p (d i t)

theorem Partition.tint (z : Partition c x y d a tag height) (π : Palette p) :
    Partition c x y (Port.tint p d) (p a) tag height := by
  unfold Partition Port.tint
  simp only [ne_eq,π.2.1.eq_iff]
  exact z

variable [DecidableEq V]

theorem Update.tint (w : Update x y d e a r tag) (π : Palette p) :
    Update x y (Port.tint p d) (Port.tint p e) (p a) r tag := by
  intro i hi t
  simp only [Port.tint,w i hi t,π.2.2.2,apply_ite p]

variable {S : Type} {table : S → V → Fin 3 → Ink}

def Within (c : Chart G) (x y : V) (table : S → V → Fin 3 → Ink) (f : Sym2 V → Ink) :=
  ∃ s p, Palette p ∧ Shows c x y f (tint p (table s))

def ClosedTable (c : Chart G) (x y : V) (table : S → V → Fin 3 → Ink) :=
  ∀ s a, a ≠ 0 → ∃ tag height, Partition c x y (table s) a tag height ∧
    ∀ r, Interior x y r → ∃ t q, Palette q ∧
      Update x y (table s) (tint q (table t)) a r tag

theorem ClosedTable.next (cl : ClosedTable c x y table) (o : Within c x y table f)
    (m : Move G x y f h) : Within c x y table h := by
  obtain ⟨s,p,π,w⟩ := o
  obtain ⟨b,r,hb⟩ := m
  obtain ⟨a,rfl⟩ := π.2.2.1 b
  obtain ⟨name,rank,z,all⟩ := cl s a (fun e => hb.colour (by rw [e,π.1]))
  obtain ⟨t,q,σ,b⟩ := all _ hb.start
  exact ⟨t,p ∘ q,π.comp σ,(z.tint π).read w hb (b.tint π)⟩

theorem ClosedTable.walk (cl : ClosedTable c x y table) {s : S}
    (init : Shows c x y f (table s)) (path : Walk G x y f h) : Within c x y table h := by
  induction path with
  | refl => exact ⟨s,id,⟨rfl,Function.injective_id,Function.surjective_id,fun _ _ => rfl⟩,init⟩
  | tail _ step ih => exact cl.next ih step

theorem ClosedTable.locked [Fintype V] [DecidableRel G.Adj]
    (cl : ClosedTable c x y table) {s : S}
    (g : Geometry G) (o : Opened G x y f) (init : Shows c x y f (table s))
    (i j : V) (k l : Fin 3) (hi : Interior x y i) (hj : Interior x y j) (ne : i ≠ j)
    (ix : c.port i k = x) (jx : c.port j l = x) (same : ∀ s, table s i k = table s j l) :
    Locked G x y f := by
  intro h w
  have t := preserved o w
  obtain ⟨b,p,_,r⟩ := cl.walk init w
  apply (t.stalled g).mp
  by_contra z
  have xi : G.Adj x i := ix ▸ (incident c i k).symm
  have xj : G.Adj x j := jx ▸ (incident c j l).symm
  apply (t.split g xi xj hi.2.symm hj.2.symm ne).mp z
  have eq := (r i hi k).trans ((congrArg p (same b)).trans (r j hj l).symm)
  rw [ix,jx,Sym2.eq_swap (a := i),Sym2.eq_swap (a := j)] at eq
  exact eq

end FourColor.Augment.Local.Port
