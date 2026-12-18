import MettapediaFourColor.AugmentTait
import MettapediaFourColor.LocalMix
import MettapediaFourColor.LocalThread

/-!
# Coloured shores with arbitrarily many ports

A frame enumerates all edges leaving the shore, directed outwards.
The near ends may repeat. Restricting to the vertices of any one
component of a two-colour subgraph gives the same parity identity
as for the whole shore, provided its internal colour edges stay inside.
-/
namespace FourColor.Augment.Local.Rails
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
attribute [local instance] Classical.propDecidable
variable {I V : Type} {G : SimpleGraph V} {f : Sym2 V → Ink}
  {S : V → Prop} {w : Word I}

structure Frame (G : SimpleGraph V) (I : Type) where
  side : V → Prop
  src : Port I → V
  dst : Port I → V
  near : ∀ i, side (src i)
  far : ∀ i, ¬side (dst i)
  edge : ∀ i, G.Adj (src i) (dst i)
  unique : ∀ i j, src i = src j → dst i = dst j → i = j
  cover : ∀ i j, side i → ¬side j → G.Adj i j → ∃ t, src t = i ∧ dst t = j

structure Proper (G : SimpleGraph V) (S : V → Prop) (f : Sym2 V → Ink) : Prop where
  live : ∀ i, S i → ∀ j, G.Adj i j → f s(i, j) ≠ 0
  sum : ∀ i, S i → ∀ j k l, G.Adj i j → G.Adj i k → G.Adj i l →
    j ≠ k → j ≠ l → k ≠ l → f s(i, j) + (f s(i,k) + f s(i,l)) = 0

def Shows (C : Frame G I) (f : Sym2 V → Ink) (w : Word I) :=
  ∀ i, f s(C.src i,C.dst i) = shade (w i)

def Supplies (C : Frame G I) (w : Word I) := ∃ f, Proper G C.side f ∧ Shows C f w

variable {C : Frame G I}

theorem Proper.read (h : Proper G C.side f) : ∃ w, Shows C f w := by
  choose w hw using fun i => dye_exists _ (h.live _ (C.near i) _ (C.edge i))
  exact ⟨w,fun i => (hw i).symm⟩

theorem Frame.inj (C : Frame G I) (i j : Port I) :
    s(C.src i,C.dst i) = s(C.src j,C.dst j) ↔ i = j := by
  refine ⟨fun h => ?_,by rintro rfl; rfl⟩
  rcases Sym2.eq_iff.mp h with e|e
  · exact C.unique _ _ e.1 e.2
  exact (C.far j (e.1 ▸ C.near i)).elim

variable [Fintype V] [DecidableRel G.Adj]

theorem Proper.one (g : Geometry G) (h : Proper G S f) (a : Dye) (i) (d : S i) :
    ∃! j, G.Adj i j ∧ f s(i, j) = shade a := by
  obtain ⟨j,k,l,jk,jl,kl,t⟩ := Finset.card_eq_three.mp
    ((G.card_neighborFinset_eq_degree i).trans (g.incidentDegree i))
  have b : G.Adj i j := by rw [← mem_neighborFinset,t]; simp
  have c : G.Adj i k := by rw [← mem_neighborFinset,t]; simp
  have e : G.Adj i l := by rw [← mem_neighborFinset,t]; simp
  have z := (show ∀ x y z u : Ink, x ≠ 0 → y ≠ 0 → z ≠ 0 → u ≠ 0 →
      x + (y + z) = 0 → (x = u ∨ y = u ∨ z = u) ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z
      by decide +kernel) _ _ _ _ (h.live _ d _ b) (h.live _ d _ c) (h.live _ d _ e)
      (shade_ne a) (h.sum _ d _ _ _ b c e jk jl kl)
  have pick : ∃ j, G.Adj i j ∧ f s(i, j) = shade a :=
    z.1.elim (fun v => ⟨_,b,v⟩) (fun u => u.elim (fun v => ⟨_,c,v⟩) (fun v => ⟨_,e,v⟩))
  obtain ⟨x,hx⟩ := pick
  refine ⟨x,hx,fun y hy => ?_⟩
  have all := list_three g b c e jk jl kl
  rcases all x hx.1 with rfl|rfl|rfl <;> rcases all y hy.1 with rfl|rfl|rfl <;> grind

variable [Fintype I]

def visits (C : Frame G I) (w : Word I) (A : V → Prop) (a : Dye) :=
  Finset.univ.filter fun i => A (C.src i) ∧ w i = a

theorem parity (g : Geometry G) (h : Proper G C.side f) (r : Shows C f w)
    (A : V → Prop) (sub : ∀ i, A i → C.side i) (a : Dye)
    (closed : ∀ i j, A i → C.side j → G.Adj i j → f s(i, j) = shade a → A j) :
    ((visits C w A a).card : F2) = (Finset.univ.filter A).card := by
  classical
  have pick (i : V) : ∃ j, A i → G.Adj i j ∧ f s(i, j) = shade a := by
    by_cases v : A i
    · obtain ⟨j,p,_⟩ := h.one g a i (sub _ v)
      exact ⟨j,fun _ => p⟩
    exact ⟨i,fun u => (v u).elim⟩
  choose t ht using pick
  have same {i j} (u : A i) (e : G.Adj i j) (z : f s(i, j) = shade a) : j = t i :=
    (h.one g a i (sub _ u)).unique ⟨e,z⟩ (ht _ u)
  let B := Finset.univ.filter A
  let D := B.filter fun i => A (t i)
  let E := B.filter fun i => ¬ A (t i)
  have rev (i : V) (u : i ∈ D) : t (t i) = i := by
    obtain ⟨b,v⟩ := Finset.mem_filter.mp u
    have d := ht i (Finset.mem_filter.mp b).2
    exact (same v d.1.symm (by rw [Sym2.eq_swap,d.2])).symm
  have zero : ∑ _ ∈ D, (1 : F2) = 0 := by
    apply Finset.sum_involution (fun i _ => t i)
    · intro i _; exact (by decide +kernel : (1:F2) + 1 = 0)
    · intro i u _
      exact (ht i (Finset.mem_filter.mp (Finset.mem_filter.mp u).1).2).1.ne.symm
    · intro i u
      obtain ⟨b,v⟩ := Finset.mem_filter.mp u
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,v⟩,
        by rw [rev i u]; exact (Finset.mem_filter.mp b).2⟩
    exact rev
  have outside {i} (m : i ∈ visits C w A a) : C.dst i = t (C.src i) :=
    same (Finset.mem_filter.mp m).2.1 (C.edge i) ((r i).trans (congrArg shade
      (Finset.mem_filter.mp m).2.2))
  have bij : (visits C w A a).card = E.card := by
    apply Finset.card_bij (fun i _ => C.src i)
    · intro i m
      have u := (Finset.mem_filter.mp m).2.1
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,u⟩,?_⟩
      rw [← outside m]
      exact fun q => C.far _ (sub _ q)
    · intro i m j n e
      exact C.unique _ _ e (by rw [outside m,outside n,e])
    intro i m
    obtain ⟨b,v⟩ := Finset.mem_filter.mp m
    have u := (Finset.mem_filter.mp b).2
    have l := ht i u
    have away : ¬ C.side (t i) := fun z => v (closed _ _ u z l.1 l.2)
    obtain ⟨j,e,d⟩ := C.cover i (t i) (sub _ u) away l.1
    refine ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.symm ▸ u,shade_inj ?_⟩,e⟩
    rw [← r j,e,d,l.2]
  have totals : D.card + E.card = B.card := Finset.card_filter_add_card_filter_not ..
  have even : (D.card : F2) = 0 := by simpa using zero
  change _ = (B.card : F2)
  rw [← totals,Nat.cast_add,even,zero_add,bij]

end
end FourColor.Augment.Local.Rails
