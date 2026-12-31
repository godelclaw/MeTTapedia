import MettapediaFourColor.ShoreJoin
import MettapediaFourColor.LocalPortThreeFivesBinary
import MettapediaFourColor.LocalPortBatchRound

/-!
# One colour pairing on each side of an arbitrary cut

A flag gives one of two available names. It is constant along each
whole two-colour component on its side. A collision across the cut
forbids a pair of flags. The two sides can use different pairings.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Shores
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {H : SimpleGraph W} {K : Set W} {p q r : W → Ink} {a b c d : Ink}

open Wheel.Parallel.Ternary.ThreeFives.Binary
open Chamber.Layer.Batch
abbrev Opposed {T : Type} := @Wheel.Parallel.Ternary.ThreeFives.Binary.Clash T

def choice (i d : Ink) (k : Bool) := if k then i + d else i

def offer (K : Set W) (p q : W → Ink) (a b : Ink) (σ : Ink ≃ Ink)
    (i : W) (k : Bool) := if i ∈ K then σ (choice (q i) a k) else choice (p i) b k

def listBan (H : SimpleGraph W) (L : W → Bool → Ink) : Ban W := fun x y =>
  H.Adj x.1 y.1 ∧ L x.1 x.2 = L y.1 y.2

theorem lists [Finite W] (L : W → Bool → Ink) :
    (∃ r, Vertex.Proper H r ∧ ∀ i, ∃ t, L i t = r i) ↔ ¬ Opposed (listBan H L) := by
  rw [← satisfiable]
  constructor
  · rintro ⟨r,h,m⟩
    choose c k using m
    exact ⟨c,fun i j bad => h bad.1 ((k i).symm.trans (bad.2.trans (k j)))⟩
  rintro ⟨c,h⟩
  exact ⟨fun i => L i (c i),fun i j e eq => h i j ⟨e,eq⟩,fun i => ⟨c i,rfl⟩⟩

abbrev onPart (K : Set W) (p : W → Ink) (i : K) := p i

theorem local_iff : Vertex.Proper (H.induce K) (onPart K p) ↔ ColourOn H K p :=
  ⟨fun h i j u v e => h (i := ⟨i,u⟩) (j := ⟨j,v⟩) e,
   fun h i j e => h i.property j.property e⟩

theorem options {i d t : Ink} :
    (∃ k, choice i d k = t) ↔ i = t ∨ i + d = t := by
  simp [choice]

def Both (H : SimpleGraph W) (K : Set W) (p q : W → Ink) (a b : Ink) (σ : Ink ≃ Ink) :=
  ∃ r, Vertex.Proper H r ∧
    Round (H.induce K) (onPart K q) (onPart K (σ.symm ∘ r)) a ∧
    Round (H.induce Kᶜ) (onPart Kᶜ p) (onPart Kᶜ r) b

variable {σ : Ink ≃ Ink}

theorem exact_round [Finite W] (l : ColourOn H K q) (r : ColourOn H Kᶜ p)
    (u : a ≠ 0) (v : b ≠ 0) :
    Both H K p q a b σ ↔ ¬ Opposed (listBan H (offer K p q a b σ)) := by
  rw [← lists]
  constructor
  · rintro ⟨s,h,L,R⟩
    refine ⟨s,h,fun i => ?_⟩
    by_cases w : i ∈ K
    · obtain ⟨k,e⟩ := options.mpr (L.step ⟨i,w⟩)
      exact ⟨k,by rw [offer,ite_eq_left w]; exact σ.eq_symm_apply.mp e⟩
    obtain ⟨k,e⟩ := options.mpr (R.step ⟨i,w⟩)
    exact ⟨k,by rw [offer,ite_eq_right w]; exact e⟩
  rintro ⟨s,h,m⟩
  refine ⟨s,h,⟨u,local_iff.mpr l,fun _ _ e eq =>
    h e (σ.symm.injective eq),?_⟩,⟨v,local_iff.mpr r,fun _ _ e => h e,?_⟩⟩
  · rintro ⟨i,w⟩
    obtain ⟨k,e⟩ := m i
    rw [offer,ite_eq_left w] at e
    exact options.mp ⟨k,σ.eq_symm_apply.mpr e⟩
  rintro ⟨i,w⟩
  obtain ⟨k,e⟩ := m i
  rw [offer,ite_eq_right (show i ∉ K from w)] at e
  exact options.mp ⟨k,e⟩

theorem Both.routes [Finite W] (ok : Both H K p q a b σ) :
    ∃ r, Vertex.Proper H r ∧
      Vertex.Route (H.induce K) (onPart K q) (onPart K (σ.symm ∘ r)) ∧
      Vertex.Route (H.induce Kᶜ) (onPart Kᶜ p) (onPart Kᶜ r) := by
  obtain ⟨s,h,l,r⟩ := ok
  exact ⟨s,h,l.route,r.route⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Shores
