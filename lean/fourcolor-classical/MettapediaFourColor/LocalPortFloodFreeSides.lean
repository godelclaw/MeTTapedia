import MettapediaFourColor.LocalPortFloodWheelFields

/-!
# An ordered set of anchors has two distinct unshared flanks
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

variable {k : ℕ} [NeZero k] {T : Fin k → Prop} {h : Fin k → ℕ}
  {A : Finset (Fin k)} {a b i : Fin k}

def FreeSide (A : Finset (Fin k)) (a i : Fin k) :=
  a ∈ A ∧ Near a i ∧ ∀ b ∈ A, Near b i → b = a

theorem FreeSide.insert (s : FreeSide A b i) (off : ¬Near a i) :
    FreeSide (insert a A) b i := by
  refine ⟨Finset.mem_insert_of_mem s.1, s.2.1, ?_⟩
  intro j m e
  rcases Finset.mem_insert.mp m with rfl|n
  · exact (off e).elim
  exact s.2.2 _ n e

/-- Two open ends, at different anchors unless only one is left.
Deleting the least anchor can hide at most one old end upon return. -/
theorem ends (sides : Flanks T) (ord : Order T h)
    (sub : ∀ a ∈ A, T a) (inh : A.Nonempty) :
    ∃ a b i j, FreeSide A a i ∧ FreeSide A b j ∧ i ≠ j ∧
      (a ≠ b ∨ ∀ t ∈ A, t = a) := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    obtain ⟨a,m,first⟩ := Finset.exists_min_image A h inh
    have pin := sub _ m
    obtain ⟨i,j,n,f,g,_⟩ := sides a pin
    by_cases non : (A.erase a).Nonempty
    case neg =>
      have unit (t) (l : t ∈ A) : t = a :=
        Classical.byContradiction fun v => non ⟨_,Finset.mem_erase.mpr ⟨v,l⟩⟩
      exact ⟨a,a,i,j,⟨m,f,fun b e _ => unit b e⟩,⟨m,g,fun b e _ => unit b e⟩,n,.inr unit⟩
    have only {u} (e : Near a u) (o : ¬Forward T h a u) : FreeSide A a u := by
      refine ⟨m,e,?_⟩
      intro b r t
      by_contra v
      exact o ⟨e,b,sub b r,v,first b r,t⟩
    obtain ⟨u,leaf⟩ : ∃ u, FreeSide A a u := by
      by_cases t : Forward T h a i
      · exact ⟨j,only g fun v => n (ord a pin i j t v)⟩
      exact ⟨i,only f t⟩
    obtain ⟨b,c,v,w,l,r,ne,_⟩ := ih _ (Finset.erase_ssubset m)
      (fun p t => sub _ (Finset.mem_of_mem_erase t)) non
    have link {p t} (e : FreeSide (A.erase a) p t) (s : Near a t) : Forward T h a t := by
      obtain ⟨x,y⟩ := Finset.mem_erase.mp e.1
      exact ⟨s,p,sub _ y,x,first p y,e.2.1⟩
    obtain ⟨p,t,e,off⟩ : ∃ p t, FreeSide (A.erase a) p t ∧ ¬Near a t := by
      by_cases h : Near a v
      · exact ⟨c,w,r,fun u => ne (ord a pin _ _ (link l h) (link r u))⟩
      exact ⟨b,v,l,h⟩
    have s := e.insert off
    rw [Finset.insert_erase m] at s
    exact ⟨a,p,u,t,leaf,s,fun v => off (v ▸ leaf.2.1),.inl (Finset.mem_erase.mp e.1).1.symm⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
