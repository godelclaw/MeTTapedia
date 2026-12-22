import MettapediaFourColor.AugmentTait
import MettapediaFourColor.LocalSingle
import MettapediaFourColor.LocalThread

/-!
# A change of missing edge with the matching held fixed

A walk in the complement between the two exceptional vertices would
remove the defect entirely. Otherwise a walk on each side moves the
defect to another edge joining those sides.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {V : Type} {G H : SimpleGraph V} {x y u v : V}
  {a : Ink} {f k l : Sym2 V → Ink}

abbrev tracks (G : SimpleGraph V) (f : Sym2 V → Ink) (a : Ink) := G \ inkPair G f a

theorem on_track (e : G.Adj x y) :
    (tracks G f a).Adj x y ↔ f s(x,y) ≠ 0 ∧ f s(x,y) ≠ a := by
  simp [tracks,inkPair,e]

theorem closed_add {r : Sym2 V → Ink} (s : Single G x y f)
    (b : Boundary G r (pin x a + pin x a)) : Boundary G (f + r) 0 := by
  have t : Boundary G f 0 := s.sum
  have e : pin x a + pin x a = 0 := funext fun _ => ink_twice _
  simpa only [e,add_zero] using t.add b

theorem Thread.allowed (t : Thread G (tracks G f a) u v a k)
    {i j : V} (h : G.Adj i j) :
    k s(i,j) = 0 ∨ k s(i,j) = a ∧ f s(i,j) ≠ 0 ∧ f s(i,j) ≠ a :=
  (t.support i j).imp_right fun r => ⟨r.1,(on_track h).mp r.2.1⟩

theorem Thread.off (t : Thread G H u v a k) {i j : V} (b : ¬ H.Reachable u i) :
    k s(i,j) = 0 := (t.support i j).resolve_right fun r => b r.2.2

def shift (x y u v : V) (a : Ink) (f k l : Sym2 V → Ink) :=
  f + (((pulse x y a + l) + pulse v u a) + k)

variable [Fintype V] [DecidableRel G.Adj]

theorem graph_boundary [DecidableEq V] (g : Geometry G) (b : Boundary G f 0) :
    IsGraphFlow G (fun e => f e.val) := by
  intro i
  obtain ⟨j,k,l,jk,jl,kl,t⟩ := Finset.card_eq_three.mp
    ((G.card_neighborFinset_eq_degree i).trans (g.incidentDegree i))
  have ij : G.Adj i j := by rw [← mem_neighborFinset,t]; simp
  have ik : G.Adj i k := by rw [← mem_neighborFinset,t]; simp
  have il : G.Adj i l := by rw [← mem_neighborFinset,t]; simp
  let r : G.edgeSet := ⟨s(i,j),ij⟩
  let s : G.edgeSet := ⟨s(i,k),ik⟩
  let w : G.edgeSet := ⟨s(i,l),il⟩
  have rs : r ≠ s := fun z => jk (by simpa [r,s,ik.ne] using congrArg Subtype.val z)
  have rw' : r ≠ w := fun z => jl (by simpa [r,w,il.ne] using congrArg Subtype.val z)
  have sw : s ≠ w := fun z => kl (by simpa [s,w,il.ne] using congrArg Subtype.val z)
  have hs : incidentEdgeFinset G i = {r,s,w} := by
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl <;> simp [incidentEdgeFinset,r,s,w]
    · rw [incidentEdgeFinset_card_eq_degree,g.incidentDegree]
      simp [rs,rw',sw]
  rw [vertexKirchhoffSum,hs,Finset.sum_insert (by simp [rs,rw']),Finset.sum_pair sw]
  exact b i j k l ij ik il jk jl kl

theorem Single.apart (g : Geometry G) (s : Single G x y f)
    (nt : ¬TaitColorable G) (az : a ≠ 0) : ¬ (tracks G f a).Reachable x y := by
  classical
  intro p
  obtain ⟨k,t⟩ := thread_of_reachable (H := tracks G f a) g (fun _ _ h => h.1) a p
  have c := closed_add s ((pulse_boundary g s.edge a).next (t.rev p).ends)
  apply nt
  apply (exists_taitEdgeColoring_iff_exists_nowhereZeroFlow_of_degree_eq_three g.incidentDegree).mpr
  refine ⟨_,graph_boundary g c,?_⟩
  rintro ⟨⟨i,j⟩,h⟩
  change G.Adj i j at h
  simp only [Pi.add_apply,pulse]
  split
  next e =>
    have z := (s.zero i j h).mpr e
    have d := (t.allowed h).resolve_right fun b => b.2.1 z
    rwa [d,z,zero_add,add_zero]
  next n =>
    rw [zero_add,Ne,ink_zero]
    rcases t.allowed h with d|⟨d,_,ne⟩
    · exact fun b => n ((s.zero i j h).mp (b.trans d))
    exact fun b => ne (b.trans d)

theorem Single.move (g : Geometry G) (s : Single G x y f)
    (az : a ≠ 0) (e : G.Adj u v) (c : f s(u, v) = a)
    (r : Thread G (tracks G f a) u x a k) (t : Thread G (tracks G f a) y v a l) :
    Single G u v (shift x y u v a f k l) ∧
    tracks G (shift x y u v a f k l) a = tracks G f a := by
  have h := closed_add s ((((pulse_boundary g s.edge a).next t.ends).next
    (pulse_boundary g e.symm a)).next r.ends)
  have val (i j : V) (aij : G.Adj i j) :
      (shift x y u v a f k l s(i,j) = 0 ↔ s(i,j) = s(u,v)) ∧
      ((tracks G (shift x y u v a f k l) a).Adj i j ↔ (tracks G f a).Adj i j) := by
    have b := s.zero i j aij
    have eq : f s(i,j) = a → s(i,j) ≠ s(x,y) :=
      fun z n => az (z.symm.trans (b.mpr n))
    have z : s(i,j) = s(u,v) → f s(i,j) = a := fun e => e.symm ▸ c
    rw [on_track aij,on_track aij]
    simp only [shift,Pi.add_apply,pulse,Sym2.eq_swap (a := v) (b := u)]
    by_cases same : s(i,j) = s(u,v)
    · have d := z same
      have m := (t.allowed aij).resolve_right fun o => o.2.2 d
      have n := (r.allowed aij).resolve_right fun o => o.2.2 d
      rw [ite_eq_right (eq d),ite_eq_left same,d,m,n]; simp [same]
    by_cases old : s(i,j) = s(x,y)
    · have d := b.mpr old
      have m := (t.allowed aij).resolve_right fun o => o.2.1 d
      have n := (r.allowed aij).resolve_right fun o => o.2.1 d
      rw [ite_eq_left old,ite_eq_right same,m,n,d]; simp [az,same]
    have nz : f s(i,j) ≠ 0 := mt b.mp old
    have ok : ∀ i j : Ink, i ≠ 0 → i ≠ j → i + j ≠ 0 ∧ i + j ≠ j := by decide +kernel
    rcases t.allowed aij with m|⟨m,_,d⟩ <;> rcases r.allowed aij with n|⟨n,_,w⟩
    · simp [old,same,nz,m,n]
    · simp [old,same,nz,m,n,w,(ok _ _ nz w).1,(ok _ _ nz w).2]
    · simp [old,same,nz,m,n,d,(ok _ _ nz d).1,(ok _ _ nz d).2]
    · simp [old,same,nz,m,n]
  refine ⟨⟨e,fun i j aij => (val i j aij).1,h⟩,?_⟩
  ext i j
  by_cases aij : G.Adj i j
  · exact (val i j aij).2
  simp [tracks,aij]

end
end FourColor.Augment.Local
