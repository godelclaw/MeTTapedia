import MettapediaFourColor.LocalPortBarrierOdd
import MettapediaFourColor.LocalPortBarrierOmit

/-!
# Lifting the unique crossing

Recover the actual endpoint used by a perfect matching at the
contracted vertex. All other matched edges stay in place.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24FaceOrbitIncidence
open GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {A B C S W : Finset V} {x y z : V} {w : Fin 6 ↪ V} (g : Geometry K)


omit [Fintype V] [DecidableRel K.Adj] in
theorem lift_crossing (hx : x ∈ W)
    (matchable : ∃ M : (shrink K (W.erase x) x).Subgraph, M.IsPerfectMatching) :
    ∃ t ∈ W, ∃ M, OutsidePair K M (W.erase t) := by
  obtain ⟨H,h⟩ := matchable
  let X := {i : V // i ∉ W.erase x}
  let a : X := ⟨x,Finset.notMem_erase _ _⟩
  obtain ⟨b,e,_⟩ := (Subgraph.isPerfectMatching_iff.mp h) a
  have real (u : X) (n : u ≠ a) : u.val ∉ W := by
    exact fun m => u.property (Finset.mem_erase.mpr ⟨fun f => n (Subtype.ext f),m⟩)
  have pick : ∃ t ∈ W, K.Adj t b.val := by
    rcases H.adj_sub e with u|u|u
    · exact ⟨x,hx,u⟩
    · obtain ⟨t,m,k⟩ := u.2.2
      exact ⟨t,(Finset.mem_erase.mp m).2,k.symm⟩
    exact (u.2.1 rfl).elim
  obtain ⟨t,m,k⟩ := pick
  let rep (v : X) := if v = a then t else v.val
  have back (u : X) (n : u ≠ a) : rep u = u.val := ite_eq_right n
  have ta : rep a = t := ite_eq_left rfl
  have inj : Function.Injective rep := by
    intro i j eq
    by_cases ia : i = a
    · subst i
      by_contra aj
      rw [ta,back _ (Ne.symm aj)] at eq
      exact real j (Ne.symm aj) (eq ▸ m)
    by_cases ja : j = a
    · subst j
      rw [ta,back _ ia] at eq
      exact (real i ia (eq.symm ▸ m)).elim
    rw [back _ ia,back _ ja] at eq
    exact Subtype.ext eq
  let f : X ↪ V := ⟨rep,inj⟩
  have root (j : X) (p : H.Adj a j) : K.Adj (rep a) (rep j) := by
    have ne : j ≠ a := fun l => (H.adj_sub p).ne l.symm
    rw [ta,back _ ne,h.1.eq_of_adj_left p e]
    exact k
  refine ⟨t,m,H.spanningCoe.map f,⟨⟨?_,?_⟩,?_,?_⟩⟩
  · intro i j p
    obtain ⟨u,v,c,rfl,rfl⟩ := (map_adj _ _ _ _).mp p
    change K.Adj (rep u) (rep v)
    by_cases l : u = a
    · subst u
      exact root v c
    by_cases r : v = a
    · subst v
      exact (root u c.symm).symm
    rw [back u l,back v r]
    rcases H.adj_sub c with d|d|d
    · exact d
    · exact (l (Subtype.ext d.1)).elim
    exact (r (Subtype.ext d.1)).elim
  · intro i j k p q
    obtain ⟨u,v,c,rfl,rfl⟩ := (map_adj _ _ _ _).mp p
    obtain ⟨w,z,d,eq,rfl⟩ := (map_adj _ _ _ _).mp q
    have := f.injective eq
    subst w
    exact congrArg f (h.1.eq_of_adj_left c d)
  · intro i j p
    obtain ⟨u,v,_,rfl,rfl⟩ := (map_adj _ _ _ _).mp p
    change rep u ∉ W.erase t
    by_cases l : u = a
    · rw [l,ta]
      exact Finset.notMem_erase _ _
    rw [back _ l]
    exact fun h => real u l (Finset.mem_erase.mp h).2
  intro i hi
  have pre : ∃ u, f u = i := by
    by_cases it : i = t
    · exact ⟨a,ta.trans it.symm⟩
    have out : i ∉ W := fun m => hi (Finset.mem_erase.mpr ⟨it,m⟩)
    let u : X := ⟨i,fun m => out (Finset.mem_erase.mp m).2⟩
    exact ⟨u,back u (fun e => out (by rw [show i = x from congrArg Subtype.val e]; exact hx))⟩
  obtain ⟨u,rfl⟩ := pre
  obtain ⟨v,p,_⟩ := (Subgraph.isPerfectMatching_iff.mp h) u
  exact ⟨f v,(map_adj _ _ _ _).mpr ⟨u,v,p,rfl,rfl⟩⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
