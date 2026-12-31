import MettapediaFourColor.HexBeltGeometry

/-!
# Two contractions without assumptions about either cap's interior
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexBelt
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open SimpleGraphDartRotation
variable {W : Type} {H : SimpleGraph W} {K : Set W} {X Y : Fin 6 → W}

def path (X Y : Fin 6 → W) : Set W := {X 0,Y 0,Y 1,Y 2,X 3}
def first (X Y : Fin 6 → W) : Set W := {X 0,Y 5,Y 0,Y 1}
def last (X Y : Fin 6 → W) : Set W := {X 4,Y 2,Y 3,Y 4}

theorem along {a b c d e : W} (ab : H.Adj a b) (bc : H.Adj b c)
    (cd : H.Adj c d) (de : H.Adj d e) (far : ¬ H.Adj a e) :
    Region.Patch H c {a,b,c,d,e} := by
  have ends (i) (t : i ∈ ({a,b,c,d,e} : Set W)) (k : i ∉ Wheel.core H c) : i = a ∨ i = e := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at t
    rcases t with rfl|rfl|rfl|rfl|rfl
    · exact .inl rfl
    · exact (k (.inr bc.symm)).elim
    · exact (k (.inl rfl)).elim
    · exact (k (.inr cd)).elim
    exact .inr rfl
  refine ⟨by simp,?_,?_⟩
  · intro i t k
    rcases ends i t k with rfl|rfl
    · exact ⟨b,by simp,bc.symm,ab.symm⟩
    exact ⟨d,by simp,cd,de⟩
  intro i t k j l q edge
  rcases ends i t k with rfl|rfl <;> rcases ends j l q with rfl|rfl
  exacts [edge.ne rfl,far edge,far edge.symm,edge.ne rfl]

theorem star {a b c d : W} (ca : H.Adj c a) (cb : H.Adj c b) (cd : H.Adj c d) :
    Region.Patch H c {a,b,c,d} := by
  have all (i) (t : i ∈ ({a,b,c,d} : Set W)) : i ∈ Wheel.core H c := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at t
    rcases t with rfl|rfl|rfl|rfl
    exacts [.inr ca,.inr cb,.inl rfl,.inr cd]
  exact ⟨by simp,fun _ e h => (h (all _ e)).elim,fun _ e h => (h (all _ e)).elim⟩

variable (s : Belt H K X Y)
include s

theorem Belt.triangle_patches : Region.Patch H (Y 0) (first X Y) ∧ Region.Patch H (Y 3) (last X Y) ∧
    Disjoint (first X Y) (last X Y) := by
  refine ⟨star ((s.across 0 0).mpr (by decide)).symm (s.outer 5).symm (s.outer 0),
    star ((s.across 4 3).mpr (by decide)).symm (s.outer 2).symm (s.outer 3),?_⟩
  apply Set.disjoint_left.mpr
  intro v hv h
  simp only [first,last,Set.mem_insert_iff,Set.mem_singleton_iff] at hv h
  rcases hv with rfl|rfl|rfl|rfl <;>
    simp [s.inj.eq_iff,s.out.eq_iff,s.ne,fun i j => (s.ne i j).symm] at h

theorem Belt.first_inside {u} (m : u ∈ K) (h : u ∈ first X Y) : u = X 0 := by
  simp only [first,Set.mem_insert_iff,Set.mem_singleton_iff] at h
  rcases h with t|rfl|rfl|rfl
  exacts [t,(s.r _ m).elim,(s.r _ m).elim,(s.r _ m).elim]

theorem Belt.last_inside {u} (m : u ∈ K) (h : u ∈ last X Y) : u = X 4 := by
  simp only [last,Set.mem_insert_iff,Set.mem_singleton_iff] at h
  rcases h with t|rfl|rfl|rfl
  exacts [t,(s.r _ m).elim,(s.r _ m).elim,(s.r _ m).elim]

theorem Belt.path_inside {u} (m : u ∈ K) (h : u ∈ path X Y) : u = X 0 ∨ u = X 3 := by
  simp only [path,Set.mem_insert_iff,Set.mem_singleton_iff] at h
  rcases h with t|rfl|rfl|rfl|t
  exacts [.inl t,(s.r _ m).elim,(s.r _ m).elim,(s.r _ m).elim,.inr t]

end
end FourColor.Augment.Local.Port.Dual.Moment.HexBelt
