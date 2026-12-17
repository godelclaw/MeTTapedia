import MettapediaFourColor.LocalCubeLock
import MettapediaFourColor.LocalSpatial

/-!
# An easier maximum cut on the same dodecahedron

For fixed signs one can grow any prescribed larger legal matching
strictly, one edge per move. The key distinction is whether the compulsory
matching at the chosen cut extends to a perfect one.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem grow {V : Type} [Fintype V] {G M N : SimpleGraph V} {q : V → F2}
    (m : State G M q) (n : State G N q) (sub : M ≤ N) :
    StrictPath (Both G 1 1) (now m) (now n) := by
  classical
  generalize eq : size N = k
  induction k using Nat.strong_induction_on generalizing N with
  | h k ih =>
    by_cases b : N ≤ M
    · have h := le_antisymm b sub
      subst N
      exact .refl
    have d : ∃ i j, N.Adj i j ∧ ¬M.Adj i j := by
      by_contra! h
      exact b (fun _ _ => h _ _)
    obtain ⟨i,j,a,e⟩ := d
    obtain ⟨B,t,l,r,v,f,g⟩ := discard n a e m
    have r' : B < N := lt_of_le_not_ge l (fun s => r _ (s a))
    have step : Leg (Both G 1 1) (now t) (now n) := by
      refine ⟨{s(i,j)},⟨by simp [Width],i,?_⟩,?_⟩
      · intro x y w
        have h := (dist_eq_one_iff_adj.mpr (n.sub a)).le
        rcases Sym2.eq_iff.mp (Finset.mem_singleton.mp w) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [h]
      · rintro x y (⟨z,o⟩|⟨z,o⟩)
        · exact (o (l z)).elim
        exact Finset.mem_singleton.mpr (f _ _ z o)
    have h := ih _ ((size_strict r').trans_eq eq) t (fun i j a => g _ _ a (sub a)) rfl
    exact .tail h ⟨step,show rank N < rank B by omega⟩

namespace Dod
open TwoCellCycleObstruction

def other (x : V) : F2 := if x ∈ ([1,3,6,9,10,12,14,15,17,19] : List V) then 1 else 0

def mate : V → V := ![1,0,6,19,5,4,2,8,7,10,9,18,13,12,15,14,17,16,11,3]

theorem other_peak : Peak graph other :=
  upper other [(3,19),(4,5),(7,8),(9,10),(11,18),(14,15)] rfl (by decide +kernel)

theorem inverse : ∀ i, mate (mate i) = i := by decide +kernel

def finish : SimpleGraph V where
  Adj i j := mate i = j
  symm := ⟨fun i j e => e ▸ inverse i⟩
  loopless := ⟨by change ∀ i, mate i ≠ i; decide +kernel⟩

theorem done : ∀ i, ¬Free finish i := fun i f => f (mate i) rfl

theorem path : State graph finish other := by
  constructor
  · have sub : ∀ i, graph.Adj i (mate i) := by decide +kernel
    intro i j e
    change mate i = j at e
    exact e ▸ sub i
  · intro i j k e f
    exact (show mate i = j from e).symm.trans f
  intro i j a n h
  have t : ∀ z ∈ cables, other z.1 = other z.2 → mate z.1 = z.2 := by decide +kernel
  obtain ⟨w,r,e⟩ := List.mem_map.mp (listed _ _ a)
  change s(w.1, w.2) = s(i, j) at e
  rcases Sym2.eq_iff.mp e with ⟨b,c⟩|⟨b,c⟩
  · subst i j
    exact n (t w r h)
  subst i j
  exact n (Adj.symm (G := finish) (t w r h.symm))

theorem cheap (g : Geometry graph) :
    StrictPath (Both graph 1 1) (now (base (other_peak.stable g))) (now path) :=
  grow _ _ (forced path)

end Dod
end
end FourColor.Augment.Local
