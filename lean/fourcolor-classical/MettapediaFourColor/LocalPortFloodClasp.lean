import MettapediaFourColor.LocalPortFloodAdjacentLoss

/-!
# A lone seven can close only one gap in the ordered rim
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

variable {k : ℕ} [NeZero k] {K : Set W} {z : Fin k → W} {T : Fin k → Prop}
  {a b i : Fin k} {r s v : W} {U : Finset W} {S : Set W}
variable [H.LocallyFinite] [Fintype W]
local notation "S₀" => Support K z T
local notation "B₀" => watch H S₀ U

/-- This anchor has a flank in common with some other anchor. -/
def SharedFlank (T : Fin k → Prop) (a : Fin k) :=
  ∃ c, T c ∧ c ≠ a ∧ Arc a c

/-- The non-anchor neighbours of v on the rim are exactly two
consecutive flanks of separate anchors. Each of these anchors shares its other flank. -/
def Clasp (H : SimpleGraph W) (z : Fin k → W) (T : Fin k → Prop) (v : W) :=
  ∃ a b i j, T a ∧ T b ∧ ¬T i ∧ ¬T j ∧ a ≠ b ∧ i ≠ j ∧
    Near a i ∧ Near b j ∧ ¬Near b i ∧ ¬Near a j ∧ Near i j ∧
    H.Adj v (z i) ∧ H.Adj v (z j) ∧ SharedFlank T a ∧ SharedFlank T b ∧
    ∀ l, ¬T l → H.Adj v (z l) → l = i ∨ l = j

theorem Band.clasp (g : Band H K z) (row : Around H) (dual : Twice H)
    (ind : ∀ i j, H.Adj (z i) (z j) → Near i j)
    (pins : ∀ i, T i → Double H K (z i)) (sides : Flanks T)
    (sub : U ⊆ Ports K) (h : Stalled H S₀ U) (gone : ∀ i, ¬T i → z i ∉ U)
    (sparse : Sparse H z T) (apart : Apart H S₀ U) (entry : Entry H S₀ U)
    (quiet : ∀ i ∈ K, ¬OpenAt H S₀ U i)
    (field : FieldOn H (Ports K)) (bad : ¬∃ p, Holds H S₀ U p)
    {f : Fin k → ℕ} (rank : Order T f) :
    (∀ i, H.degree (z i) ≤ 6) → Solo H z v → Clasp H z T v := by
  classical
  intro low solo
  let A := Finset.univ.filter (fun a => AtRisk H S₀ U (z a))
  have mem {a} : a ∈ A ↔ AtRisk H S₀ U (z a) := by simp [A]
  have pin (a) (t : a ∈ A) := g.pinned.mp (mem.mp t).1.2
  have up {v} (m : AtRisk H S₀ U v) : ∃ a ∈ A, z a = v := by
    obtain ⟨i,_,rfl⟩ := unpin (show Pin S₀ (Ports K) v from ⟨sub m.1.1,m.1.2⟩)
    exact ⟨_,mem.mpr m,rfl⟩
  have hot {a i} (l : FreeSide A a i) :
      v ∈ U ∧ v ∉ S₀ ∧ Bill H U v (z a) (z i) :=
    g.free_loss row dual ind pins sides sub h gone apart entry quiet (low a) solo
      (mem.mp l.1) l.2.1 (fun _ m e => l.2.2 _ (mem.mpr m) e)
  have no {a i} (l : FreeSide A a i) (t : T i) : False :=
    sparse a (pin a l.1) i t (g.edge l.2.1)
  have non : A.Nonempty := by
    by_contra v
    apply bad
    apply field.isolate sub apart
    rintro ⟨_,m⟩
    obtain ⟨i,n,_⟩ := up m
    exact v ⟨i,n⟩
  obtain ⟨a,b,i,j,l,r,n,m⟩ := ends sides rank pin non
  have ne : a ≠ b := by
    rcases m with e|e
    · exact e
    apply False.elim
    apply bad
    apply field.one_pin sub apart (v := z a)
    intro w t
    obtain ⟨k,s,rfl⟩ := up t
    exact congrArg z (e k s)
  have bi : ¬Near b i := fun t => ne (l.2.2 b r.1 t).symm
  have aj : ¬Near a j := fun t => ne (r.2.2 a l.1 t)
  obtain ⟨alive,off,left⟩ := hot l
  obtain ⟨loss,adj⟩ := left.adjacent (hot r).2.2 h alive off solo.1 (mem.mp l.1).1
    (mem.mp r.1).1 (g.inj.ne ne) (g.inj.ne n) (mt (ind _ _) aj) (mt (ind _ _) bi)
  have shared {a b i j} (l : FreeSide A a i) (r : FreeSide A b j) (ne : a ≠ b)
      (loss : PairLoss H U v (z i) (z j)) : SharedFlank T a := by
    obtain ⟨x,y,xy,ax,ay,_⟩ := sides a (pin a l.1)
    obtain ⟨t,at',ti⟩ : ∃ t, Near a t ∧ t ≠ i := by
      by_cases xi : x = i
      · exact ⟨y,ay,xi ▸ xy.symm⟩
      exact ⟨x,ax,xi⟩
    by_contra absent
    have other : FreeSide A a t := by
      refine ⟨l.1,at',fun c m adj => ?_⟩
      exact Classical.byContradiction fun diff => absent ⟨c,pin _ m,diff,t,at',adj⟩
    have bt : ¬Near b t := fun k => ne (other.2.2 b r.1 k).symm
    have aj' : ¬Near a j := fun k => ne (r.2.2 a l.1 k)
    have tj : t ≠ j := by rintro rfl; exact bt r.2.1
    have w := (hot other).2.2.adjacent (hot r).2.2 h alive off solo.1 (mem.mp l.1).1
      (mem.mp r.1).1 (g.inj.ne ne) (g.inj.ne tj) (mt (ind _ _) aj') (mt (ind _ _) bt)
    exact (loss.fixed h alive off solo.1 w.1.2.1 (gone t (no other))).elim
      (g.inj.ne ti) (g.inj.ne tj)
  refine ⟨a,b,i,j,pin _ l.1,pin _ r.1,no l,no r,ne,n,l.2.1,r.2.1,bi,aj,ind i j adj,
    loss.2.1,loss.2.2.1,shared l r ne loss,shared r l ne.symm
      ⟨loss.1.symm,loss.2.2.1,loss.2.1,loss.2.2.2.2,loss.2.2.2.1⟩,?_⟩
  intro t off' e
  exact (loss.fixed h alive off solo.1 e (gone t off')).imp (fun v => g.inj v) (fun v => g.inj v)

end Flood

end
end FourColor.Augment.Local.Port.Height
