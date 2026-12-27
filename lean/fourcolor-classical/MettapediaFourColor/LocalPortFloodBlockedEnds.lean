import MettapediaFourColor.LocalPortFloodFreeHot

/-!
# Failure needs two separate contacts with large faces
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

/-- The two pairs use different anchors, different flanks and no
cross incidence. Either position in each pair may meet a large face. -/
def BlockedEnds (H : SimpleGraph W) [H.LocallyFinite] (z : Fin k → W) (T : Fin k → Prop) :=
  ∃ a b i j, T a ∧ T b ∧ ¬T i ∧ ¬T j ∧ a ≠ b ∧ i ≠ j ∧
    Near a i ∧ Near b j ∧ ¬Near b i ∧ ¬Near a j ∧
    (Hot H z a ∨ Hot H z i) ∧ (Hot H z b ∨ Hot H z j)

omit [Fintype W] in
theorem BlockedEnds.two (e : BlockedEnds H z T) :
    ∃ i j, i ≠ j ∧ Hot H z i ∧ Hot H z j := by
  obtain ⟨a,b,i,j,f,g,x,y,n,m,_,_,_,_,h|h,s|s⟩ := e
  · exact ⟨a,b,n,h,s⟩
  · exact ⟨a,j,fun t => y (t ▸ f),h,s⟩
  · exact ⟨i,b,fun t => x (t.symm ▸ g),h,s⟩
  exact ⟨i,j,m,h,s⟩

theorem Band.two_ends_of_cold (g : Band H K z) (row : Around H) (dual : Twice H)
    (ind : ∀ i j, H.Adj (z i) (z j) → Near i j)
    (pins : ∀ i, T i → ¬Hot H z i → Double H K (z i)) (sides : Flanks T)
    (sub : U ⊆ Ports K) (h : Stalled H S₀ U) (gone : ∀ i, ¬T i → z i ∉ U)
    (sparse : Sparse H z T) (apart : Apart H S₀ U) (entry : Entry H S₀ U)
    (quiet : ∀ i ∈ K, ¬OpenAt H S₀ U i)
    (field : FieldOn H (Ports K)) (bad : ¬∃ p, Holds H S₀ U p)
    {f : Fin k → ℕ} (rank : Order T f) :
    BlockedEnds H z T := by
  classical
  let A := Finset.univ.filter (fun a => AtRisk H S₀ U (z a))
  have mem {a} : a ∈ A ↔ AtRisk H S₀ U (z a) := by simp [A]
  have pin (a) (t : a ∈ A) := g.pinned.mp (mem.mp t).1.2
  have up {v} (m : AtRisk H S₀ U v) : ∃ a ∈ A, z a = v := by
    obtain ⟨i,_,rfl⟩ := unpin (show Pin S₀ (Ports K) v from ⟨sub m.1.1,m.1.2⟩)
    exact ⟨_,mem.mpr m,rfl⟩
  have hot {a i} (l : FreeSide A a i) : Hot H z a ∨ Hot H z i :=
    g.free_hot_of_cold row dual ind pins sides sub h gone apart entry quiet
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
  exact ⟨a,b,i,j,pin _ l.1,pin _ r.1,no l,no r,ne,n,l.2.1,r.2.1,
    fun v => ne (l.2.2 b r.1 v).symm,fun v => ne (r.2.2 a l.1 v),hot l,hot r⟩

theorem Band.two_ends (g : Band H K z) (row : Around H) (dual : Twice H)
    (ind : ∀ i j, H.Adj (z i) (z j) → Near i j)
    (pins : ∀ i, T i → Double H K (z i)) (sides : Flanks T)
    (sub : U ⊆ Ports K) (h : Stalled H S₀ U) (gone : ∀ i, ¬T i → z i ∉ U)
    (sparse : Sparse H z T) (apart : Apart H S₀ U) (entry : Entry H S₀ U)
    (quiet : ∀ i ∈ K, ¬OpenAt H S₀ U i)
    (field : FieldOn H (Ports K)) (bad : ¬∃ p, Holds H S₀ U p)
    {f : Fin k → ℕ} (rank : Order T f) :
    BlockedEnds H z T :=
  g.two_ends_of_cold row dual ind (fun i a _ => pins i a) sides sub h gone sparse apart
    entry quiet field bad rank

end Flood

end
end FourColor.Augment.Local.Port.Height
