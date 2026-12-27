import MettapediaFourColor.LocalPortFloodLaunch

/-!
# A single shared boundary colouring from the order on the holes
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
  {a b i : Fin k} {r s v : W}


omit [NeZero k] in
theorem extend_link (net : Linked H K)
    (inside : ∀ i, ∃ t ∈ K, H.Adj (z i) t) (T : Fin k → Prop) :
    Linked H (Support K z T) := by
  intro p same i j l r
  have move {v} (s : v ∈ Support K z T) : ∃ t ∈ K, p v = p t := by
    rcases s with m|⟨b,h,rfl⟩
    · exact ⟨_,m,rfl⟩
    obtain ⟨t,n,e⟩ := inside b
    exact ⟨t,n,same e (.inr ⟨b,h,rfl⟩) (.inl n)⟩
  obtain ⟨u,n,e⟩ := move l
  obtain ⟨v,m,f⟩ := move r
  exact e.trans ((net p (fun _ _ d h c => same d (.inl h) (.inl c)) n m).trans f.symm)

def Touches (T : Fin k → Prop) :=
  ∀ i, ¬T i → ∃ j, T j ∧ Near i j

variable [Fintype W] [H.LocallyFinite] {h : Fin k → ℕ}

theorem Band.supply (g : Band H K z) (pl : Disks H) (con : H.Connected)
    (row : Around H) (dual : Twice H) (sq : Square H) (ac : Across H)
    (low : ∀ i ∈ Ports K, i ∉ Support K z T → H.degree i ≤ 6)
    (net : Linked H K) (inside : ∀ i, ∃ t ∈ K, H.Adj (z i) t)
    (pair : ∀ i ∈ K, ∃ j ∈ K, H.Adj i j)
    (sep : Sparse H z T) (start : Release H K z T)
    (short : Short H K z T) (rank : Order T h) (touch : Touches T) :
    ∃ p, Holds H (Support K z T) (Ports K) p ∧ ∃ c, ∀ i, p (z i) = c ↔ T i := by
  have seed {i} (m : i ∈ K) : Inward H (Ports K) i := by
    obtain ⟨j,n,e⟩ := pair i m
    exact ⟨mt port_iff.mp (not_not.mpr m),j,mt port_iff.mp (not_not.mpr n),e⟩
  have back (a) (s : Pin (Support K z T) (Ports K) a) :
      ∃ w, H.Adj a w ∧ Inward H (Ports K) w := by
    obtain ⟨i,_,rfl⟩ := unpin s
    obtain ⟨t,m,e⟩ := inside i
    exact ⟨t,e,seed m⟩
  obtain ⟨x,m,_⟩ := inside 0
  obtain ⟨p,ok⟩ := fill pl con row dual low (extend_link net inside T) sep.apart
    (seed m) back (g.launch start low) (g.rank sq ac sep short rank)
  have name {j} (t : T j) : p (z j) = p x := ok.2 (g.pinned.mpr t) (.inl m)
  refine ⟨p,ok,p x,fun i => ⟨?_,name⟩⟩
  intro eq
  by_contra no
  obtain ⟨j,t,f⟩ := touch i no
  exact ok.1 (g.edge f) (port_iff.mpr (g.outer _)) (port_iff.mpr (g.outer _))
    (eq.trans (name t).symm)

end Flood

end
end FourColor.Augment.Local.Port.Height
