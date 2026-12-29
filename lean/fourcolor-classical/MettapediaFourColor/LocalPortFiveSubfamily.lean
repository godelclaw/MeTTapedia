import MettapediaFourColor.LocalPortFiveOptimal

/-!
# Unselected holes can be kept open

Extend prescribed rim coordinates from a subset to the whole
independent set. A closing edge available on that subset still forces
progress if neither endpoint disappears.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {s t : Finset W} {z : W → Fin 5 → W} {x : W} {p q : W → Ink}

variable [Finite W] [G.LocallyFinite]

theorem extend_rims (d : Triple.Atlas R)
    (five : ∀ x ∈ t, G.degree x = 5) (sep : ∀ x ∈ t, ∀ y ∈ t, ¬G.Adj x y)
    (sub : s ⊆ t) (f : Family R s z) :
    ∃ w, Family R t w ∧ ∀ x ∈ s, w x = z x := by
  classical
  have one (x : W) : ∃ w : Fin 5 → W, (x ∈ t → RimAt R x w) ∧ (x ∈ s → w = z x) := by
    by_cases a : x ∈ s
    · exact ⟨z x,fun _ => f.rim x a,fun _ => rfl⟩
    by_cases b : x ∈ t
    · obtain ⟨y,e⟩ := (G.degree_pos_iff_exists_adj x).mp (by rw [five x b]; decide)
      obtain ⟨w,ok,_⟩ := RimAt.around d.geo (five x b) e
      exact ⟨w,fun _ => ok,fun h => (a h).elim⟩
    exact ⟨fun _ => x,fun h => (b h).elim,fun h => (b (sub h)).elim⟩
  choose w hw using one
  exact ⟨w,⟨fun x hx => (hw x).1 hx,
    fun x hx i hy => sep x hx _ hy (((hw x).1 hx).spoke i)⟩,fun x => (hw x).2⟩

theorem Best.each (b : Best G s p t q) (d : Triple.Atlas R)
    (five : ∀ x ∈ t, G.degree x = 5) (sep : ∀ x ∈ t, ∀ y ∈ t, ¬G.Adj x y)
    {u : Finset W} (sub : u ⊆ t) (f : Family R u z) :
    ∃ r, Vertex.Route (erase G (· ∈ s)) p r ∧ Vertex.Route (erase G (· ∈ t)) q r ∧
      Vertex.Proper (erase G (· ∈ t)) r ∧ ∀ x ∈ u, r (z x 0) = r (z x 2) := by
  obtain ⟨w,fw,h⟩ := extend_rims d five sep sub f
  obtain ⟨r,a,c,e,k⟩ := b.choose fw d
  exact ⟨r,a,c,e,fun x hx => by rw [← h x hx]; exact k x (sub hx)⟩

theorem Best.no_alternate [DecidableEq W] (b : Best G s p t q) (d : Triple.Atlas R)
    (five : ∀ x ∈ t, G.degree x = 5) (sep : ∀ x ∈ t, ∀ y ∈ t, ¬G.Adj x y)
    {n : ℕ} (pos : 0 < n) {l : Fin (2 * n + 1) → W} {h} (r : RimAt R h l) :
    ¬alternate l ⊆ t := by
  intro sub
  have mem (i : Fin (2 * n + 1)) (hi : i.val % 2 = 1) : l i ∈ t :=
    sub ((on_rim r.dist i).mpr hi)
  obtain ⟨z,f,e,tie⟩ := odd_trace d r (fun i hi => five _ (mem i hi))
  obtain ⟨u,_,_,ok,same⟩ := b.each d five sep sub f
  apply ok _ (tie.agree same)
  refine ⟨?_,?_,e.2.2⟩
  · intro a
    refine sep _ a _ (mem (0+1) ?_) (r.edge d.geo.triangular 0)
    rw [Fin.val_add_one,ite_eq_right (by
      intro hx
      have hh := congrArg Fin.val hx
      rw [Fin.val_zero,Fin.val_last] at hh
      omega)]
    simp
  intro a
  let j : Fin (2 * n + 1) := ⟨2 * n - 1,by omega⟩
  have eq : j + 1 = Fin.last (2 * n) := by
    have ne : j ≠ Fin.last (2 * n) := fun hx => by
      have hh := congrArg Fin.val hx
      rw [Fin.val_last] at hh
      dsimp [j] at hh
      omega
    apply Fin.ext
    rw [Fin.val_add_one,ite_eq_right ne,Fin.val_last]
    dsimp [j]; omega
  apply sep _ (mem j (by dsimp [j]; omega)) _ a
  rw [← eq]
  exact r.edge d.geo.triangular _

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads
