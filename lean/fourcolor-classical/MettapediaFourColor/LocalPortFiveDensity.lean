import MettapediaFourColor.LocalPortFiveForced

/-!
# At least three rim edges survive at every neighbour of a minimum set of holes

Saturate all holes in one exterior orbit. At every hole beside the
chosen hub prescribe the same colour on the two neighbours flanking
the hub. The product law supplies these ties simultaneously. The hub
must retain access to three different colours, but each hole removes
two possible changes around its rim.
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
  {t s : Finset W} {z : W → Fin 5 → W} {h : W} {p q : W → Ink}
  {n : ℕ} [NeZero n] {l : Fin n → W}

def onRim [DecidableEq W] (l : Fin n → W) (t : Finset W) :=
  Finset.univ.filter fun i => l i ∈ t

variable [Finite W] [G.LocallyFinite]

theorem coordinate (d : Triple.Atlas R) (r : RimAt R h l)
    (five : ∀ x ∈ t, G.degree x = 5) (sep : ∀ x ∈ t, ∀ y ∈ t, ¬G.Adj x y) :
    ∃ z, Family R t z ∧ ∀ i, l (i + 1) ∈ t →
      z (l (i + 1)) 0 = l (i + 1 + 1) ∧ z (l (i + 1)) 1 = h ∧ z (l (i + 1)) 2 = l i := by
  classical
  have one (x) : ∃ v, x ∈ t → G.Adj x v ∧ ∀ i, x = l i → v = l (i + 1) := by
    by_cases inRim : ∃ i, x = l i
    · obtain ⟨i,rfl⟩ := inRim
      exact ⟨_,fun _ => ⟨r.edge d.geo.triangular i,fun j eq => by rw [r.dist eq]⟩⟩
    by_cases m : x ∈ t
    · obtain ⟨v,e⟩ := (G.degree_pos_iff_exists_adj x).mp (by rw [five x m]; decide)
      exact ⟨v,fun _ => ⟨e,fun i eq => (inRim ⟨i,eq⟩).elim⟩⟩
    exact ⟨x,fun a => (m a).elim⟩
  choose a start using one
  obtain ⟨z,f,b⟩ := family d.geo five sep a (fun x hx => (start x hx).1)
  refine ⟨z,f,?_⟩
  intro i m
  have j := f.rim _ m
  have e := (b _ m).trans ((start _ m).2 (i + 1) rfl)
  have c := Corner.rotate R d.geo.triangular (Corner.rotate R d.geo.triangular (r.order (i + 1)))
  have mid : z (l (i + 1)) 1 = h := by
    have o : Corner R (l (i + 1)) (z (l (i + 1)) 1) (z (l (i + 1)) 0) := j.order 0
    rw [e] at o
    exact corner_left_unique o c
  have o : Corner R (l (i + 1)) (z (l (i + 1)) 2) (z (l (i + 1)) 1) := j.order 1
  rw [mid] at o
  exact ⟨e,mid,corner_left_unique o (Corner.rotate R d.geo.triangular (r.order i))⟩

variable [DecidableEq W]

theorem density (d : Triple.Atlas R) (r : RimAt R h l)
    (five : ∀ x ∈ t, G.degree x = 5) (sep : ∀ x ∈ t, ∀ y ∈ t, ¬G.Adj x y)
    (ok : Vertex.Proper (erase G (· ∈ t)) p) (dead : ¬Fill G t p)
    (size : 3 ≤ n) : 2 * (onRim l t).card + 3 ≤ n := by
  by_cases ne : (onRim l t).Nonempty
  case neg => simpa [Finset.not_nonempty_iff_eq_empty.mp ne] using size
  obtain ⟨i,hi⟩ := ne
  obtain ⟨z,f,read⟩ := coordinate d r five sep
  obtain ⟨q,w,_,ties⟩ := (f.select d ok).resolve_left dead
  apply places (q ∘ l) _ (q h)
  · intro j a b
    exact sep _ (Finset.mem_filter.mp a).2 _ (Finset.mem_filter.mp b).2 (r.edge d.geo.triangular j)
  · intro j a
    have m := (Finset.mem_filter.mp a).2
    obtain ⟨v,_,u⟩ := read j m
    simpa only [v,u,Function.comp_apply] using (ties _ m).symm
  intro c other
  have m : l i ∈ t := (Finset.mem_filter.mp hi).2
  have mid : z (l i) 1 = h := by
    simpa only [sub_add_cancel] using (read (i-1) (by rwa [sub_add_cancel])).2.1
  have found := f.forced ok dead _ m w (ties _ m) c (by rwa [mid])
  rw [mid] at found
  obtain ⟨v,e,hv⟩ := found
  obtain ⟨j,rfl⟩ := r.covers e.2.2
  exact ⟨j,fun hj => e.2.1 (Finset.mem_filter.mp hj).2,hv⟩

theorem restore_dense (d : Triple.Atlas R) (r : RimAt R h l)
    (five : ∀ x ∈ t, G.degree x = 5) (sep : ∀ x ∈ t, ∀ y ∈ t, ¬G.Adj x y)
    (ok : Vertex.Proper (erase G (· ∈ t)) p) (size : 3 ≤ n)
    (crowded : n < 2 * (onRim l t).card + 3) : Fill G t p :=
  of_not_not fun dead => crowded.not_ge (density d r five sep ok dead size)

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads
