import MettapediaFourColor.LocalPortTurnRuns

/-!
# Bounding curvature by the number of boundary roots

Mark enough exposed vertices to reach the region. Deleting a mark x
reveals at most one new root per run along its rim. This costs exactly
the increment at x. There is no assumption that the region is a disc.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature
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
  {t s u : Finset W} {h x y : W} {p q r : W → Ink}

def Border (G : SimpleGraph W) (s : Finset W) (x : W) :=
  ∃ z, G.Adj x z ∧ z ∉ s

structure Roots (G : SimpleGraph W) (s a : Finset W) : Prop where
  sub : a ⊆ s
  out : ∀ i ∈ a, Border G s i
  cover : ∀ b : Finset W, a ⊆ b →
    (∀ i ∈ b, ∀ j ∈ s, G.Adj i j → j ∈ b) → s ⊆ b

variable [DecidableEq W] {a b : Finset W}

theorem runs_erase (R : Data G) (s : Finset W) (x : W) :
    starts R (s.erase x) x = starts R s x := by
  ext i
  rw [mem_starts,mem_starts]
  constructor
  · rintro ⟨m,z,c,h⟩
    exact ⟨Finset.mem_of_mem_erase m,z,c,fun k =>
      h (Finset.mem_erase.mpr ⟨c.2.1.ne.symm,k⟩)⟩
  rintro ⟨m,z,c,h⟩
  exact ⟨Finset.mem_erase.mpr ⟨c.1.ne.symm,m⟩,z,c,fun k => h (Finset.mem_of_mem_erase k)⟩

variable [G.LocallyFinite] [Finite W] (geo : WheelGeometricDomain.Data R)
include geo

theorem reach_row (e : Border G s x) (m : starts R s x ⊆ b)
    (step : ∀ i ∈ b, ∀ j ∈ s.erase x, G.Adj i j → j ∈ b) :
    spokesIn G s x ⊆ b := by
  obtain ⟨u,n,j⟩ := e
  have count := geo.minimum_degree x
  have : NeZero (G.degree x) := ⟨by omega⟩
  obtain ⟨r,o,a⟩ := RimAt.around geo rfl n
  have along (k : ℕ) (h : k < G.degree x) (t : r ⟨k,h⟩ ∈ s) : r ⟨k,h⟩ ∈ b := by
    induction k with
    | zero => exact (j (a ▸ (show r 0 ∈ s from t))).elim
    | succ k ih =>
      let i : Fin (G.degree x) := ⟨k,by omega⟩
      have inc : i + 1 = ⟨k+1,h⟩ := by
        apply Fin.ext
        simp [i,Fin.val_add,Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt (by omega : 1 < G.degree x)]
      rw [← inc] at t ⊢
      by_cases k : r i ∈ s
      · exact step _ (ih _ k) _ (Finset.mem_erase.mpr ⟨(o.spoke _).ne.symm,t⟩)
          (o.edge geo.triangular _)
      exact m (mem_starts.mpr ⟨t,_,o.order i,k⟩)
  intro v hv
  obtain ⟨l,rfl⟩ := o.covers (mem_spokesIn.mp hv).2
  exact along l.val l.isLt (mem_spokesIn.mp hv).1

theorem Roots.remove (k : Roots G s a) (m : x ∈ a) :
    Roots G (s.erase x) (a.erase x ∪ starts R s x) where
  sub := by
    rw [← runs_erase R s x]
    exact Finset.union_subset (Finset.erase_subset_erase _ k.sub) (fun _ z => (mem_starts.mp z).1)
  out := by
    intro i hi
    rcases Finset.mem_union.mp hi with z|z
    · obtain ⟨v,e,h⟩ := k.out _ (Finset.mem_of_mem_erase z)
      exact ⟨_,e,fun n => h (Finset.mem_of_mem_erase n)⟩
    obtain ⟨_,_,e,_⟩ := mem_starts.mp z
    exact ⟨x,e.1.symm,Finset.notMem_erase _ _⟩
  cover := by
    intro b sub step
    have row := reach_row geo (k.out x m) ((Finset.union_subset_iff.mp sub).2) step
    have all : s ⊆ Insert.insert x b := by
      apply k.cover
      · intro i mi
        by_cases f : i = x
        · exact Finset.mem_insert.mpr (.inl f)
        exact Finset.mem_insert_of_mem (sub (Finset.mem_union.mpr
          (.inl (Finset.mem_erase.mpr ⟨f,mi⟩))))
      intro i mi j mj ij
      by_cases f : j = x
      · exact Finset.mem_insert.mpr (.inl f)
      apply Finset.mem_insert_of_mem
      rcases Finset.mem_insert.mp mi with rfl|z
      · exact row (mem_spokesIn.mpr ⟨mj,ij⟩)
      exact step _ z _ (Finset.mem_erase.mpr ⟨f,mj⟩) ij
    intro i mi
    obtain ⟨h,n⟩ := Finset.mem_erase.mp mi
    exact (Finset.mem_insert.mp (all n)).resolve_left h

omit [DecidableEq W] in
theorem Roots.bound (k : Roots G s a) : total G s ≤ 6 * (a.card : ℤ) := by
  classical
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    rcases a.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · have h := k.cover ∅ (by simp) (by simp)
      rw [Finset.subset_empty.mp h]
      simp [total]
    have m := k.sub hx
    have step := ih _ (Finset.erase_ssubset m) (k.remove geo hx)
    have update := add geo (Finset.notMem_erase x s)
    rw [Finset.insert_erase m,runs_erase] at update
    have u := Finset.card_union_le (a.erase x) (starts R s x)
    rw [Finset.card_erase_of_mem hx] at u
    have := Finset.card_pos.mpr ⟨_,hx⟩
    omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature
