import MettapediaFourColor.LocalPortFiveSixFiveRows

/-!
# Every exposed corner is accounted for

Read the four rotations in the same site alphabet as the
colouring test. Each outside step occurs in the required direction.
No claim of distinctness is needed for this part.
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling.FiveSixFive
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment Pricing
open PlanarCuts.Measure PlanarCuts.Measure.Nine
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast

variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {z : Fin 9 → W} {f : Fin 4 → W} {v u : W}

def table : Fin 4 → Σ n : ℕ, Fin n → S :=
  ![⟨7,crown id⟩,⟨5,first id⟩,⟨6,mid id⟩,⟨5,last id⟩]

local instance widths (i : Fin 4) : NeZero (table i).1 :=
  ⟨(show ∀ j, (table j).1 ≠ 0 by decide +kernel) i⟩

abbrev slot (i : Fin 4) := (table i).2

def inner (f : Fin 4 → W) (u : W) := ∃ i, f i = u

local instance decEdge (a b : S) : Decidable (patch.edge a b) := by
  change Decidable ((a,b) ∈ links ∨ (b,a) ∈ links)
  infer_instance

theorem row_edges (i : Fin 4) (s : S) :
    patch.edge (.inr i) s ↔ ∃ j, slot i j = s := by decide +revert +kernel

theorem outside_steps (i : Fin 4) (j : Fin (table i).1) :
    (∃ h, slot i j = .inr h) ∨ (∃ h, slot i (j+1) = .inr h) ∨
      ∃ l : Fin 9, slot i j = .inl l ∧ slot i (j+1) = .inl (l+1) := by
  decide +revert +kernel

theorem all_steps (l : Fin 9) :
    ∃ (i : Fin 4) (j : Fin (table i).1),
      slot i j = .inl l ∧ slot i (j+1) = .inl (l+1) := by decide +revert +kernel

theorem Rows.row (r : Rows R z f) (i : Fin 4) :
    RimAt R (f i) (paste z f ∘ slot i) := by
  fin_cases i
  · have eq : paste z f ∘ slot 0 = crown (paste z f) := by
      funext j
      change Fin 7 at j
      fin_cases j <;> rfl
    change RimAt R (f 0) (paste z f ∘ slot 0)
    rw [eq]
    exact r.hub
  · have eq : paste z f ∘ slot 1 = first (paste z f) := by
      funext j
      change Fin 5 at j
      fin_cases j <;> rfl
    change RimAt R (f 1) (paste z f ∘ slot 1)
    rw [eq]
    exact r.x
  · have eq : paste z f ∘ slot 2 = mid (paste z f) := by
      funext j
      change Fin 6 at j
      fin_cases j <;> rfl
    change RimAt R (f 2) (paste z f ∘ slot 2)
    rw [eq]
    exact r.y
  · have eq : paste z f ∘ slot 3 = last (paste z f) := by
      funext j
      change Fin 5 at j
      fin_cases j <;> rfl
    change RimAt R (f 3) (paste z f ∘ slot 3)
    rw [eq]
    exact r.zed

theorem Rows.sectors (r : Rows R z f) (l : Fin 9) :
    ∃ a, inner f a ∧ Corner R a (z (l+1)) (z l) := by
  obtain ⟨i,j,e,t⟩ := all_steps l
  have c := (r.row i).order j
  simp only [Function.comp_apply,e,t] at c
  exact ⟨f i,⟨i,rfl⟩,c⟩

theorem Rows.account (r : Rows R z f) (a s t : W) (inside : inner f a)
    (hs : ¬inner f s) (ht : ¬inner f t) (c : Corner R a t s) :
    ∃ l, z l = s ∧ z (l+1) = t := by
  obtain ⟨i,rfl⟩ := inside
  obtain ⟨j,h,k⟩ := (r.row i).account c
  simp only [Function.comp_apply] at h k
  rcases outside_steps i j with ⟨b,e⟩|⟨b,e⟩|⟨l,e,d⟩
  · rw [e] at h
    exact (hs ⟨b,h⟩).elim
  · rw [e] at k
    exact (ht ⟨b,k⟩).elim
  rw [e] at h
  rw [d] at k
  exact ⟨l,h,k⟩

theorem Rows.adjacent (r : Rows R z f) (i : Fin 4) (a : W) :
    G.Adj (f i) a ↔ ∃ s, patch.edge (.inr i) s ∧ paste z f s = a := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := (r.row i).covers h
    exact ⟨_,(row_edges _ _).mpr ⟨j,rfl⟩,hj⟩
  · rintro ⟨s,e,rfl⟩
    obtain ⟨j,rfl⟩ := (row_edges _ _).mp e
    exact (r.row i).spoke j

theorem Rows.link (r : Rows R z f) {i j : S} (e : patch.edge i j) :
    G.Adj (paste z f i) (paste z f j) := by
  rcases i with a|a
  · rcases j with b|b
    · exact ((show ∀ a b, ¬patch.edge (.inl a) (.inl b) by decide +kernel) a b e).elim
    · exact ((r.adjacent b _).mpr ⟨_,Or.symm e,rfl⟩).symm
  · exact (r.adjacent a _).mpr ⟨_,e,rfl⟩

theorem Rows.star (r : Rows R z f) (a : W) (ha : inner f a) : a = f 0 ∨ G.Adj (f 0) a := by
  obtain ⟨i,rfl⟩ := ha
  fin_cases i
  exacts [.inl rfl, .inr (r.hub.spoke 0), .inr (r.hub.spoke 1), .inr (r.hub.spoke 2)]

end FourColor.Augment.Local.Port.Dual.Rolling.FiveSixFive
