import MettapediaFourColor.CyclicBandFold

/-!
# The six actual neighbours at an interior band row

The triangular band has two neighbours in each of three consecutive rows.
Their list is injective for a cyclic interface with no one- or two-step
return. Every band edge at the interior vertex appears in this list.
-/
namespace FourColor.BandStarGeometry
open SimpleGraph Equiv Equiv.Perm CylinderDarts CyclicBandFold

variable {I : Type*} (c : Perm I) (k : ℕ)

def below (r : Fin k) : Row k := ⟨r.val,by have bound := r.isLt; omega⟩
def middle (r : Fin k) : Row k := ⟨r.val+1,by have bound := r.isLt; omega⟩
def above (r : Fin k) : Row k := ⟨r.val+2,by have bound := r.isLt; omega⟩

def neighbour (r : Fin k) (i : I) : Fin 6 → Vertex k I
  | 0 => (middle k r,c i)
  | 1 => (above k r,i)
  | 2 => (above k r,c.symm i)
  | 3 => (middle k r,c.symm i)
  | 4 => (below k r,i)
  | 5 => (below k r,c i)

theorem adjacent (noFixed : ∀ i, c i ≠ i) (r : Fin k) (i : I) (j : Fin 6) :
    (graph c k).Adj (middle k r,i) (neighbour c k r i j) := by
  fin_cases j <;> dsimp only [neighbour]
  · exact ⟨fun eq => noFixed i (congrArg Prod.snd eq).symm,
      Or.inl (Or.inl ⟨rfl,rfl⟩)⟩
  · exact ⟨by intro eq; have h := congrArg (fun q => q.1.val) eq; dsimp [middle,above] at h; omega,
      Or.inl (Or.inr ⟨rfl,Or.inl rfl⟩)⟩
  · exact ⟨by intro eq; have h := congrArg (fun q => q.1.val) eq; dsimp [middle,above] at h; omega,
      Or.inl (Or.inr ⟨rfl,Or.inr (c.apply_symm_apply i).symm⟩)⟩
  · have different : c.symm i ≠ i := by
      intro same
      exact noFixed i ((congrArg c same).symm.trans (c.apply_symm_apply i))
    exact ⟨fun eq => different (congrArg Prod.snd eq).symm,
      Or.inr (Or.inl ⟨rfl,(c.apply_symm_apply i).symm⟩)⟩
  · exact ⟨by intro eq; have h := congrArg (fun q => q.1.val) eq; dsimp [middle,below] at h; omega,
      Or.inr (Or.inr ⟨rfl,Or.inl rfl⟩)⟩
  · exact ⟨by intro eq; have h := congrArg (fun q => q.1.val) eq; dsimp [middle,below] at h; omega,
      Or.inr (Or.inr ⟨rfl,Or.inr rfl⟩)⟩

theorem complete (r : Fin k) (i : I) (v : Vertex k I)
    (edge : (graph c k).Adj (middle k r,i) v) :
    ∃ j : Fin 6, neighbour c k r i j = v := by
  rcases v with ⟨s,j⟩
  rcases edge with ⟨_,forward | backward⟩
  · rcases forward with ⟨same,next⟩ | ⟨up,equal | equal⟩
    · exact ⟨0,Prod.ext same next.symm⟩
    · refine ⟨1,Prod.ext (Fin.ext ?_) equal.symm⟩
      change r.val+2 = s.val
      exact up
    · refine ⟨2,Prod.ext (Fin.ext ?_) ?_⟩
      · change r.val+2 = s.val
        exact up
      · exact c.symm_apply_eq.mpr equal
  · rcases backward with ⟨same,next⟩ | ⟨down,equal | equal⟩
    · exact ⟨3,Prod.ext same.symm (c.symm_apply_eq.mpr next)⟩
    · refine ⟨4,Prod.ext (Fin.ext ?_) equal⟩
      change r.val = s.val
      change s.val+1 = r.val+1 at down
      omega
    · refine ⟨5,Prod.ext (Fin.ext ?_) equal.symm⟩
      change r.val = s.val
      change s.val+1 = r.val+1 at down
      omega

theorem injective (noFixed : ∀ i, c i ≠ i) (noDouble : ∀ i, c (c i) ≠ i)
    (r : Fin k) (i : I) : Function.Injective (neighbour c k r i) := by
  have backward : c.symm i ≠ i := by
    intro equal
    exact noFixed i ((congrArg c equal).symm.trans (c.apply_symm_apply i))
  have apart : c i ≠ c.symm i := by
    intro equal
    exact noDouble i ((congrArg c equal).trans (c.apply_symm_apply i))
  intro a b equal
  have rows := congrArg (fun q => q.1.val) equal
  have columns := congrArg Prod.snd equal
  fin_cases a <;> fin_cases b <;>
    dsimp only [neighbour,middle,above,below] at rows columns ⊢ <;>
    first | rfl | omega | exact (noFixed i columns).elim |
      exact (noFixed i columns.symm).elim | exact (backward columns).elim |
      exact (backward columns.symm).elim | exact (apart columns).elim |
      exact (apart columns.symm).elim

end FourColor.BandStarGeometry
