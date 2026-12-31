import MettapediaFourColor.HexEarLink

/-!
# Four consecutive contacts leave room for at most two interior vertices
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexEar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Region RimWord RingCut
open SimpleGraphDartRotation
variable {W : Type} {H : SimpleGraph W} {A B L R : Set W} {z z' : Fin 6 → W} {x y : W} {ρ : Data H}

def ArcFour (H : SimpleGraph W) (z : Fin 6 → W) (i : Fin 6) (x : W) :=
  H.Adj (z i) x ∧ H.Adj (z (i + 1)) x ∧ H.Adj (z (i + 2)) x ∧ H.Adj (z (i + 3)) x

variable [Finite W] [H.LocallyFinite] (geo : WheelGeometricDomain.Data ρ)
  (s : Fence H A B z)
include geo s

theorem sole_arc {i : Fin 6} {t : W} (l : t ∈ A) (a : ArcFour H z i x)
    (u : H.Adj (z i) t) (v : H.Adj (z (i + 3)) t) (xt : H.Adj x t)
    (h : y ∈ A) (e : H.Adj x y) : y = t := by
  have one : i + 1 + 1 = i + 2 := (show ∀ j : Fin 6, j + 1 + 1 = j + 2 by decide +kernel) i
  have two : i + 2 + 1 = i + 3 := (show ∀ j : Fin 6, j + 2 + 1 = j + 3 by decide +kernel) i
  exact arc_link geo l a xt (s.rim i) (one ▸ s.rim (i + 1)) (two ▸ s.rim (i + 2))
    v u.symm (s.dist.ne ((show ∀ j : Fin 6, j ≠ j + 2 by decide +kernel) i))
    (s.dist.ne ((show ∀ j : Fin 6, j + 1 ≠ j + 3 by decide +kernel) i))
    (s.dist.ne ((show ∀ j : Fin 6, j ≠ j + 3 by decide +kernel) i))
    (s.outside _).1 (s.outside _).1 (s.outside _).1 (s.outside _).1 h e

/-- The opposite half of the hexagon supplies the second pole. Either
the two poles coincide, or they are adjacent by the four-cycle law. -/
theorem arc_small {i : Fin 6} (c : Solid H A) (n : x ∈ A) (a : ArcFour H z i x) :
    A.ncard ≤ 2 := by
  have eq : i + 3 + 3 = i := (show ∀ i : Fin 6, i + 3 + 3 = i by decide +kernel) i
  obtain ⟨t,m,g,j,k,l⟩ := diametric s geo (i + 3) n a.2.2.2 (by rw [eq]; exact a.1)
  have f := l
  rw [eq] at f
  have all : A ⊆ {x,t} := by
    intro w b
    refine c (· ∈ ({x,t} : Set W)) ?_ n b (.inl rfl)
    intro u v _ vv h uo
    by_cases d : x = t
    · subst t
      have ux : u = x := uo.elim id id
      subst u
      have all : ∀ r, H.Adj (z r) x := by
        intro r
        have cover : ∀ i r : Fin 6, r = i ∨ r = i + 1 ∨ r = i + 2 ∨ r = i + 3 ∨
            r = i + 3 + 1 ∨ r = i + 3 + 2 := by decide +kernel
        rcases cover i r with h|h|h|h|h|h <;> rw [h]
        · exact a.1
        · exact a.2.1
        · exact a.2.2.1
        · exact g
        · exact j
        exact k
      exact (point_link geo s all vv h).elim
    have ne := s.dist.ne ((show ∀ i : Fin 6, i ≠ i + 3 by decide +kernel) i)
    have far := short_chord s ((show ∀ i : Fin 6, i + 3 ≠ i + 1 by decide +kernel) i)
      ((show ∀ i : Fin 6, i ≠ i + 3 + 1 by decide +kernel) i)
    have xt := (geo.four_cycle_chord _ _ _ _ a.1 a.2.2.2.symm g f.symm ne d).resolve_left far
    rcases uo with rfl|e
    · exact .inr (sole_arc geo s m a f g xt vv h)
    subst u
    exact .inl (sole_arc (i := i + 3) geo s n ⟨g,j,k,l⟩ a.2.2.2
      (by rw [eq]; exact a.1) xt.symm vv h)
  apply (Set.ncard_le_ncard all).trans
  by_cases d : x = t <;> simp [d]

end
end FourColor.Augment.Local.Port.Dual.Moment.HexEar
