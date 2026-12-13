import MettapediaFourColor.RegionPolygonSelection
import MettapediaFourColor.TriangleFrontLocality

/-!
# From a minimum colour class to a minimum joint polygonal reduction

A cancelling program reads back the fourth colour at exactly its hubs.
Conversely, minimizing the number of vertices of this colour leaves no
room for normalization to drop a single site. The three-colouring of
the smaller sphere then recovers the *same* original colouring.
-/

namespace FourColor.PolygonSupportMinimum
open Mettapedia.GraphTheory.FourColor EulerianSphere TriangularFlip PolygonHoleBatch
open GoertzelV24FaceDualConnectedness SaturatedFourthColouring
noncomputable section
set_option backward.isDefEq.respectTransparency false

universe u v w
variable {V : Type u} {E : Type v}
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {R : RotationSystem.{u, v, w} V E} {n : ℕ} {hubs : Fin n → V}

theorem sites (out : Output R hubs) (a : Admissible R hubs)
    (D : (rotationPrimalGraph out.rotation).Coloring (Fin 3)) :
    fourth _ (out.reconstruct a D) = Finset.univ.image hubs := by
  ext x
  simp only [fourth,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
  constructor
  · intro hit
    by_contra! miss
    let y : ↥(Kept hubs) := ⟨x,fun i e => miss i e.symm⟩
    have h := out.reconstruct_kept a D (out.retained.symm y)
    rw [Equiv.apply_symm_apply] at h
    change out.reconstruct a D x = _ at h
    have eq := congrArg Fin.val (h.symm.trans hit)
    have bound := (D (out.retained.symm y)).isLt
    change (D (out.retained.symm y)).val = 3 at eq
    omega
  · rintro ⟨i,rfl⟩
    exact out.reconstruct_removed a D i

theorem size (out : Output R hubs) (a : Admissible R hubs)
    (D : (rotationPrimalGraph out.rotation).Coloring (Fin 3)) :
    (fourth _ (out.reconstruct a D)).card = n := by
  rw [sites,Finset.card_image_of_injective _ a.injective,Finset.card_univ,Fintype.card_fin]

private theorem reduced (out : Output R hubs) (cancel : out.Cancel) :
    (rotationPrimalGraph out.rotation).Colorable 3 := by
  have even : EvenDegrees out.rotation := by
    intro x
    apply Nat.even_iff.mpr
    rw [out.parity]
    exact cancel (out.retained x).val (out.retained x).property
  exact EulerianColouring.three_colourable _ out.geometry even

/-- A restriction on the region containing the fourth colour is exactly
a restriction on the region containing the hubs. -/
theorem localized_iff (geometry : Geometry R)
    (short : ∀ x, degree R x = 5 ∨ degree R x = 6)
    (simple : ∀ x, SimpleAt R x) (A : Set V) :
    TriangleFront.Localized (rotationPrimalGraph R) A ↔
      ∃ (m : ℕ) (centres : Fin m → V) (_ : Admissible R centres)
        (p : Program R geometry centres), p.output.Cancel ∧ ∀ i, centres i ∈ A := by
  constructor
  · rintro ⟨C,inside⟩
    obtain ⟨m,centres,a,p,good,inA,_⟩ :=
      RegionPolygonSelection.supplied R geometry short simple C A
        (fun x off e => off (inside x e))
    exact ⟨m,centres,a,p,good,inA⟩
  · rintro ⟨m,centres,a,p,good,inA⟩
    obtain ⟨D⟩ := reduced p.output good
    refine ⟨p.output.reconstruct a D,?_⟩
    intro x hit
    have mem : x ∈ fourth _ (p.output.reconstruct a D) := by simp [fourth,hit]
    rw [sites] at mem
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp mem
    exact inA i

theorem lower_bound (out : Output R hubs) (a : Admissible R hubs) (cancel : out.Cancel)
    {m : ℕ} (bound : ∀ C : (rotationPrimalGraph R).Coloring (Fin 4), m ≤ (fourth _ C).card) :
    m ≤ n := by
  obtain ⟨D⟩ := reduced out cancel
  rw [← size out a D]
  exact bound _

theorem realize (geometry : Geometry R)
    (short : ∀ x, degree R x = 5 ∨ degree R x = 6)
    (simple : ∀ x, SimpleAt R x)
    (C : (rotationPrimalGraph R).Coloring (Fin 4))
    (least : ∀ F : (rotationPrimalGraph R).Coloring (Fin 4),
      (fourth _ C).card ≤ (fourth _ F).card) :
    ∃ (m : ℕ) (centres : Fin m → V) (a : Admissible R centres)
      (p : Program R geometry centres), p.output.Cancel ∧ m = (fourth _ C).card ∧
      (Finset.univ.image centres = fourth _ C) ∧
      ∃ D : (rotationPrimalGraph p.output.rotation).Coloring (Fin 3),
        ∀ x, p.output.reconstruct a D x = C x := by
  obtain ⟨m,centres,a,p,cancel,inside,D,agree⟩ :=
    RegionPolygonSelection.supplied R geometry short simple C (↑(fourth _ C))
      (fun x off e => off (by simp [fourth,e]))
  have sub : Finset.univ.image centres ⊆ fourth _ C := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact inside i
  have lb := least (p.output.reconstruct a D)
  rw [sites] at lb
  have same := Finset.eq_of_subset_of_card_le sub lb
  refine ⟨m,centres,a,p,cancel,?_,same,D,?_⟩
  · rw [← same,Finset.card_image_of_injective _ a.injective,Finset.card_univ,Fintype.card_fin]
  intro x
  by_cases hit : x ∈ fourth _ C
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (same.symm ▸ hit : x ∈ Finset.univ.image centres)
    exact (p.output.reconstruct_removed a D i).trans (Finset.mem_filter.mp hit).2.symm
  · let y : ↥(Kept centres) := ⟨x,fun i e => hit (e.symm ▸ inside i)⟩
    have valid := agree (p.output.retained.symm y)
    have kept := p.output.reconstruct_kept a D (p.output.retained.symm y)
    rw [Equiv.apply_symm_apply] at valid kept
    exact kept.trans (valid hit)

end
end FourColor.PolygonSupportMinimum
