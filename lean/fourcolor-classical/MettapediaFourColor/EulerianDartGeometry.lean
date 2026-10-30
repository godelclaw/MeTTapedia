import MettapediaFourColor.EulerianSphere
import Mettapedia.GraphTheory.FourColor.GoertzelV24HexFaceRungType

/-!
# Native local geometry at a two-valent triangular star

The star and its two incident triangles are read directly from the edge
and vertex permutations. Darts of parallel edges remain distinct. The
only possible coincidence of the two rim edges closes a whole triangle
component; connectedness then makes it the base map.
-/

namespace FourColor.EulerianDartGeometry

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24HexFaceRungType EulerianSphere

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (geometry : Geometry R)

include geometry

omit geometry in
theorem face_not_fixed (d : R.D) : R.phi d ≠ d := by
  intro same
  have source := congrArg R.vertOf same
  change R.vertOf (R.rho (R.alpha d)) = R.vertOf d at source
  rw [R.vert_rho] at source
  exact R.no_self_loops d source.symm

omit geometry in
/-- In a loopless rotation, a facial return after three steps has exact
period three, including when the underlying graph has parallel edges. -/
theorem triangles_of_cube (cube : ∀ d, R.phi (R.phi (R.phi d)) = d) :
    ∀ f : OrbitFace R, (orbitFaceDarts R f).card = 3 := by
  intro f
  obtain ⟨d,rfl⟩ := exists_dartOrbitFace_eq R f
  rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit]
  have cyclic := faceOrbit_isCycleOn R d
  have member := R.mem_faceOrbit_self d
  have period : (R.phi ^ 3) d = d := by simpa [pow_succ] using cube d
  have divides := (cyclic.pow_apply_eq member).mp period
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp divides with one | three
  · have fixed := cyclic.pow_card_apply member
    rw [one,pow_one] at fixed
    exact False.elim (face_not_fixed R d fixed)
  · exact three

theorem vertex_cycle (v : V) : R.rho.IsCycleOn (R.dartsAt v) := by
  refine ⟨⟨?_, R.rho.injective.injOn, ?_⟩, ?_⟩
  · intro d hd
    change d ∈ R.dartsAt v at hd
    change R.rho d ∈ R.dartsAt v
    simpa only [RotationSystem.dartsAt, Finset.mem_filter, Finset.mem_univ,
      true_and, R.vert_rho] using hd
  · intro d hd
    change d ∈ R.dartsAt v at hd
    refine ⟨R.rho.symm d, ?_, R.rho.apply_symm_apply d⟩
    have source := R.vert_rho (R.rho.symm d)
    rw [R.rho.apply_symm_apply] at source
    change R.rho.symm d ∈ R.dartsAt v
    simpa only [RotationSystem.dartsAt, Finset.mem_filter, Finset.mem_univ,
      true_and, ← source] using hd
  · intro d hd e he
    apply geometry.cyclic
    change d ∈ R.dartsAt v at hd
    change e ∈ R.dartsAt v at he
    have hd' : R.vertOf d = v := by simpa [RotationSystem.dartsAt] using hd
    have he' : R.vertOf e = v := by simpa [RotationSystem.dartsAt] using he
    exact hd'.trans he'.symm

theorem vertex_period (d : R.D) :
    (R.rho ^ degree R (R.vertOf d)) d = d :=
  (vertex_cycle R geometry (R.vertOf d)).pow_card_apply
    (by simp [RotationSystem.dartsAt])

theorem triangular (d : R.D) : R.phi (R.phi (R.phi d)) = d := by
  have count := geometry.triangles (dartOrbitFace R d)
  rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit] at count
  have period := (faceOrbit_isCycleOn R d).pow_card_apply (R.mem_faceOrbit_self d)
  rw [count] at period
  simpa [pow_succ] using period

theorem two_period (d : R.D) (two : degree R (R.vertOf d) = 2) :
    R.rho (R.rho d) = d := by
  have period := vertex_period R geometry d
  rw [two] at period
  simpa [pow_two] using period

theorem two_distinct (d : R.D) (two : degree R (R.vertOf d) = 2) : R.rho d ≠ d := by
  intro fixed
  have all : R.dartsAt (R.vertOf d) = {d} := by
    ext e
    simp only [RotationSystem.dartsAt, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · intro source
      have cycle := geometry.cyclic d e source.symm
      obtain ⟨n, _bound, value⟩ := cycle.exists_pow_eq'
      have same : ∀ n : ℕ, (R.rho ^ n) d = d := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => rw [pow_succ', Perm.mul_apply, ih, fixed]
      exact value.symm.trans (same n)
    · rintro rfl
      rfl
  have count : degree R (R.vertOf d) = 1 := by simp [degree,all]
  omega

theorem two_star (d : R.D) (two : degree R (R.vertOf d) = 2) :
    R.dartsAt (R.vertOf d) = {d, R.rho d} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> simp [RotationSystem.dartsAt, R.vert_rho]
  · have distinct := two_distinct R geometry d two
    simpa [degree, Finset.card_pair distinct.symm] using two.le

/-- The two opposite rim darts are supplied by triangularity, rather than
by a drawing or an asserted adjacency table. -/
theorem two_triangle_links (d : R.D) (two : degree R (R.vertOf d) = 2) :
    R.rho (R.alpha (R.rho (R.alpha d))) = R.alpha (R.rho d) ∧
      R.rho (R.alpha (R.rho (R.alpha (R.rho d)))) = R.alpha d := by
  have back := two_period R geometry d two
  have first : R.phi (R.alpha (R.rho d)) = d := by
    change R.rho (R.alpha (R.alpha (R.rho d))) = d
    rw [R.alpha_involutive,back]
  have second : R.phi (R.alpha d) = R.rho d := by
    change R.rho (R.alpha (R.alpha d)) = R.rho d
    rw [R.alpha_involutive]
  exact ⟨R.phi.injective ((triangular R geometry d).trans first.symm),
    R.phi.injective ((triangular R geometry (R.rho d)).trans second.symm)⟩

theorem two_rim_distinct_vertices (d : R.D) (two : degree R (R.vertOf d) = 2) :
    R.vertOf (R.alpha d) ≠ R.vertOf (R.alpha (R.rho d)) := by
  have link := (two_triangle_links R geometry d two).1
  have target : R.vertOf (R.alpha (R.rho (R.alpha d))) =
      R.vertOf (R.alpha (R.rho d)) := by
    rw [← R.vert_rho (R.alpha (R.rho (R.alpha d))),link]
  have unequal := R.no_self_loops (R.rho (R.alpha d))
  rw [R.vert_rho,target] at unequal
  exact unequal

/-- Closure under the actual vertex rotation contains the entire vertex
fibre, since that rotation is one cycle on the fibre. -/
theorem closed_contains_vertex (s : Finset R.D)
    (closed : ∀ x ∈ s, R.rho x ∈ s) {d e : R.D} (hd : d ∈ s)
    (same : R.vertOf d = R.vertOf e) : e ∈ s := by
  obtain ⟨n, _bound, value⟩ := (geometry.cyclic d e same).exists_pow_eq'
  have powers : ∀ n : ℕ, (R.rho ^ n) d ∈ s := by
    intro n
    induction n with
    | zero => exact hd
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      exact closed _ ih
  rw [← value]
  exact powers n

/-- A nonempty dart set closed under both native operations is the whole
connected map. This derives the base case without a vertex census. -/
theorem closed_darts_total (s : Finset R.D) (root : R.D) (hr : root ∈ s)
    (rotate : ∀ x ∈ s, R.rho x ∈ s) (cross : ∀ x ∈ s, R.alpha x ∈ s) :
    s = Finset.univ := by
  have reaches (v : V) : ∃ d ∈ s, R.vertOf d = v := by
    have path := (SimpleGraph.reachable_iff_reflTransGen _ _).mp
      (geometry.connected (R.vertOf root) v)
    induction path with
    | refl => exact ⟨root,hr,rfl⟩
    | @tail u v path edge ih =>
      obtain ⟨d, hd, source⟩ := ih
      obtain ⟨e, src, dst⟩ := edge
      have he := closed_contains_vertex R geometry s rotate hd (source.trans src.symm)
      exact ⟨R.alpha e,cross e he,dst⟩
  apply Finset.eq_univ_of_forall
  intro e
  obtain ⟨d,hd,same⟩ := reaches (R.vertOf e)
  exact closed_contains_vertex R geometry s rotate hd same

/-- If the two rim edges coincide, all six darts form a closed component;
the connected sphere therefore has at most three vertices. -/
theorem coincident_rim_is_base (d : R.D) (two : degree R (R.vertOf d) = 2)
    (coincide : R.rho (R.alpha d) = R.alpha (R.rho (R.alpha (R.rho d)))) :
    Fintype.card V ≤ 3 := by
  let h := d
  let k := R.rho d
  let a := R.alpha d
  let b := R.alpha (R.rho d)
  let e := R.rho (R.alpha d)
  let f := R.rho (R.alpha (R.rho d))
  have hk : R.rho h = k := rfl
  have kh : R.rho k = h := two_period R geometry d two
  have ae : R.rho a = e := rfl
  have bf : R.rho b = f := rfl
  have ef : R.alpha e = f := by
    change R.alpha (R.rho (R.alpha d)) = _
    rw [coincide,R.alpha_involutive]
  have fe : R.alpha f = e := coincide.symm
  have ea : R.rho e = a := by
    rw [← fe]
    exact (two_triangle_links R geometry d two).2
  have fb : R.rho f = b := by
    rw [← ef]
    exact (two_triangle_links R geometry d two).1
  let s : Finset R.D := {h,k,a,b,e,f}
  have rotate : ∀ x ∈ s, R.rho x ∈ s := by
    intro x hx
    simp only [s,Finset.mem_insert,Finset.mem_singleton] at hx ⊢
    rcases hx with hx | hx | hx | hx | hx | hx <;> rw [hx] <;> tauto
  have cross : ∀ x ∈ s, R.alpha x ∈ s := by
    intro x hx
    simp only [s,Finset.mem_insert,Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inl (R.alpha_involutive d)
    · exact Or.inr (Or.inl (R.alpha_involutive (R.rho d)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ef))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl fe))))
  have total := closed_darts_total R geometry s h (by simp [s]) rotate cross
  have card : Fintype.card R.D ≤ 6 := by
    rw [← Finset.card_univ,← total]
    dsimp [s]
    exact Finset.card_le_six
  have curvature := EulerianSphere.curvature R geometry
  have degrees : (∑ v : V, (degree R v : ℤ)) = Fintype.card R.D := by
    exact_mod_cast sum_degrees R
  rw [Finset.sum_sub_distrib,degrees] at curvature
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at curvature
  omega

theorem nonbase_rim_distinct (d : R.D) (two : degree R (R.vertOf d) = 2)
    (nonbase : 3 < Fintype.card V) :
    R.rho (R.alpha d) ≠ R.alpha (R.rho (R.alpha (R.rho d))) := by
  intro equal
  have bound := coincident_rim_is_base R geometry d two equal
  omega

end
end FourColor.EulerianDartGeometry
