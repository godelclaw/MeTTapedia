import Mettapedia.Combinatorics.WitnessRigidity.RadoTransitive

/-!
# Interpolation by linear spaces of functions
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Rado
open scoped Classical
open Finset Module
variable {X J K : Type*} [Field K] [Fintype X]

abbrev Tests (K X : Type*) [Field K] := Submodule K (X → K)

def row (W : Tests K X) (x : X) : Dual K W :=
  (LinearMap.proj x).comp W.subtype

def samples (W : Tests K X) (x : X) : Set (Dual K W) := {row W x}

def Homogeneous (W : Tests K X) :=
  ∀ x y, ∃ e : Equiv.Perm X, e x = y ∧ ∀ f ∈ W, f ∘ e ∈ W

theorem dimension (W : Tests K X) : size K (samples W) univ = finrank K W := by
  let U := hull K (samples W) univ
  have t := Subspace.finrank_add_finrank_dualCoannihilator_eq U
  have a : U.dualCoannihilator = ⊥ := by
    refine eq_bot_iff.mpr (fun f h => ?_)
    apply (Submodule.mem_bot ..).mpr
    apply Subtype.ext
    funext x
    exact (Submodule.mem_dualCoannihilator _).mp h (row W x)
      (hull_mem K (mem_univ x) (show row W x ∈ samples W x from rfl))
  rw [a,finrank_bot,add_zero] at t
  exact t

theorem Homogeneous.symmetric {W : Tests K X} (h : Homogeneous W) :
    Symmetric K (samples W) := by
  intro x y
  obtain ⟨e,he,r⟩ := h x y
  refine ⟨e,he,fun s => ?_⟩
  let L : W →ₗ[K] W :=
    { toFun := fun f => ⟨f.val ∘ e,r f.val f.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have le : hull K (samples W) (s.map e.toEmbedding) ≤
      (hull K (samples W) s).map L.dualMap := by
    apply Submodule.span_le.mpr
    rintro u ⟨z,t,g⟩
    obtain ⟨i,a,rfl⟩ := mem_map.mp t
    exact ⟨row W i,hull_mem K a (show row W i ∈ samples W i from rfl),
      (show u = row W (e i) from g).symm⟩
  exact (Submodule.finrank_mono le).trans (Submodule.finrank_map_le _ _)

theorem interpolate {W : Tests K X} {Y : Type*} {p : Y → X}
    (h : LinearIndependent K (row W ∘ p)) (f : Y → K) :
    ∃ g ∈ W, ∀ i, g (p i) = f i := by
  let b := Basis.span h
  obtain ⟨L,e⟩ := LinearMap.exists_extend (b.constr K f)
  obtain ⟨g,a⟩ := (bijective_dual_eval K W).2 L
  refine ⟨g.val,g.property,fun i => ?_⟩
  change Dual.eval K W g (row W (p i)) = f i
  rw [a]
  have t := (LinearMap.congr_fun e (b i)).trans (b.constr_basis K f i)
  simpa only [LinearMap.comp_apply,Submodule.subtype_apply,b,Basis.coe_span_apply,
    Function.comp_apply] using t

omit [Fintype X] in
theorem independent {W : Tests K X} {Y : Type*} [Fintype Y] {p : Y → X}
    (h : ∀ f : Y → K, ∃ g ∈ W, ∀ i, g (p i) = f i) :
    LinearIndependent K (row W ∘ p) := by
  rw [Fintype.linearIndependent_iff]
  intro a e i
  obtain ⟨g,t,r⟩ := h (Pi.single i 1)
  have s := LinearMap.congr_fun e (⟨g,t⟩ : W)
  change (∑ j, a j • row W (p j)) (⟨g,t⟩ : W) = 0 at s
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] at s
  change ∑ j, a j * g (p j) = 0 at s
  simpa [r,Pi.single_apply] using s

end Mettapedia.Combinatorics.WitnessRigidity.Rado
