import Mettapedia.Combinatorics.WitnessRigidity.SchurMergeModel

/-!
# The kernel of a contraction is a local hyperplane
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

theorem full_top (I : Type*) : Full (⊤ : Code I) := Full.of_one mem_top

theorem dim_top (s : Finset I) : dim (⊤ : Code I) s = s.card := by
  apply free_iff.mpr
  intro i hi
  refine ⟨mask {i},mem_cut.mpr ⟨mem_top,?_⟩,?_⟩
  · intro j hj
    exact mask_off (mt mem_singleton.mp (mem_erase.mp hj).1)
  rw [mask_on (mem_singleton_self _)]
  exact one_ne_zero

theorem collapse_kernel_rank (yes : s.Nonempty) (ne : ∀ i ∈ s, w i ≠ 0) :
    Rank (collapse w s).ker + 1 = s.card := by
  let L : Code I := localCode ⊤ s
  have n : Rank L = s.card := by
    have e := delta_split (⊤ : Code I) s
    rw [dim_top,rank_top] at e
    have m := card_add_card_compl s
    change delta (⊤ : Code I) s = s.card
    omega
  have full : L.map (tally w s) = ⊤ := by
    obtain ⟨i,hi⟩ := yes
    apply eq_top_iff.mpr
    intro x _
    have m : mask {i} ∈ L := mem_local.mpr ⟨mem_top,fun j out =>
      mask_off (fun h => out ((mem_singleton.mp h).symm ▸ hi))⟩
    refine ⟨_,L.smul_mem (x/w i) m,?_⟩
    rw [map_smul,tally_single _ _ hi,smul_eq_mul,div_mul_cancel₀ _ (ne i hi)]
  have k : L ⊓ (tally w s).ker = (collapse w s).ker := by
    ext x
    simp only [L,Submodule.mem_inf,mem_local,mem_top,true_and,mem_collapse_ker yes,LinearMap.mem_ker]
  have r := image_rank (tally w s) L
  rw [full,k,n,finrank_top,finrank_self,add_comm] at r
  exact r

theorem collapse_kernel_eq (yes : s.Nonempty) (ne : ∀ i ∈ s, w i ≠ 0)
    (low : s.card ≤ delta A s + 1) (ann : ∀ x ∈ localCode A s, tally w s x = 0) :
    localCode A s = (collapse w s).ker := by
  have rk := collapse_kernel_rank yes ne
  exact same (fun x hx => (mem_collapse_ker yes).mpr ⟨(mem_local.mp hx).2,ann x hx⟩)
    (show Rank (collapse w s).ker ≤ delta A s by omega)

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
