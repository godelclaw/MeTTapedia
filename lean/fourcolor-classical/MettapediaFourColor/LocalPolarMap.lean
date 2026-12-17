import MettapediaFourColor.LocalPolar

/-! # Rotation and darts at the two polar stars -/
namespace FourColor.Augment.Local.Polar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
variable {n : ℕ}

open SimpleGraphDartRotation GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24OrbitFaceTwoSided GoertzelV24OrderedCutFaceReturnProfile

instance (n : ℕ) : DecidableRel (graph n).Adj := fun _ _ => Classical.propDecidable _

instance (n : ℕ) : DecidableEq ↑(graph n).edgeSet :=
  @Subtype.instDecidableEq (Sym2 (V n)) _ inferInstance

theorem cubic (n : ℕ) (v : V n) : (graph n).degree v = 3 := by
  have e : (graph n).neighborFinset v = Finset.univ.image (port v) := by
    ext x
    rw [mem_neighborFinset]
    change (∃ i, port v i = x) ↔ _
    simp
  rw [← card_neighborFinset_eq_degree,e,Finset.card_image_of_injective _ (port_inj v)]
  exact Fintype.card_fin 3

abbrev D (n : ℕ) := V n × T

def dart (d : D n) : (graph n).Dart := ⟨(d.1,port d.1 d.2),hit _ _⟩

def number (n : ℕ) : D n ≃ (graph n).Dart := by
  refine Equiv.ofBijective dart ⟨?_,?_⟩
  · rintro ⟨u,i⟩ ⟨v,j⟩ h
    have t : u = v := congrArg (fun z : (graph n).Dart => z.fst) h
    subst v
    exact Prod.ext rfl (port_inj u (congrArg (fun z : (graph n).Dart => z.snd) h))
  rintro ⟨⟨u,v⟩,a⟩
  obtain ⟨j,rfl⟩ := (show ∃ j, port u j = v from a)
  exact ⟨(u,j),rfl⟩

def flip (d : D n) : D n := (port d.1 d.2,back d.1 d.2)

theorem reversal (d : D n) : (number n d).symm = number n (flip d) := by
  apply SimpleGraph.Dart.ext
  exact Prod.ext rfl (rev d.1 d.2).symm

def step (v : V n) : T := if v = pole n false then 2 else 1

def spin (n : ℕ) : Equiv.Perm (D n) where
  toFun x := (x.1,x.2 + step x.1)
  invFun x := (x.1,x.2 - step x.1)
  left_inv := fun _ => Prod.ext rfl (add_sub_cancel_right _ _)
  right_inv := fun _ => Prod.ext rfl (sub_add_cancel _ _)

def data (n : ℕ) : Data (graph n) where
  vertexRotation := (number n).permCongr (spin n)
  vertexRotation_fst := by
    intro x
    obtain ⟨d,rfl⟩ := (number n).surjective x
    change (number n (spin n ((number n).symm (number n d)))).fst = _
    rw [Equiv.symm_apply_apply]
    rfl
  outer := number n (pole n false,0)

theorem vertex_step (d : D n) :
    (data n).vertexRotation (number n d) = number n (spin n d) := by
  change number n (spin n ((number n).symm (number n d))) = _
  rw [Equiv.symm_apply_apply]

theorem vertex_cycle (n : ℕ) : VertexRotationCyclic (data n).toRotationSystem := by
  intro x y
  obtain ⟨⟨u,i⟩,rfl⟩ := (number n).surjective x
  obtain ⟨⟨v,j⟩,rfl⟩ := (number n).surjective y
  intro h
  change u = v at h
  subst v
  apply (permCongr_sameCycle_iff (number n) (spin n) _ _).mpr
  have m : j = i ∨ i + step u = j ∨ i + step u + step u = j := by
    unfold step
    split <;> exact (by revert i j; decide)
  rcases m with rfl|e|e
  · exact Equiv.Perm.SameCycle.refl _ _
  · exact ⟨1,by rw [zpow_one]; exact Prod.ext rfl e⟩
  · exact ⟨2,by rw [show (2 : ℤ) = 1+1 by rfl,zpow_add,zpow_one]; exact Prod.ext rfl e⟩

theorem face_step (d : D n) :
    (data n).toRotationSystem.phi (number n d) = number n (spin n (flip d)) := by
  change (data n).vertexRotation (number n d).symm = _
  rw [reversal,vertex_step]

end
end FourColor.Augment.Local.Polar
