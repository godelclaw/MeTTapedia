import Mettapedia.Combinatorics.WitnessRigidity.SumFactorQuotient
import Mettapedia.Combinatorics.WitnessRigidity.SumFactorComposition
import Mettapedia.Combinatorics.WitnessRigidity.SumFactorExtension

/-!
# Lower bounds for sums that keep the two populations separate

Even if the whole positive observation cannot be recovered, a chosen
subset can contribute its full size to every such sum. The differences
of the subset can be witnessed by points elsewhere in A.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.SumFactor
open scoped Classical Pointwise
variable {G : Type*} [AddCommGroup G] {A B C : Set G} {a b : G}

theorem packing {T : Set G} (t : T ⊆ A)
    (h : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → protectedPair A B a b)
    (s : Disjoint (A + C) (B + C)) (fa : A.Finite) (fc : C.Finite) :
    T.ncard * C.ncard ≤ (A + C).ncard := by
  let f (p : G × G) := p.1 + p.2
  have inj : Set.InjOn f (T ×ˢ C) := by
    rintro ⟨a,c⟩ ⟨ha,hc⟩ ⟨b,d⟩ ⟨hb,hd⟩ e
    change a + c = b + d at e
    have q : a = b := by
      by_contra n
      exact (h a ha b hb n).prevents s hc hd e
    subst b
    rw [add_left_cancel e]
  rw [← Set.ncard_prod,← inj.ncard_image]
  apply Set.ncard_le_ncard _ (Set.Finite.image2 (· + ·) fa fc)
  rintro _ ⟨⟨a,c⟩,⟨ha,hc⟩,rfl⟩
  exact Set.mem_add.mpr ⟨a,t ha,c,hc,rfl⟩

theorem reads.bound {R : Type*} {r : G → R} (h : reads A B r)
    (s : Disjoint (A + C) (B + C)) (d : Disjoint A B) (fa : A.Finite) (fc : C.Finite) :
    (r '' A).ncard * C.ncard ≤ (A + C).ncard := by
  have u : Set.SurjOn r A (r '' A) := Set.Subset.rfl
  obtain ⟨T,t,j,e⟩ := u.exists_subset_injOn_image_eq
  rw [← e,j.ncard_image]
  exact packing t (fun a ha b hb n => (reads_iff d).mp h _ (t ha) _ (t hb)
    (fun p => n (j ha hb p))) s fa fc

end Mettapedia.Combinatorics.WitnessRigidity.SumFactor
