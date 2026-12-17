import MettapediaFourColor.LocalRimCut

/-!
# Why a small cut leaves a full meridian on one side

The meridians are six edge-disjoint paths meeting every row.
Five changes cannot interrupt all six. This leaves a proper subset
on every ring of the other shore.
-/
namespace FourColor.Augment.Local.Barrel
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {k : ℕ} {S : Finset (V k)} {C : Finset (Sym2 (V k))}

theorem Boundary.compl (b : Boundary S C) : Boundary Sᶜ C := by
  intro x y a d e
  rw [Sym2.eq_swap]
  exact b (by simpa using d) (Finset.mem_compl.mp a) e.symm

theorem clear (small : C.card ≤ 5) :
    ∃ j : Fin 6, ∀ x y : V k, x.2 = j → y.2 = j → s(x,y) ∉ C := by
  by_contra! h
  choose x y a d p using h
  have inj : Function.Injective (fun i => s(x i,y i)) := by
    intro i j e
    rcases Sym2.eq_iff.mp e with ⟨u,_⟩|⟨u,_⟩
    · rw [← a i,u,a]
    rw [← a i,u,d]
  have v := Finset.card_le_card_of_injOn (s := Finset.univ) (t := C)
    (fun i => s(x i,y i)) (fun i _ => p i) inj.injOn
  simp at v
  omega

theorem Boundary.path (b : Boundary S C) (j : Fin 6)
    (quiet : ∀ x y : V k, x.2 = j → y.2 = j → s(x,y) ∉ C)
    (zero : ((0,j) : V k) ∉ S) : Partial S := by
  have line (i : ℕ) (u : i < 2*k+4) : ((⟨i,u⟩,j) : V k) ∉ S := by
    induction i with
    | zero => exact zero
    | succ i ih =>
      have t := ih (by omega)
      intro a
      exact quiet _ _ rfl rfl (b a t (Adj.symm (column rfl rfl)))
  exact fun x _ => ⟨(x.1,j),line _ x.1.isLt,rfl⟩

theorem Boundary.partial (b : Boundary S C) (small : C.card ≤ 5) :
    Partial S ∨ Partial Sᶜ := by
  obtain ⟨j,h⟩ := clear small
  by_cases z : ((0,j) : V k) ∈ S
  · exact .inr (b.compl.path j h (by simpa using z))
  exact .inl (b.path j h z)

end
end FourColor.Augment.Local.Barrel
