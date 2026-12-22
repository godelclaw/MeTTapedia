import MettapediaFourColor.LocalSpatial

/-! Any specified extension with the same signs can be made one edge at a time. -/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem grow {V : Type} [Fintype V] {G M N : SimpleGraph V} {q : V → F2}
    (m : State G M q) (n : State G N q) (sub : M ≤ N) :
    StrictPath (Both G 1 1) (now m) (now n) := by
  classical
  generalize eq : size N = k
  induction k using Nat.strong_induction_on generalizing N with
  | _ k ih =>
    by_cases b : N ≤ M
    · have h := le_antisymm b sub
      subst N
      exact .refl
    have d : ∃ i j, N.Adj i j ∧ ¬M.Adj i j := by
      by_contra! h
      exact b (fun _ _ => h _ _)
    obtain ⟨i,j,a,e⟩ := d
    obtain ⟨B,t,l,r,v,f,g⟩ := discard n a e m
    have r' : B < N := lt_of_le_not_ge l (fun s => r _ (s a))
    have step : Leg (Both G 1 1) (now t) (now n) := by
      refine ⟨{s(i,j)},⟨by simp [Width],i,?_⟩,?_⟩
      · intro x y w
        have h := (dist_eq_one_iff_adj.mpr (n.sub a)).le
        rcases Sym2.eq_iff.mp (Finset.mem_singleton.mp w) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [h]
      · rintro x y (⟨z,o⟩|⟨z,o⟩)
        · exact (o (l z)).elim
        exact Finset.mem_singleton.mpr (f _ _ z o)
    have h := ih _ ((size_strict r').trans_eq eq) t (fun i j a => g _ _ a (sub a)) rfl
    exact .tail h ⟨step,show rank N < rank B by omega⟩

end
end FourColor.Augment.Local
