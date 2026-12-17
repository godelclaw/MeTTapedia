import MettapediaFourColor.LocalCrownInterval

/-! # The 38-vertex quotient has no substantial side behind a cut of at most five. -/
namespace FourColor.Augment.Local.Crown
set_option backward.isDefEq.respectTransparency false
variable {S : Finset X}

private theorem half (t : S.Nonempty) (u : Sᶜ.Nonempty) (a : S.card ≤ 19)
    (c : (Cover.border near S).card ≤ 5) :
    S.card ≤ 5 ∧ ((Cover.border near S).card ≤ 4 → S.card ≤ 2) := by
  have x := exit_pos t u 0
  have y := exit_pos t u 1
  have z := exit_pos t u 2
  have := three_cost S
  by_cases r : (exits S (suc 0)).card = 1
  · exact small_interval a r c
  by_cases s : (exits S (suc 1)).card = 1
  · exact small_interval a s c
  exact small_interval (j := 2) a (by omega) c

theorem swap_cost (S : Finset X) :
    (Cover.border near Sᶜ).card = (Cover.border near S).card := by
  apply Finset.card_bij (fun i _ => i.swap)
  · rintro ⟨x,y⟩ h
    obtain ⟨a,b,c⟩ := Cover.mem_border.mp h
    exact Cover.mem_border.mpr ⟨by simpa using b,by simpa using a,near_symm _ _ c⟩
  · exact fun _ _ _ _ h => Prod.swap_injective h
  · rintro ⟨x,y⟩ h
    obtain ⟨a,b,c⟩ := Cover.mem_border.mp h
    exact ⟨(y,x),Cover.mem_border.mpr ⟨by simpa using b,by simpa using a,near_symm _ _ c⟩,rfl⟩

theorem base_sharp : Cover.Sharp near := by
  intro T t u
  have x := exit_pos t u 0
  have y := exit_pos t u 1
  have z := exit_pos t u 2
  have := three_cost T
  refine ⟨by omega,fun c k => ?_⟩
  by_cases a : T.card ≤ 19
  · exact half t u a c
  have b : Tᶜ.card ≤ 19 := by rw [Finset.card_compl,Fintype.card_fin]; omega
  exact (k.not_ge (half u (by rwa [compl_compl]) b (by rwa [swap_cost])).1).elim

end FourColor.Augment.Local.Crown
