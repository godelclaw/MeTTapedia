import Mettapedia.GraphTheory.FourColor.L0WiredCapMoveCheck
import Mettapedia.GraphTheory.FourColor.L0WiredCapMatchingCheck
namespace Mettapedia.GraphTheory.FourColor.L0WiredCapPolicy
open L0WiredCapFinite
set_option autoImplicit false

theorem exchange (s : Profile) (nonterminal : height s ≠ 0)
    (m : Fin 7 → Fin 7) (inv : Function.Involutive m) (nc : Noncrossing m)
    (active : ActiveMate s m) :
    ∃ j : Fin 5, ParitySafe s j ∧ PortClosed s m j ∧ Updated s j ∧
      height (target s j) < height s := by
  have fixed : m (inactivePort s) = inactivePort s := by
    by_contra ne
    exact inactivePort_inactive s nonterminal ((active (inactivePort s)).mp ne)
  obtain ⟨i,rfl⟩ := mates_complete_at (inactivePort s) m inv fixed nc
  obtain ⟨j,closed⟩ := matching_supplies_move s i nonterminal active
  obtain ⟨safe,updated,lower⟩ := moves_valid s nonterminal j
  exact ⟨j,safe,closed,updated,lower⟩

end Mettapedia.GraphTheory.FourColor.L0WiredCapPolicy
