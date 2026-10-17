import Mettapedia.GraphTheory.FourColor.L0WiredCapPalette
import Mettapedia.GraphTheory.FourColor.L0WiredCapTerminalCheck
namespace Mettapedia.GraphTheory.FourColor.L0WiredCapPalette
open L0WiredCapFinite L0WiredCapPolicy L0CanonicalObstruction
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem terminal_finishes_gauged : ∀ (s : Profile) (g : Fin 6),
    height s = 0 → FinishingTest (gaugedWord s g) := by
  decide +kernel

end Mettapedia.GraphTheory.FourColor.L0WiredCapPalette
