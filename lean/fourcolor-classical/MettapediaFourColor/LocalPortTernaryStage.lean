import MettapediaFourColor.LocalPortTernaryRepair

/-!
# Sharing intermediate stages without admitting a calculation
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {k : ℕ} [NeZero k]

namespace Ternary

/- Materialize a natural number during elaboration. Each use in a proof
must still supply a kernel-checked equality with the defining computation. -/
open Lean Elab Term in
elab "rimValue% " t:term:max : term => do
  let e ← elabTermEnsuringType t (mkConst ``Nat)
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let .ok v := Lean.Kernel.whnf (← getEnv) (← getLCtx) e
    | throwError "expected a closed rim computation"
  let some n := v.rawNatLit?
    | throwError "could not reduce the rim computation to a numeral"
  return mkRawNatLit n

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
