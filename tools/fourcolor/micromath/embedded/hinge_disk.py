"""Extract the existing cf035 to cf027 proof from the shared Lean assembly.

Write the leaf to stdout. Only the cf035 certificate group is imported.
Changing any declaration boundary makes extraction fail or requires Lean
to check the changed text. No proof term is generated from graph data.
"""

from pathlib import Path

src = (
    Path(__file__).resolve().parents[4]
    / "lean/fourcolor-classical"
    / "MettapediaFourColor/BoundaryTriangleExtensionRepair.lean"
).read_text()


def section(start, end):
    lo = src.index("\n" + start)
    assert src.count("\n" + start) == 1
    print(src[lo : src.index("\n" + end, lo)].rstrip())


print(src[: src.index("import FourColor.Bulk.Cfg.")].rstrip())
print("import FourColor.Bulk.Cfg.Grp10_00")
print("import Lean.Util.CollectAxioms")
section("namespace FourColor.BoundaryTriangleExtensionRepair", "def marked011")
section("def marked027 ", "def marked324 ")
section("local instance {V", "def vertices011_015")
section("def vertices027_035 ", "def vertices327_334 ")
section("theorem base035 ", "theorem base334 ")
section("theorem repair027 ", "theorem repair327 ")
print("""
end FourColor.BoundaryTriangleExtensionRepair

open Lean Elab Command FourColor
run_cmd do
  let env ← getEnv
  let root := ``BoundaryTriangleExtensionRepair.reducible027
  let mut todo := [root]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let x := todo.head!
    todo := todo.tail!
    unless seen.contains x do
      seen := seen.insert x
      if let some d := env.find? x then
        todo := d.getUsedConstantsAsSet.toList ++ todo
  for x in [``TriangleHinge.restore, ``BoundaryTriangleExtensionRepair.descend027_035,
      ``BoundaryTriangleExtensionRepair.repair035, ``Bulk.Cfg034.reducible,
      ``BoundaryTriangleContractRepair.source_lift, ``KempeBoundarySplit.coclosure_collapse] do
    unless seen.contains x do throwError m!"Missing {x}"
  for x in seen.toList do
    if x == `FourColor.fourColorTheorem || x == `Lean.ofReduceBool ||
        (x.toString.startsWith "FourColor.Bulk." && x.toString.endsWith ".reducible" &&
          x != ``Bulk.Cfg034.reducible) then throwError m!"Forbidden {x}"
  for x in (← liftCoreM <| collectAxioms root) do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains x do throwError m!"Axiom {x}"
  logInfo m!"cf035 to cf027 checked through {seen.toList.length} declarations"
""")
