import MettapediaFourColor.FiveRingRoutingCodes

open FourColor.FiveRingCodes

def main (args : List String) : IO Unit := do
  let [out] := args | throw (IO.userError "expected output directory")
  for (name,q) in [("clash",clash), ("drift",drift), ("fork",fork), ("frame",noFrame),
      ("build",buildFault), ("pairing",changePair)] do
    IO.FS.writeFile (System.FilePath.mk out / (name ++ ".cnf")) (exportCNF 60 (constraints q))
  for (name,t) in [("short",false), ("long",true)] do
    IO.FS.writeFile (System.FilePath.mk out / (name ++ ".cnf")) (exportCNF 240 (routingFault t))
