import MettapediaFourColor.SkeletonComplete
import MettapediaFourColor.WheelComplete
import Lean.Util.CollectAxioms

/-!
# Exact certificate difference after contraction descent

The earlier wheel endpoint supplies the baseline. The new endpoint must
remove exactly ninety-five original repairs, retaining their original bases,
and consume the full graph and contract interpretation of the descent.
-/

open Lean Elab Command

private def skeletonClosure (env : Environment) (root : Name) : NameSet := Id.run do
  let mut todo := [root]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let name := todo.head!
    todo := todo.tail!
    if !seen.contains name then
      seen := seen.insert name
      if let some info := env.find? name then
        todo := info.getUsedConstantsAsSet.toList ++ todo
  return seen

private def skeletonRepairs (seen : NameSet) : List Name :=
  seen.toList.filter fun name => match name with
    | .str stem "reducible" => stem.toString.startsWith "FourColor.Bulk.Cfg" ||
        stem.toString.startsWith "FourColor.Bulk.Hyb"
    | _ => false

run_cmd do
  let env ← getEnv
  let baseline := skeletonRepairs
    (skeletonClosure env ``FourColor.WheelComplete.colorable_of_planeDrawing)
  unless baseline.length == 628 do
    throwError m!"Expected 628 original baseline certificates; found {baseline.length}"
  let skeletonOriginals := [
    `FourColor.Bulk.Cfg021.reducible, `FourColor.Bulk.Cfg078.reducible,
    `FourColor.Bulk.Hyb079.reducible, `FourColor.Bulk.Cfg080.reducible,
    `FourColor.Bulk.Hyb094.reducible, `FourColor.Bulk.Cfg095.reducible,
    `FourColor.Bulk.Cfg101.reducible, `FourColor.Bulk.Hyb145.reducible,
    `FourColor.Bulk.Cfg146.reducible, `FourColor.Bulk.Cfg147.reducible,
    `FourColor.Bulk.Cfg148.reducible, `FourColor.Bulk.Cfg180.reducible,
    `FourColor.Bulk.Cfg185.reducible, `FourColor.Bulk.Cfg186.reducible,
    `FourColor.Bulk.Cfg187.reducible, `FourColor.Bulk.Cfg243.reducible,
    `FourColor.Bulk.Cfg253.reducible, `FourColor.Bulk.Cfg360.reducible,
    `FourColor.Bulk.Hyb377.reducible, `FourColor.Bulk.Hyb378.reducible,
    `FourColor.Bulk.Cfg404.reducible, `FourColor.Bulk.Cfg413.reducible,
    `FourColor.Bulk.Cfg414.reducible, `FourColor.Bulk.Cfg415.reducible,
    `FourColor.Bulk.Cfg420.reducible, `FourColor.Bulk.Cfg429.reducible,
    `FourColor.Bulk.Hyb444.reducible, `FourColor.Bulk.Hyb447.reducible,
    `FourColor.Bulk.Cfg454.reducible, `FourColor.Bulk.Hyb455.reducible,
    `FourColor.Bulk.Hyb456.reducible, `FourColor.Bulk.Cfg459.reducible,
    `FourColor.Bulk.Cfg519.reducible]
  unless skeletonOriginals.length == 33 && skeletonOriginals.all baseline.contains do
    throwError "The baseline must retain all 33 indexed skeleton certificates"
  let secondOriginals := [
    `FourColor.Bulk.Cfg017.reducible, `FourColor.Bulk.Cfg050.reducible,
    `FourColor.Bulk.Hyb051.reducible, `FourColor.Bulk.Cfg053.reducible,
    `FourColor.Bulk.Cfg056.reducible, `FourColor.Bulk.Cfg057.reducible,
    `FourColor.Bulk.Hyb072.reducible, `FourColor.Bulk.Cfg074.reducible,
    `FourColor.Bulk.Cfg120.reducible, `FourColor.Bulk.Cfg121.reducible,
    `FourColor.Bulk.Cfg125.reducible, `FourColor.Bulk.Hyb138.reducible,
    `FourColor.Bulk.Hyb143.reducible, `FourColor.Bulk.Hyb144.reducible,
    `FourColor.Bulk.Cfg328.reducible, `FourColor.Bulk.Cfg334.reducible,
    `FourColor.Bulk.Hyb335.reducible, `FourColor.Bulk.Cfg336.reducible,
    `FourColor.Bulk.Cfg339.reducible, `FourColor.Bulk.Cfg341.reducible,
    `FourColor.Bulk.Cfg356.reducible, `FourColor.Bulk.Cfg357.reducible,
    `FourColor.Bulk.Cfg401.reducible, `FourColor.Bulk.Cfg409.reducible,
    `FourColor.Bulk.Hyb410.reducible]
  unless secondOriginals.length == 25 && secondOriginals.all baseline.contains do
    throwError "Expected all 25 second-skeleton certificates in the baseline"
  let thirdOriginals := [
    `FourColor.Bulk.Cfg102.reducible, `FourColor.Bulk.Cfg150.reducible,
    `FourColor.Bulk.Hyb181.reducible, `FourColor.Bulk.Cfg190.reducible,
    `FourColor.Bulk.Hyb191.reducible, `FourColor.Bulk.Hyb218.reducible,
    `FourColor.Bulk.Cfg365.reducible, `FourColor.Bulk.Hyb379.reducible,
    `FourColor.Bulk.Hyb380.reducible, `FourColor.Bulk.Cfg417.reducible,
    `FourColor.Bulk.Cfg430.reducible, `FourColor.Bulk.Hyb445.reducible,
    `FourColor.Bulk.Hyb458.reducible, `FourColor.Bulk.Hyb460.reducible,
    `FourColor.Bulk.Cfg571.reducible, `FourColor.Bulk.Cfg576.reducible,
    `FourColor.Bulk.Cfg577.reducible, `FourColor.Bulk.Cfg578.reducible,
    `FourColor.Bulk.Cfg579.reducible, `FourColor.Bulk.Cfg581.reducible,
    `FourColor.Bulk.Hyb584.reducible, `FourColor.Bulk.Cfg586.reducible,
    `FourColor.Bulk.Cfg597.reducible, `FourColor.Bulk.Hyb602.reducible]
  unless thirdOriginals.length == 24 && thirdOriginals.all baseline.contains do
    throwError "Expected all 24 third-skeleton certificates in the baseline"
  let fourthOriginals := [
    `FourColor.Bulk.Cfg152.reducible, `FourColor.Bulk.Cfg177.reducible,
    `FourColor.Bulk.Cfg244.reducible, `FourColor.Bulk.Cfg251.reducible,
    `FourColor.Bulk.Hyb256.reducible, `FourColor.Bulk.Cfg258.reducible,
    `FourColor.Bulk.Hyb259.reducible, `FourColor.Bulk.Hyb280.reducible,
    `FourColor.Bulk.Hyb364.reducible, `FourColor.Bulk.Cfg369.reducible,
    `FourColor.Bulk.Hyb381.reducible, `FourColor.Bulk.Hyb427.reducible,
    `FourColor.Bulk.Cfg428.reducible, `FourColor.Bulk.Cfg431.reducible,
    `FourColor.Bulk.Cfg432.reducible, `FourColor.Bulk.Cfg433.reducible,
    `FourColor.Bulk.Cfg463.reducible, `FourColor.Bulk.Hyb465.reducible,
    `FourColor.Bulk.Cfg466.reducible, `FourColor.Bulk.Hyb467.reducible,
    `FourColor.Bulk.Cfg468.reducible, `FourColor.Bulk.Hyb521.reducible]
  unless fourthOriginals.length == 22 && fourthOriginals.all baseline.contains do
    throwError "Expected all 22 fourth-skeleton certificates in the baseline"
  let fifthOriginals := [
    `FourColor.Bulk.Cfg083.reducible, `FourColor.Bulk.Cfg084.reducible,
    `FourColor.Bulk.Cfg085.reducible, `FourColor.Bulk.Cfg129.reducible,
    `FourColor.Bulk.Cfg153.reducible, `FourColor.Bulk.Cfg156.reducible,
    `FourColor.Bulk.Cfg157.reducible, `FourColor.Bulk.Cfg158.reducible,
    `FourColor.Bulk.Hyb192.reducible, `FourColor.Bulk.Hyb194.reducible,
    `FourColor.Bulk.Hyb196.reducible, `FourColor.Bulk.Hyb197.reducible,
    `FourColor.Bulk.Cfg198.reducible, `FourColor.Bulk.Cfg200.reducible,
    `FourColor.Bulk.Cfg245.reducible, `FourColor.Bulk.Cfg246.reducible,
    `FourColor.Bulk.Cfg260.reducible, `FourColor.Bulk.Hyb261.reducible,
    `FourColor.Bulk.Cfg262.reducible, `FourColor.Bulk.Cfg265.reducible]
  unless fifthOriginals.length == 20 && fifthOriginals.all baseline.contains do
    throwError "Expected all 20 fifth-skeleton certificates in the baseline"
  let sixthOriginals := [
    `FourColor.Bulk.Cfg016.reducible, `FourColor.Bulk.Cfg052.reducible,
    `FourColor.Bulk.Cfg054.reducible, `FourColor.Bulk.Cfg055.reducible,
    `FourColor.Bulk.Hyb059.reducible, `FourColor.Bulk.Cfg060.reducible,
    `FourColor.Bulk.Hyb073.reducible, `FourColor.Bulk.Cfg112.reducible,
    `FourColor.Bulk.Cfg117.reducible, `FourColor.Bulk.Cfg118.reducible,
    `FourColor.Bulk.Cfg119.reducible, `FourColor.Bulk.Cfg123.reducible,
    `FourColor.Bulk.Cfg137.reducible, `FourColor.Bulk.Cfg139.reducible,
    `FourColor.Bulk.Hyb140.reducible]
  unless sixthOriginals.length == 15 && sixthOriginals.all baseline.contains do
    throwError "Expected all 15 R017-skeleton certificates in the baseline"
  let seventhOriginals := [
    `FourColor.Bulk.Cfg100.reducible, `FourColor.Bulk.Hyb179.reducible,
    `FourColor.Bulk.Cfg184.reducible, `FourColor.Bulk.Cfg359.reducible,
    `FourColor.Bulk.Hyb361.reducible, `FourColor.Bulk.Hyb376.reducible,
    `FourColor.Bulk.Hyb393.reducible, `FourColor.Bulk.Cfg412.reducible,
    `FourColor.Bulk.Cfg419.reducible, `FourColor.Bulk.Cfg443.reducible,
    `FourColor.Bulk.Cfg446.reducible, `FourColor.Bulk.Hyb453.reducible,
    `FourColor.Bulk.Cfg555.reducible, `FourColor.Bulk.Cfg557.reducible]
  unless seventhOriginals.length == 14 && seventhOriginals.all baseline.contains do
    throwError "Expected all 14 R101-skeleton certificates in the baseline"
  let eighthOriginals := [
    `FourColor.Bulk.Cfg048.reducible, `FourColor.Bulk.Cfg049.reducible,
    `FourColor.Bulk.Cfg122.reducible, `FourColor.Bulk.Cfg124.reducible,
    `FourColor.Bulk.Cfg136.reducible, `FourColor.Bulk.Hyb141.reducible,
    `FourColor.Bulk.Cfg142.reducible, `FourColor.Bulk.Cfg337.reducible,
    `FourColor.Bulk.Hyb338.reducible, `FourColor.Bulk.Hyb358.reducible,
    `FourColor.Bulk.Cfg402.reducible, `FourColor.Bulk.Cfg403.reducible,
    `FourColor.Bulk.Hyb411.reducible]
  unless eighthOriginals.length == 13 && eighthOriginals.all baseline.contains do
    throwError "Expected all 13 R049-skeleton certificates in the baseline"
  let R106Originals := [
    `FourColor.Bulk.Cfg105.reducible, `FourColor.Bulk.Cfg209.reducible,
    `FourColor.Bulk.Cfg211.reducible, `FourColor.Bulk.Cfg231.reducible,
    `FourColor.Bulk.Cfg233.reducible, `FourColor.Bulk.Hyb234.reducible,
    `FourColor.Bulk.Cfg270.reducible, `FourColor.Bulk.Cfg274.reducible,
    `FourColor.Bulk.Cfg293.reducible, `FourColor.Bulk.Cfg296.reducible,
    `FourColor.Bulk.Hyb300.reducible, `FourColor.Bulk.Cfg472.reducible,
    `FourColor.Bulk.Cfg526.reducible]
  unless R106Originals.length == 13 && R106Originals.all baseline.contains do
    throwError "Expected the full R106 skeleton in the baseline"
  let R150Originals := [
    `FourColor.Bulk.Cfg149.reducible, `FourColor.Bulk.Cfg188.reducible,
    `FourColor.Bulk.Cfg189.reducible, `FourColor.Bulk.Cfg255.reducible,
    `FourColor.Bulk.Cfg416.reducible, `FourColor.Bulk.Hyb457.reducible,
    `FourColor.Bulk.Hyb583.reducible, `FourColor.Bulk.Cfg588.reducible,
    `FourColor.Bulk.Cfg598.reducible, `FourColor.Bulk.Cfg600.reducible,
    `FourColor.Bulk.Cfg601.reducible, `FourColor.Bulk.Cfg603.reducible,
    `FourColor.Bulk.Hyb612.reducible]
  unless R150Originals.length == 13 && R150Originals.all baseline.contains do
    throwError "Expected the full R150 skeleton in the baseline"
  let R104Originals := [
    `FourColor.Bulk.Cfg103.reducible, `FourColor.Bulk.Cfg154.reducible,
    `FourColor.Bulk.Cfg155.reducible, `FourColor.Bulk.Cfg193.reducible,
    `FourColor.Bulk.Cfg195.reducible, `FourColor.Bulk.Cfg199.reducible,
    `FourColor.Bulk.Cfg247.reducible, `FourColor.Bulk.Cfg263.reducible,
    `FourColor.Bulk.Cfg264.reducible, `FourColor.Bulk.Cfg434.reducible,
    `FourColor.Bulk.Hyb469.reducible, `FourColor.Bulk.Cfg470.reducible]
  unless R104Originals.length == 12 && R104Originals.all baseline.contains do
    throwError "Expected the full R104 skeleton in the baseline"
  let R184Originals := [
    `FourColor.Bulk.Cfg183.reducible, `FourColor.Bulk.Cfg242.reducible,
    `FourColor.Bulk.Hyb252.reducible, `FourColor.Bulk.Cfg363.reducible,
    `FourColor.Bulk.Cfg368.reducible, `FourColor.Bulk.Cfg421.reducible,
    `FourColor.Bulk.Cfg422.reducible, `FourColor.Bulk.Cfg425.reducible,
    `FourColor.Bulk.Hyb448.reducible, `FourColor.Bulk.Cfg520.reducible,
    `FourColor.Bulk.Cfg556.reducible]
  unless R184Originals.length == 11 && R184Originals.all baseline.contains do
    throwError "Expected the full R184 skeleton in the baseline"
  let R209Originals := [
    `FourColor.Bulk.Cfg208.reducible, `FourColor.Bulk.Cfg229.reducible,
    `FourColor.Bulk.Cfg232.reducible, `FourColor.Bulk.Hyb295.reducible,
    `FourColor.Bulk.Cfg297.reducible, `FourColor.Bulk.Cfg471.reducible,
    `FourColor.Bulk.Cfg478.reducible, `FourColor.Bulk.Cfg509.reducible,
    `FourColor.Bulk.Cfg525.reducible, `FourColor.Bulk.Cfg531.reducible,
    `FourColor.Bulk.Cfg532.reducible]
  unless R209Originals.length == 11 && R209Originals.all baseline.contains do
    throwError "Expected the full R209 skeleton in the baseline"
  let R211Originals := [
    `FourColor.Bulk.Cfg210.reducible, `FourColor.Bulk.Hyb230.reducible,
    `FourColor.Bulk.Cfg271.reducible, `FourColor.Bulk.Cfg272.reducible,
    `FourColor.Bulk.Cfg294.reducible, `FourColor.Bulk.Cfg298.reducible,
    `FourColor.Bulk.Cfg319.reducible, `FourColor.Bulk.Hyb398.reducible,
    `FourColor.Bulk.Cfg479.reducible, `FourColor.Bulk.Cfg510.reducible]
  unless R211Originals.length == 10 && R211Originals.all baseline.contains do
    throwError "Expected the full R211 skeleton in the baseline"
  let R078Originals := [
    `FourColor.Bulk.Cfg077.reducible, `FourColor.Bulk.Cfg343.reducible,
    `FourColor.Bulk.Cfg362.reducible, `FourColor.Bulk.Cfg367.reducible,
    `FourColor.Bulk.Cfg423.reducible, `FourColor.Bulk.Cfg424.reducible,
    `FourColor.Bulk.Cfg450.reducible, `FourColor.Bulk.Cfg451.reducible,
    `FourColor.Bulk.Cfg452.reducible, `FourColor.Bulk.Cfg461.reducible,
    `FourColor.Bulk.Cfg462.reducible]
  unless R078Originals.length == 11 && R078Originals.all baseline.contains do
    throwError "Expected the full R078 skeleton in the baseline"
  let roots := [``FourColor.SkeletonComplete.fourColorTheorem,
    ``FourColor.SkeletonComplete.colorable_of_planeDrawing,
    ``FourColor.SkeletonComplete.supported_source_construction,
    ``FourColor.SkeletonComplete.supported_source_sweep]
  let required := [``FourColor.SkeletonCatalogueSound.no_fitted_configuration,
    ``FourColor.SkeletonCatalogueResidual.configuration80,
    ``FourColor.SkeletonDegreeRepair.reducible080,
    ``FourColor.SkeletonDegreeRepair.source080, ``FourColor.SkeletonDegreeRepair.source095,
    ``FourColor.SkeletonDegreeRepair.insertion,
    ``FourColor.BoundaryTriangleContractRepair.descent,
    ``FourColor.BoundaryTriangleContractRepair.source_lift,
    ``FourColor.Bulk.Hyb094.reducible,
    ``FourColor.SkeletonRectangleRepair.reducible405,
    ``FourColor.SkeletonRectangleRepair.reducible415,
    ``FourColor.SkeletonRectangleRepair.reducible421,
    ``FourColor.SkeletonRectangleRepair.insertion405_415,
    ``FourColor.SkeletonRectangleRepair.insertion415_448,
    ``FourColor.SkeletonRectangleRepair.insertion421_448,
    ``FourColor.SkeletonRectangleRepair.source405,
    ``FourColor.SkeletonRectangleRepair.source415,
    ``FourColor.SkeletonRectangleRepair.source421,
    ``FourColor.Bulk.Hyb447.reducible,
    ``FourColor.SkeletonGeneratorRepair.reducible022,
    ``FourColor.SkeletonGeneratorRepair.reducible081,
    ``FourColor.SkeletonGeneratorRepair.reducible147,
    ``FourColor.SkeletonGeneratorRepair.reducible149,
    ``FourColor.SkeletonGeneratorRepair.reducible244,
    ``FourColor.SkeletonGeneratorRepair.reducible361,
    ``FourColor.SkeletonGeneratorRepair.reducible414,
    ``FourColor.SkeletonGeneratorRepair.reducible416,
    ``FourColor.SkeletonGeneratorRepair.reducible430,
    ``FourColor.SkeletonSecondRepair.reducible052,
    ``FourColor.SkeletonSecondRepair.reducible054,
    ``FourColor.SkeletonSecondRepair.reducible057,
    ``FourColor.SkeletonSecondRepair.reducible058,
    ``FourColor.SkeletonSecondRepair.reducible121,
    ``FourColor.SkeletonSecondRepair.reducible122,
    ``FourColor.SkeletonSecondRepair.reducible126,
    ``FourColor.SkeletonSecondRepair.reducible329,
    ``FourColor.SkeletonSecondRepair.reducible336,
    ``FourColor.SkeletonSecondRepair.reducible337,
    ``FourColor.SkeletonSecondRepair.reducible342,
    ``FourColor.SkeletonSecondRepair.reducible402,
    ``FourColor.SkeletonThirdRepair.reducible103,
    ``FourColor.SkeletonThirdRepair.reducible182,
    ``FourColor.SkeletonThirdRepair.reducible192,
    ``FourColor.SkeletonThirdRepair.reducible366,
    ``FourColor.SkeletonThirdRepair.reducible431,
    ``FourColor.SkeletonThirdRepair.reducible572,
    ``FourColor.SkeletonThirdRepair.reducible577,
    ``FourColor.SkeletonThirdRepair.reducible578,
    ``FourColor.SkeletonThirdRepair.reducible582,
    ``FourColor.SkeletonThirdRepair.reducible598,
    ``FourColor.SkeletonFourthRepair.reducible153,
    ``FourColor.SkeletonFourthRepair.reducible178,
    ``FourColor.SkeletonFourthRepair.reducible245,
    ``FourColor.SkeletonFourthRepair.reducible252,
    ``FourColor.SkeletonFourthRepair.reducible432,
    ``FourColor.SkeletonFourthRepair.reducible434,
    ``FourColor.SkeletonFifthRepair.reducible086,
    ``FourColor.SkeletonFifthRepair.reducible154,
    ``FourColor.SkeletonFifthRepair.reducible157,
    ``FourColor.SkeletonFifthRepair.reducible158,
    ``FourColor.SkeletonFifthRepair.reducible247,
    ``FourColor.JointTriangleRepair.reducible151,
    ``FourColor.JointTriangleRepair.middleRepair,
    ``FourColor.JointTriangleRepair.firstInsertion,
    ``FourColor.JointTriangleRepair.secondInsertion,
    ``FourColor.JointTriangleInputs.valid151,
    ``FourColor.ReflectionSkeletonRepair.reducible018,
    ``FourColor.ReflectionSkeletonRepair.reducible051,
    ``FourColor.ReflectionSkeletonRepair.reducible084,
    ``FourColor.ReflectionSkeletonRepair.reducible148,
    ``FourColor.ReflectionSkeletonRepair.reducible191,
    ``FourColor.ReflectionSkeletonRepair.reducible335,
    ``FourColor.ReflectionSkeletonRepair.reducible370,
    ``FourColor.ReflectionSkeletonRepair.reducible418,
    ``FourColor.KempeBoundaryReflection.matching_reflection,
    ``FourColor.KempeBoundaryReflection.closed_reflected,
    ``FourColor.KempeBoundaryReflection.transport_reverse,
    ``FourColor.SkeletonAlignedRepair.reducible246,
    ``FourColor.SkeletonAlignedRepair.source246,
    ``FourColor.SkeletonAlignedRepair.relabel,
    ``FourColor.SkeletonAlignedRepair.insertion,
    ``FourColor.SkeletonAlignedInputs.valid246,
    ``FourColor.SkeletonCatalogueResidual.configuration246,
    ``FourColor.R017DegreeRepair.reducible017,
    ``FourColor.R017DegreeRepair.reducible053,
    ``FourColor.R017DegreeRepair.reducible056,
    ``FourColor.R017DegreeRepair.reducible061,
    ``FourColor.R017DegreeRepair.reducible113,
    ``FourColor.R017DegreeRepair.reducible118,
    ``FourColor.R017DegreeRepair.reducible119,
    ``FourColor.R017DegreeRepair.reducible120,
    ``FourColor.R017DegreeRepair.reducible124,
    ``FourColor.R017DegreeRepair.repair119,
    ``FourColor.R017DegreeRepair.descend113_119,
    ``FourColor.R017DegreeRepair.descend119_141,
    ``FourColor.R101DegreeRepair.reducible101,
    ``FourColor.R101DegreeRepair.reducible362,
    ``FourColor.R101DegreeRepair.reducible377,
    ``FourColor.R101DegreeRepair.reducible413,
    ``FourColor.R101DegreeRepair.reducible420,
    ``FourColor.R101DegreeRepair.reducible556,
    ``FourColor.R101DegreeRepair.repair377,
    ``FourColor.R101DegreeRepair.descend362_377,
    ``FourColor.R101DegreeRepair.descend377_394,
    ``FourColor.R049DegreeRepair.reducible049,
    ``FourColor.R049DegreeRepair.reducible050,
    ``FourColor.R049DegreeRepair.reducible125,
    ``FourColor.R049DegreeRepair.reducible338,
    ``FourColor.R049DegreeRepair.reducible403,
    ``FourColor.R104DegreeRepair.reducible155,
    ``FourColor.R104DegreeRepair.reducible156,
    ``FourColor.R106DegreeRepair.reducible210,
    ``FourColor.R211DegreeRepair.reducible211,
    ``FourColor.R184DegreeRepair.reducible243,
    ``FourColor.R104DegreeRepair.reducible248,
    ``FourColor.R211DegreeRepair.reducible272,
    ``FourColor.R211DegreeRepair.reducible273,
    ``FourColor.R078DegreeRepair.reducible344,
    ``FourColor.R078DegreeRepair.reducible363,
    ``FourColor.R184DegreeRepair.reducible422,
    ``FourColor.R078DegreeRepair.reducible424,
    ``FourColor.R078DegreeRepair.reducible425,
    ``FourColor.R104DegreeRepair.reducible435,
    ``FourColor.R209DegreeRepair.reducible472,
    ``FourColor.R211DegreeRepair.reducible480,
    ``FourColor.R209DegreeRepair.reducible526,
    ``FourColor.R150DegreeRepair.reducible589,
    ``FourColor.R150DegreeRepair.reducible599,
    ``FourColor.ReferenceEvenWheelExclusion.exclude,
    ``FourColor.EvenWheelDartCarrier.strict_darts,
    ``FourColor.ClassicalAssembly.no_embedded_reduction,
    ``FourColor.exclude5, ``FourColor.exclude6, ``FourColor.Sector7Coverage.exclude7,
    ``FourColor.exclude8, ``FourColor.Orbit9.exclude9, ``FourColor.Orbit10.exclude10,
    ``FourColor.Orbit11.exclude11]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.fourColorTheorem,
    `FourColor.CompositionalComplete, `FourColor.WheelComplete,
    `FourColor.WheelCatalogueSound, `FourColor.WheelCatalogueResidual.after,
    `FourColor.reducible_all, `FourColor.reducible_block_1,
    `FourColor.Bulk.Cfg079, `FourColor.Bulk.Hyb079,
    `FourColor.Bulk.Cfg018, `FourColor.Bulk.Hyb018,
    `FourColor.Bulk.Cfg404, `FourColor.Bulk.Hyb404,
    `FourColor.Bulk.Cfg414, `FourColor.Bulk.Hyb414,
    `FourColor.Bulk.Cfg420, `FourColor.Bulk.Hyb420,
    `FourColor.Bulk.Cfg021, `FourColor.Bulk.Hyb021,
    `FourColor.Bulk.Cfg080, `FourColor.Bulk.Hyb080,
    `FourColor.Bulk.Cfg146, `FourColor.Bulk.Hyb146,
    `FourColor.Bulk.Cfg148, `FourColor.Bulk.Hyb148,
    `FourColor.Bulk.Cfg243, `FourColor.Bulk.Hyb243,
    `FourColor.Bulk.Cfg360, `FourColor.Bulk.Hyb360,
    `FourColor.Bulk.Cfg413, `FourColor.Bulk.Hyb413,
    `FourColor.Bulk.Cfg415, `FourColor.Bulk.Hyb415,
    `FourColor.Bulk.Cfg429, `FourColor.Bulk.Hyb429,
    `FourColor.Bulk.Cfg051, `FourColor.Bulk.Hyb051,
    `FourColor.Bulk.Cfg053, `FourColor.Bulk.Hyb053,
    `FourColor.Bulk.Cfg056, `FourColor.Bulk.Hyb056,
    `FourColor.Bulk.Cfg057, `FourColor.Bulk.Hyb057,
    `FourColor.Bulk.Cfg120, `FourColor.Bulk.Hyb120,
    `FourColor.Bulk.Cfg121, `FourColor.Bulk.Hyb121,
    `FourColor.Bulk.Cfg125, `FourColor.Bulk.Hyb125,
    `FourColor.Bulk.Cfg328, `FourColor.Bulk.Hyb328,
    `FourColor.Bulk.Cfg335, `FourColor.Bulk.Hyb335,
    `FourColor.Bulk.Cfg336, `FourColor.Bulk.Hyb336,
    `FourColor.Bulk.Cfg341, `FourColor.Bulk.Hyb341,
    `FourColor.Bulk.Cfg401, `FourColor.Bulk.Hyb401,
    `FourColor.Bulk.Cfg102, `FourColor.Bulk.Hyb102,
    `FourColor.Bulk.Cfg181, `FourColor.Bulk.Hyb181,
    `FourColor.Bulk.Cfg191, `FourColor.Bulk.Hyb191,
    `FourColor.Bulk.Cfg365, `FourColor.Bulk.Hyb365,
    `FourColor.Bulk.Cfg430, `FourColor.Bulk.Hyb430,
    `FourColor.Bulk.Cfg571, `FourColor.Bulk.Hyb571,
    `FourColor.Bulk.Cfg576, `FourColor.Bulk.Hyb576,
    `FourColor.Bulk.Cfg577, `FourColor.Bulk.Hyb577,
    `FourColor.Bulk.Cfg581, `FourColor.Bulk.Hyb581,
    `FourColor.Bulk.Cfg597, `FourColor.Bulk.Hyb597,
    `FourColor.Bulk.Cfg085, `FourColor.Bulk.Hyb085,
    `FourColor.Bulk.Cfg150, `FourColor.Bulk.Hyb150,
    `FourColor.Bulk.Cfg152, `FourColor.Bulk.Hyb152,
    `FourColor.Bulk.Cfg153, `FourColor.Bulk.Hyb153,
    `FourColor.Bulk.Cfg156, `FourColor.Bulk.Hyb156,
    `FourColor.Bulk.Cfg157, `FourColor.Bulk.Hyb157,
    `FourColor.Bulk.Cfg177, `FourColor.Bulk.Hyb177,
    `FourColor.Bulk.Cfg244, `FourColor.Bulk.Hyb244,
    `FourColor.Bulk.Cfg246, `FourColor.Bulk.Hyb246,
    `FourColor.Bulk.Cfg251, `FourColor.Bulk.Hyb251,
    `FourColor.Bulk.Cfg431, `FourColor.Bulk.Hyb431,
    `FourColor.Bulk.Cfg433, `FourColor.Bulk.Hyb433,
    `FourColor.Bulk.Cfg017, `FourColor.Bulk.Hyb017,
    `FourColor.Bulk.Cfg050, `FourColor.Bulk.Hyb050,
    `FourColor.Bulk.Cfg083, `FourColor.Bulk.Hyb083,
    `FourColor.Bulk.Cfg147, `FourColor.Bulk.Hyb147,
    `FourColor.Bulk.Cfg190, `FourColor.Bulk.Hyb190,
    `FourColor.Bulk.Cfg334, `FourColor.Bulk.Hyb334,
    `FourColor.Bulk.Cfg369, `FourColor.Bulk.Hyb369,
    `FourColor.Bulk.Cfg417, `FourColor.Bulk.Hyb417,
    `FourColor.Bulk.Cfg245, `FourColor.Bulk.Hyb245,
    `FourColor.Bulk.Cfg016, `FourColor.Bulk.Hyb016,
    `FourColor.Bulk.Cfg052, `FourColor.Bulk.Hyb052,
    `FourColor.Bulk.Cfg055, `FourColor.Bulk.Hyb055,
    `FourColor.Bulk.Cfg060, `FourColor.Bulk.Hyb060,
    `FourColor.Bulk.Cfg112, `FourColor.Bulk.Hyb112,
    `FourColor.Bulk.Cfg117, `FourColor.Bulk.Hyb117,
    `FourColor.Bulk.Cfg118, `FourColor.Bulk.Hyb118,
    `FourColor.Bulk.Cfg119, `FourColor.Bulk.Hyb119,
    `FourColor.Bulk.Cfg123, `FourColor.Bulk.Hyb123,
    `FourColor.Bulk.Cfg100, `FourColor.Bulk.Hyb100,
    `FourColor.Bulk.Cfg361, `FourColor.Bulk.Hyb361,
    `FourColor.Bulk.Cfg376, `FourColor.Bulk.Hyb376,
    `FourColor.Bulk.Cfg412, `FourColor.Bulk.Hyb412,
    `FourColor.Bulk.Cfg419, `FourColor.Bulk.Hyb419,
    `FourColor.Bulk.Cfg555, `FourColor.Bulk.Hyb555,
    `FourColor.Bulk.Cfg048, `FourColor.Bulk.Hyb048,
    `FourColor.Bulk.Cfg049, `FourColor.Bulk.Hyb049,
    `FourColor.Bulk.Cfg124, `FourColor.Bulk.Hyb124,
    `FourColor.Bulk.Cfg337, `FourColor.Bulk.Hyb337,
    `FourColor.Bulk.Cfg402, `FourColor.Bulk.Hyb402,
    `FourColor.Bulk.Cfg154, `FourColor.Bulk.Hyb154,
    `FourColor.Bulk.Cfg155, `FourColor.Bulk.Hyb155,
    `FourColor.Bulk.Cfg209, `FourColor.Bulk.Hyb209,
    `FourColor.Bulk.Cfg210, `FourColor.Bulk.Hyb210,
    `FourColor.Bulk.Cfg242, `FourColor.Bulk.Hyb242,
    `FourColor.Bulk.Cfg247, `FourColor.Bulk.Hyb247,
    `FourColor.Bulk.Cfg271, `FourColor.Bulk.Hyb271,
    `FourColor.Bulk.Cfg272, `FourColor.Bulk.Hyb272,
    `FourColor.Bulk.Cfg343, `FourColor.Bulk.Hyb343,
    `FourColor.Bulk.Cfg362, `FourColor.Bulk.Hyb362,
    `FourColor.Bulk.Cfg421, `FourColor.Bulk.Hyb421,
    `FourColor.Bulk.Cfg423, `FourColor.Bulk.Hyb423,
    `FourColor.Bulk.Cfg424, `FourColor.Bulk.Hyb424,
    `FourColor.Bulk.Cfg434, `FourColor.Bulk.Hyb434,
    `FourColor.Bulk.Cfg471, `FourColor.Bulk.Hyb471,
    `FourColor.Bulk.Cfg479, `FourColor.Bulk.Hyb479,
    `FourColor.Bulk.Cfg525, `FourColor.Bulk.Hyb525,
    `FourColor.Bulk.Cfg588, `FourColor.Bulk.Hyb588,
    `FourColor.Bulk.Cfg598, `FourColor.Bulk.Hyb598,
    `FourColor.reducible_block_10,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for root in roots do
    let seen := skeletonClosure env root
    for name in seen.toList do
      if forbidden.any (·.isPrefixOf name) then
        throwError m!"Forbidden dependency in {root}: {name}"
    for name in required do
      unless seen.contains name do
        throwError m!"Missing required proof in {root}: {name}"
    let repairs := skeletonRepairs seen
    unless repairs.length == 533 do
      throwError m!"Expected 533 retained original certificates; found {repairs.length}"
    unless (repairs.filter skeletonOriginals.contains).length == 19 do
      throwError "Expected 19 retained original certificates among the 33 skeleton entries"
    unless (repairs.filter secondOriginals.contains).length == 10 do
      throwError "Expected 10 retained certificates among the second-skeleton entries"
    unless (repairs.filter thirdOriginals.contains).length == 11 do
      throwError "Expected 11 retained certificates among the third-skeleton entries"
    unless (repairs.filter fourthOriginals.contains).length == 15 do
      throwError "Expected 15 retained certificates among the fourth-skeleton entries"
    unless (repairs.filter fifthOriginals.contains).length == 13 do
      throwError "Expected 13 retained certificates among the fifth-skeleton entries"
    unless (repairs.filter sixthOriginals.contains).length == 6 do
      throwError "Expected six retained certificates among the fifteen R017 entries"
    unless (repairs.filter seventhOriginals.contains).length == 8 do
      throwError "Expected eight retained certificates among the fourteen R101 entries"
    unless (repairs.filter eighthOriginals.contains).length == 8 do
      throwError "Expected eight retained certificates among the thirteen R049 entries"
    unless (repairs.filter R106Originals.contains).length == 12 do
      throwError "Wrong retained original basis in R106"
    unless (repairs.filter R150Originals.contains).length == 11 do
      throwError "Wrong retained original basis in R150"
    unless (repairs.filter R104Originals.contains).length == 8 do
      throwError "Wrong retained original basis in R104"
    unless (repairs.filter R184Originals.contains).length == 9 do
      throwError "Wrong retained original basis in R184"
    unless (repairs.filter R209Originals.contains).length == 9 do
      throwError "Wrong retained original basis in R209"
    unless (repairs.filter R211Originals.contains).length == 6 do
      throwError "Wrong retained original basis in R211"
    unless (repairs.filter R078Originals.contains).length == 7 do
      throwError "Wrong retained original basis in R078"
    let removed := baseline.filter (!repairs.contains ·)
    let added := repairs.filter (!baseline.contains ·)
    let expected := [
      `FourColor.Bulk.Cfg016.reducible, `FourColor.Bulk.Cfg017.reducible,
      `FourColor.Bulk.Cfg021.reducible, `FourColor.Bulk.Cfg048.reducible,
      `FourColor.Bulk.Cfg049.reducible, `FourColor.Bulk.Cfg050.reducible,
      `FourColor.Bulk.Hyb051.reducible, `FourColor.Bulk.Cfg052.reducible,
      `FourColor.Bulk.Cfg053.reducible, `FourColor.Bulk.Cfg055.reducible,
      `FourColor.Bulk.Cfg056.reducible, `FourColor.Bulk.Cfg057.reducible,
      `FourColor.Bulk.Cfg060.reducible, `FourColor.Bulk.Hyb079.reducible,
      `FourColor.Bulk.Cfg080.reducible, `FourColor.Bulk.Cfg083.reducible,
      `FourColor.Bulk.Cfg085.reducible, `FourColor.Bulk.Cfg100.reducible,
      `FourColor.Bulk.Cfg102.reducible, `FourColor.Bulk.Cfg112.reducible,
      `FourColor.Bulk.Cfg117.reducible, `FourColor.Bulk.Cfg118.reducible,
      `FourColor.Bulk.Cfg119.reducible, `FourColor.Bulk.Cfg120.reducible,
      `FourColor.Bulk.Cfg121.reducible, `FourColor.Bulk.Cfg123.reducible,
      `FourColor.Bulk.Cfg124.reducible, `FourColor.Bulk.Cfg125.reducible,
      `FourColor.Bulk.Cfg146.reducible, `FourColor.Bulk.Cfg147.reducible,
      `FourColor.Bulk.Cfg148.reducible, `FourColor.Bulk.Cfg150.reducible,
      `FourColor.Bulk.Cfg152.reducible, `FourColor.Bulk.Cfg153.reducible,
      `FourColor.Bulk.Cfg154.reducible, `FourColor.Bulk.Cfg155.reducible,
      `FourColor.Bulk.Cfg156.reducible, `FourColor.Bulk.Cfg157.reducible,
      `FourColor.Bulk.Cfg177.reducible, `FourColor.Bulk.Hyb181.reducible,
      `FourColor.Bulk.Cfg190.reducible, `FourColor.Bulk.Hyb191.reducible,
      `FourColor.Bulk.Cfg209.reducible, `FourColor.Bulk.Cfg210.reducible,
      `FourColor.Bulk.Cfg242.reducible, `FourColor.Bulk.Cfg243.reducible,
      `FourColor.Bulk.Cfg244.reducible, `FourColor.Bulk.Cfg245.reducible,
      `FourColor.Bulk.Cfg246.reducible, `FourColor.Bulk.Cfg247.reducible,
      `FourColor.Bulk.Cfg251.reducible, `FourColor.Bulk.Cfg271.reducible,
      `FourColor.Bulk.Cfg272.reducible, `FourColor.Bulk.Cfg328.reducible,
      `FourColor.Bulk.Cfg334.reducible, `FourColor.Bulk.Hyb335.reducible,
      `FourColor.Bulk.Cfg336.reducible, `FourColor.Bulk.Cfg337.reducible,
      `FourColor.Bulk.Cfg341.reducible, `FourColor.Bulk.Cfg343.reducible,
      `FourColor.Bulk.Cfg360.reducible, `FourColor.Bulk.Hyb361.reducible,
      `FourColor.Bulk.Cfg362.reducible, `FourColor.Bulk.Cfg365.reducible,
      `FourColor.Bulk.Cfg369.reducible, `FourColor.Bulk.Hyb376.reducible,
      `FourColor.Bulk.Cfg401.reducible, `FourColor.Bulk.Cfg402.reducible,
      `FourColor.Bulk.Cfg404.reducible, `FourColor.Bulk.Cfg412.reducible,
      `FourColor.Bulk.Cfg413.reducible, `FourColor.Bulk.Cfg414.reducible,
      `FourColor.Bulk.Cfg415.reducible, `FourColor.Bulk.Cfg417.reducible,
      `FourColor.Bulk.Cfg419.reducible, `FourColor.Bulk.Cfg420.reducible,
      `FourColor.Bulk.Cfg421.reducible, `FourColor.Bulk.Cfg423.reducible,
      `FourColor.Bulk.Cfg424.reducible, `FourColor.Bulk.Cfg429.reducible,
      `FourColor.Bulk.Cfg430.reducible, `FourColor.Bulk.Cfg431.reducible,
      `FourColor.Bulk.Cfg433.reducible, `FourColor.Bulk.Cfg434.reducible,
      `FourColor.Bulk.Cfg471.reducible, `FourColor.Bulk.Cfg479.reducible,
      `FourColor.Bulk.Cfg525.reducible, `FourColor.Bulk.Cfg555.reducible,
      `FourColor.Bulk.Cfg571.reducible, `FourColor.Bulk.Cfg576.reducible,
      `FourColor.Bulk.Cfg577.reducible, `FourColor.Bulk.Cfg581.reducible,
      `FourColor.Bulk.Cfg588.reducible, `FourColor.Bulk.Cfg597.reducible,
      `FourColor.Bulk.Cfg598.reducible]
    unless removed.length == 95 && expected.all removed.contains && added.isEmpty do
      throwError m!"Wrong certificate difference in {root}: removed {removed}; added {added}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}: 533 original certificates; \
      exactly ninety-five degree-sharing replacements; \
      {seen.toList.length} declarations. \
      Fifteen skeleton classes retain 152 original bases for 247 members; \
      all 633 entries and 32 rules retained; standard axioms."
