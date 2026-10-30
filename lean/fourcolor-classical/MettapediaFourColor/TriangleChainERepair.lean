import MettapediaFourColor.TriangleChainEInputs
import MettapediaFourColor.ConfigurationContractRepair
import MettapediaFourColor.KempeBoundaryReflection
import FourColor.Bulk.Cfg.Grp12_00
import FourColor.Bulk.Cfg.Grp14_00
import FourColor.Bulk.Cfg.Grp13_08
import FourColor.Bulk.Cfg.Grp14_20
import FourColor.Bulk.Cfg.Grp12_09

/-!
# Composable repairs by deleting an unselected boundary triangle

Each lower configuration inherits a retained upper repair through the
same boundary-triangle theorem. Complete contracted assignments and the
joint relation of one common exterior survive the transport. No independent
lower colouring certificate is used.
-/

namespace FourColor.TriangleChainERepair

open Color TriangleChainEInputs BoundaryTriangleContractRepair
open Mettapedia.GraphTheory.FourColor.BoundaryTriangleSubdivision
set_option maxRecDepth 32768


def marked041 (x y : Fin 19) : Prop :=
  (x = 15 ∧ y = 17) ∨ (x = 17 ∧ y = 15)
instance (x y) : Decidable (marked041 x y) := by unfold marked041; infer_instance

theorem marks041 : ∀ d : Fin 86,
    marked041 (vertex041 d) (vertex041 (table041.map.edge d)) ↔
      d ∈ table041.map.insertE darts041 := by decide +kernel

theorem source041 (et : List Color) :
    (cfmap selected041).map.CcRingTrace (cfcontract selected041)
      (cfring selected041).reverse et ↔
      ContractTrace graph041 marked041 boundary041.reverse et := by
  rw [contractTrace041]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces041 marked041 darts041
      marks041).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces041 marked041 darts041
      marks041 k,hk⟩


def marked043 (x y : Fin 19) : Prop :=
  (x = 15 ∧ y = 17) ∨ (x = 17 ∧ y = 15)
instance (x y) : Decidable (marked043 x y) := by unfold marked043; infer_instance

theorem marks043 : ∀ d : Fin 86,
    marked043 (vertex043 d) (vertex043 (table043.map.edge d)) ↔
      d ∈ table043.map.insertE darts043 := by decide +kernel

theorem source043 (et : List Color) :
    (cfmap selected043).map.CcRingTrace (cfcontract selected043)
      (cfring selected043).reverse et ↔
      ContractTrace graph043 marked043 boundary043.reverse et := by
  rw [contractTrace043]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces043 marked043 darts043
      marks043).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces043 marked043 darts043
      marks043 k,hk⟩


def marked063 (x y : Fin 20) : Prop :=
  (x = 16 ∧ y = 18) ∨ (x = 18 ∧ y = 16)
instance (x y) : Decidable (marked063 x y) := by unfold marked063; infer_instance

theorem marks063 : ∀ d : Fin 90,
    marked063 (vertex063 d) (vertex063 (table063.map.edge d)) ↔
      d ∈ table063.map.insertE darts063 := by decide +kernel

theorem source063 (et : List Color) :
    (cfmap selected063).map.CcRingTrace (cfcontract selected063)
      (cfring selected063).reverse et ↔
      ContractTrace graph063 marked063 boundary063.reverse et := by
  rw [contractTrace063]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces063 marked063 darts063
      marks063).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces063 marked063 darts063
      marks063 k,hk⟩


def marked166 (x y : Fin 22) : Prop :=
  (x = 0 ∧ y = 18) ∨ (x = 18 ∧ y = 0) ∨
  (x = 7 ∧ y = 17) ∨ (x = 17 ∧ y = 7) ∨
  (x = 9 ∧ y = 17) ∨ (x = 17 ∧ y = 9) ∨
  (x = 11 ∧ y = 18) ∨ (x = 18 ∧ y = 11)
instance (x y) : Decidable (marked166 x y) := by unfold marked166; infer_instance

theorem marks166 : ∀ d : Fin 100,
    marked166 (vertex166 d) (vertex166 (table166.map.edge d)) ↔
      d ∈ table166.map.insertE darts166 := by decide +kernel

theorem source166 (et : List Color) :
    (cfmap selected166).map.CcRingTrace (cfcontract selected166)
      (cfring selected166).reverse et ↔
      ContractTrace graph166 marked166 boundary166.reverse et := by
  rw [contractTrace166]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces166 marked166 darts166
      marks166).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces166 marked166 darts166
      marks166 k,hk⟩


def marked207 (x y : Fin 23) : Prop :=
  (x = 0 ∧ y = 19) ∨ (x = 19 ∧ y = 0) ∨
  (x = 8 ∧ y = 18) ∨ (x = 18 ∧ y = 8) ∨
  (x = 10 ∧ y = 18) ∨ (x = 18 ∧ y = 10) ∨
  (x = 12 ∧ y = 19) ∨ (x = 19 ∧ y = 12)
instance (x y) : Decidable (marked207 x y) := by unfold marked207; infer_instance

theorem marks207 : ∀ d : Fin 104,
    marked207 (vertex207 d) (vertex207 (table207.map.edge d)) ↔
      d ∈ table207.map.insertE darts207 := by decide +kernel

theorem source207 (et : List Color) :
    (cfmap selected207).map.CcRingTrace (cfcontract selected207)
      (cfring selected207).reverse et ↔
      ContractTrace graph207 marked207 boundary207.reverse et := by
  rw [contractTrace207]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces207 marked207 darts207
      marks207).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces207 marked207 darts207
      marks207 k,hk⟩


def marked352 (x y : Fin 21) : Prop :=
  (x = 12 ∧ y = 16) ∨ (x = 16 ∧ y = 12)
instance (x y) : Decidable (marked352 x y) := by unfold marked352; infer_instance

theorem marks352 : ∀ d : Fin 96,
    marked352 (vertex352 d) (vertex352 (table352.map.edge d)) ↔
      d ∈ table352.map.insertE darts352 := by decide +kernel

theorem source352 (et : List Color) :
    (cfmap selected352).map.CcRingTrace (cfcontract selected352)
      (cfring selected352).reverse et ↔
      ContractTrace graph352 marked352 boundary352.reverse et := by
  rw [contractTrace352]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces352 marked352 darts352
      marks352).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces352 marked352 darts352
      marks352 k,hk⟩


def marked374 (x y : Fin 22) : Prop :=
  (x = 13 ∧ y = 17) ∨ (x = 17 ∧ y = 13)
instance (x y) : Decidable (marked374 x y) := by unfold marked374; infer_instance

theorem marks374 : ∀ d : Fin 100,
    marked374 (vertex374 d) (vertex374 (table374.map.edge d)) ↔
      d ∈ table374.map.insertE darts374 := by decide +kernel

theorem source374 (et : List Color) :
    (cfmap selected374).map.CcRingTrace (cfcontract selected374)
      (cfring selected374).reverse et ↔
      ContractTrace graph374 marked374 boundary374.reverse et := by
  rw [contractTrace374]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces374 marked374 darts374
      marks374).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces374 marked374 darts374
      marks374 k,hk⟩


def marked483 (x y : Fin 22) : Prop :=
  (x = 13 ∧ y = 16) ∨ (x = 16 ∧ y = 13)
instance (x y) : Decidable (marked483 x y) := by unfold marked483; infer_instance

theorem marks483 : ∀ d : Fin 100,
    marked483 (vertex483 d) (vertex483 (table483.map.edge d)) ↔
      d ∈ table483.map.insertE darts483 := by decide +kernel

theorem source483 (et : List Color) :
    (cfmap selected483).map.CcRingTrace (cfcontract selected483)
      (cfring selected483).reverse et ↔
      ContractTrace graph483 marked483 boundary483.reverse et := by
  rw [contractTrace483]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces483 marked483 darts483
      marks483).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces483 marked483 darts483
      marks483 k,hk⟩


def marked529 (x y : Fin 22) : Prop :=
  (x = 13 ∧ y = 17) ∨ (x = 17 ∧ y = 13)
instance (x y) : Decidable (marked529 x y) := by unfold marked529; infer_instance

theorem marks529 : ∀ d : Fin 100,
    marked529 (vertex529 d) (vertex529 (table529.map.edge d)) ↔
      d ∈ table529.map.insertE darts529 := by decide +kernel

theorem source529 (et : List Color) :
    (cfmap selected529).map.CcRingTrace (cfcontract selected529)
      (cfring selected529).reverse et ↔
      ContractTrace graph529 marked529 boundary529.reverse et := by
  rw [contractTrace529]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces529 marked529 darts529
      marks529).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces529 marked529 darts529
      marks529 k,hk⟩


def marked544 (x y : Fin 23) : Prop :=
  (x = 14 ∧ y = 17) ∨ (x = 17 ∧ y = 14)
instance (x y) : Decidable (marked544 x y) := by unfold marked544; infer_instance

theorem marks544 : ∀ d : Fin 104,
    marked544 (vertex544 d) (vertex544 (table544.map.edge d)) ↔
      d ∈ table544.map.insertE darts544 := by decide +kernel

theorem source544 (et : List Color) :
    (cfmap selected544).map.CcRingTrace (cfcontract selected544)
      (cfring selected544).reverse et ↔
      ContractTrace graph544 marked544 boundary544.reverse et := by
  rw [contractTrace544]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces544 marked544 darts544
      marks544).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces544 marked544 darts544
      marks544 k,hk⟩


def marked583 (x y : Fin 20) : Prop :=
  (x = 11 ∧ y = 17) ∨ (x = 17 ∧ y = 11)
instance (x y) : Decidable (marked583 x y) := by unfold marked583; infer_instance

theorem marks583 : ∀ d : Fin 92,
    marked583 (vertex583 d) (vertex583 (table583.map.edge d)) ↔
      d ∈ table583.map.insertE darts583 := by decide +kernel

theorem source583 (et : List Color) :
    (cfmap selected583).map.CcRingTrace (cfcontract selected583)
      (cfring selected583).reverse et ↔
      ContractTrace graph583 marked583 boundary583.reverse et := by
  rw [contractTrace583]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces583 marked583 darts583
      marks583).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces583 marked583 darts583
      marks583 k,hk⟩


def marked592 (x y : Fin 21) : Prop :=
  (x = 12 ∧ y = 18) ∨ (x = 18 ∧ y = 12)
instance (x y) : Decidable (marked592 x y) := by unfold marked592; infer_instance

theorem marks592 : ∀ d : Fin 96,
    marked592 (vertex592 d) (vertex592 (table592.map.edge d)) ↔
      d ∈ table592.map.insertE darts592 := by decide +kernel

theorem source592 (et : List Color) :
    (cfmap selected592).map.CcRingTrace (cfcontract selected592)
      (cfring selected592).reverse et ↔
      ContractTrace graph592 marked592 boundary592.reverse et := by
  rw [contractTrace592]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces592 marked592 darts592
      marks592).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces592 marked592 darts592
      marks592 k,hk⟩


local instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c : V) : DecidableRel (subdivide G a b c).Adj := fun x y => by
  cases x <;> cases y <;> dsimp [subdivide, removed] <;> infer_instance


def vertices041_063 : Option (Fin 19) ≃ Fin 20 where
  toFun
    | none => 6
    | some i => ConfigurationTable.lookup "ABCDEFHIJKLMNOPQRST" i
  invFun i := if i = 6 then none else
    some (ConfigurationTable.lookup "ABCDEFAGHIJKLMNOPQRS" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion041_063 : (subdivide graph041 6 5 14) ≃g graph063 where
  toEquiv := vertices041_063
  map_rel_iff' := by decide +kernel

theorem triangle041_063 :
    (62 : Fin 86) ∈ ring041 ∧ table041.map.edge 62 = 63 ∧
      IsCyclicChain (fun x y => y = table041.map.node x) [63, 71, 64] ∧
      [63, 71, 64].map vertex041 = [5, 14, 6] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks041_063 : ∀ x y : Option (Fin 19),
    lifted marked041 x y ↔ marked063 (insertion041_063 x) (insertion041_063 y) := by
  decide +kernel

def tail041_063 : List (Fin 19) := [4, 3, 2, 1, 0, 10, 9, 8, 7]

theorem lower041_063 : boundary041.reverse.rotate 8 =
    6 :: 5 :: tail041_063 := by decide +kernel

theorem upper041_063 :
    ((BoundaryTriangleRepair.ports (6 : Fin 19) 5 tail041_063).map
      insertion041_063).reverse.rotate 5 = boundary063.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend041_063
    (repair : RepairsContract graph063 marked063 boundary063.reverse) :
    RepairsContract graph041 marked041 boundary041.reverse := by
  apply rotate_back _ _ _ 8
  rw [lower041_063]
  apply descent graph041 marked041 6 5 14 tail041_063
    (by decide +kernel) (by decide +kernel)
  exact KempeBoundaryReflection.transport_reverse insertion041_063
    (lifted marked041) marked063 marks041_063
    _ _ 5 upper041_063 repair


def vertices043_063 : Option (Fin 19) ≃ Fin 20 where
  toFun
    | none => 4
    | some i => ConfigurationTable.lookup "ABCDFGHIJKLMNOPQRST" i
  invFun i := if i = 4 then none else
    some (ConfigurationTable.lookup "ABCDAEFGHIJKLMNOPQRS" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion043_063 : (subdivide graph043 3 4 13) ≃g graph063 where
  toEquiv := vertices043_063
  map_rel_iff' := by decide +kernel

theorem triangle043_063 :
    (44 : Fin 86) ∈ ring043 ∧ table043.map.edge 44 = 45 ∧
      IsCyclicChain (fun x y => y = table043.map.node x) [45, 64, 46] ∧
      [45, 64, 46].map vertex043 = [4, 13, 3] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks043_063 : ∀ x y : Option (Fin 19),
    lifted marked043 x y ↔ marked063 (insertion043_063 x) (insertion043_063 y) := by
  decide +kernel

def tail043_063 : List (Fin 19) := [5, 6, 7, 8, 9, 10, 0, 1, 2]

theorem lower043_063 : boundary043.reverse.rotate 10 =
    3 :: 4 :: tail043_063 := by decide +kernel

theorem upper043_063 :
    ((BoundaryTriangleRepair.ports (3 : Fin 19) 4 tail043_063).map
      insertion043_063).rotate 10 = boundary063.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend043_063
    (repair : RepairsContract graph063 marked063 boundary063.reverse) :
    RepairsContract graph043 marked043 boundary043.reverse := by
  apply rotate_back _ _ _ 10
  rw [lower043_063]
  apply descent graph043 marked043 3 4 13 tail043_063
    (by decide +kernel) (by decide +kernel)
  exact transport insertion043_063
    (lifted marked043) marked063 marks043_063
    _ _ 10 upper043_063 repair


def vertices483_544 : Option (Fin 22) ≃ Fin 23 where
  toFun
    | none => 9
    | some i => ConfigurationTable.lookup "ABCDEFGHIKLMNOPQRSTUVW" i
  invFun i := if i = 9 then none else
    some (ConfigurationTable.lookup "ABCDEFGHIAJKLMNOPQRSTUV" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion483_544 : (subdivide graph483 9 8 18) ≃g graph544 where
  toEquiv := vertices483_544
  map_rel_iff' := by decide +kernel

theorem triangle483_544 :
    (61 : Fin 100) ∈ ring483 ∧ table483.map.edge 61 = 60 ∧
      IsCyclicChain (fun x y => y = table483.map.node x) [60, 59, 62] ∧
      [60, 59, 62].map vertex483 = [8, 18, 9] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks483_544 : ∀ x y : Option (Fin 22),
    lifted marked483 x y ↔ marked544 (insertion483_544 x) (insertion483_544 y) := by
  decide +kernel

def tail483_544 : List (Fin 22) := [7, 6, 5, 4, 3, 2, 1, 0, 12, 11, 10]

theorem lower483_544 : boundary483.reverse.rotate 8 =
    9 :: 8 :: tail483_544 := by decide +kernel

theorem upper483_544 :
    ((BoundaryTriangleRepair.ports (9 : Fin 22) 8 tail483_544).map
      insertion483_544).rotate 6 = boundary544.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend483_544
    (repair : RepairsContract graph544 marked544 boundary544.reverse) :
    RepairsContract graph483 marked483 boundary483.reverse := by
  apply rotate_back _ _ _ 8
  rw [lower483_544]
  apply descent graph483 marked483 9 8 18 tail483_544
    (by decide +kernel) (by decide +kernel)
  exact transport insertion483_544
    (lifted marked483) marked544 marks483_544
    _ _ 6 upper483_544 repair


def vertices529_544 : Option (Fin 22) ≃ Fin 23 where
  toFun
    | none => 13
    | some i => ConfigurationTable.lookup "BAMLKJIHGFEDCOUTSRQPWV" i
  invFun i := if i = 13 then none else
    some (ConfigurationTable.lookup "BAMLKJIHGFEDCANTSRQPOVU" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion529_544 : (subdivide graph529 1 2 14) ≃g graph544 where
  toEquiv := vertices529_544
  map_rel_iff' := by decide +kernel

theorem triangle529_544 :
    (60 : Fin 100) ∈ ring529 ∧ table529.map.edge 60 = 61 ∧
      IsCyclicChain (fun x y => y = table529.map.node x) [61, 69, 62] ∧
      [61, 69, 62].map vertex529 = [2, 14, 1] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks529_544 : ∀ x y : Option (Fin 22),
    lifted marked529 x y ↔ marked544 (insertion529_544 x) (insertion529_544 y) := by
  decide +kernel

def tail529_544 : List (Fin 22) := [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0]

theorem lower529_544 : boundary529.reverse.rotate 4 =
    1 :: 2 :: tail529_544 := by decide +kernel

theorem upper529_544 :
    ((BoundaryTriangleRepair.ports (1 : Fin 22) 2 tail529_544).map
      insertion529_544).rotate 10 = boundary544.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend529_544
    (repair : RepairsContract graph544 marked544 boundary544.reverse) :
    RepairsContract graph529 marked529 boundary529.reverse := by
  apply rotate_back _ _ _ 4
  rw [lower529_544]
  apply descent graph529 marked529 1 2 14 tail529_544
    (by decide +kernel) (by decide +kernel)
  exact transport insertion529_544
    (lifted marked529) marked544 marks529_544
    _ _ 10 upper529_544 repair


def vertices166_207 : Option (Fin 22) ≃ Fin 23 where
  toFun
    | none => 7
    | some i => ConfigurationTable.lookup "ABCDEFGIJKLMNOPQRSTUVW" i
  invFun i := if i = 7 then none else
    some (ConfigurationTable.lookup "ABCDEFGAHIJKLMNOPQRSTUV" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion166_207 : (subdivide graph166 6 7 16) ≃g graph207 where
  toEquiv := vertices166_207
  map_rel_iff' := by decide +kernel

theorem triangle166_207 :
    (72 : Fin 100) ∈ ring166 ∧ table166.map.edge 72 = 73 ∧
      IsCyclicChain (fun x y => y = table166.map.node x) [73, 81, 74] ∧
      [73, 81, 74].map vertex166 = [7, 16, 6] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks166_207 : ∀ x y : Option (Fin 22),
    lifted marked166 x y ↔ marked207 (insertion166_207 x) (insertion166_207 y) := by
  decide +kernel

def tail166_207 : List (Fin 22) := [8, 9, 10, 11, 12, 0, 1, 2, 3, 4, 5]

theorem lower166_207 : boundary166.reverse.rotate 6 =
    6 :: 7 :: tail166_207 := by decide +kernel

theorem upper166_207 :
    ((BoundaryTriangleRepair.ports (6 : Fin 22) 7 tail166_207).map
      insertion166_207).rotate 8 = boundary207.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend166_207
    (repair : RepairsContract graph207 marked207 boundary207.reverse) :
    RepairsContract graph166 marked166 boundary166.reverse := by
  apply rotate_back _ _ _ 6
  rw [lower166_207]
  apply descent graph166 marked166 6 7 16 tail166_207
    (by decide +kernel) (by decide +kernel)
  exact transport insertion166_207
    (lifted marked166) marked207 marks166_207
    _ _ 8 upper166_207 repair


def vertices352_374 : Option (Fin 21) ≃ Fin 22 where
  toFun
    | none => 3
    | some i => ConfigurationTable.lookup "ABCEFGHIJKLMNOPQRSTUV" i
  invFun i := if i = 3 then none else
    some (ConfigurationTable.lookup "ABCADEFGHIJKLMNOPQRSTU" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion352_374 : (subdivide graph352 2 3 14) ≃g graph374 where
  toEquiv := vertices352_374
  map_rel_iff' := by decide +kernel

theorem triangle352_374 :
    (38 : Fin 96) ∈ ring352 ∧ table352.map.edge 38 = 39 ∧
      IsCyclicChain (fun x y => y = table352.map.node x) [39, 59, 40] ∧
      [39, 59, 40].map vertex352 = [3, 14, 2] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks352_374 : ∀ x y : Option (Fin 21),
    lifted marked352 x y ↔ marked374 (insertion352_374 x) (insertion352_374 y) := by
  decide +kernel

def tail352_374 : List (Fin 21) := [4, 5, 6, 7, 8, 9, 10, 11, 0, 1]

theorem lower352_374 : boundary352.reverse.rotate 11 =
    2 :: 3 :: tail352_374 := by decide +kernel

theorem upper352_374 :
    ((BoundaryTriangleRepair.ports (2 : Fin 21) 3 tail352_374).map
      insertion352_374).rotate 11 = boundary374.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend352_374
    (repair : RepairsContract graph374 marked374 boundary374.reverse) :
    RepairsContract graph352 marked352 boundary352.reverse := by
  apply rotate_back _ _ _ 11
  rw [lower352_374]
  apply descent graph352 marked352 2 3 14 tail352_374
    (by decide +kernel) (by decide +kernel)
  exact transport insertion352_374
    (lifted marked352) marked374 marks352_374
    _ _ 11 upper352_374 repair


def vertices583_592 : Option (Fin 20) ≃ Fin 21 where
  toFun
    | none => 5
    | some i => ConfigurationTable.lookup "ABCDEGHIJKLMNOPQRSTU" i
  invFun i := if i = 5 then none else
    some (ConfigurationTable.lookup "ABCDEAFGHIJKLMNOPQRST" i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion583_592 : (subdivide graph583 4 5 13) ≃g graph592 where
  toEquiv := vertices583_592
  map_rel_iff' := by decide +kernel

theorem triangle583_592 :
    (36 : Fin 92) ∈ ring583 ∧ table583.map.edge 36 = 37 ∧
      IsCyclicChain (fun x y => y = table583.map.node x) [37, 51, 38] ∧
      [37, 51, 38].map vertex583 = [5, 13, 4] := by
  unfold IsCyclicChain
  decide +kernel

theorem marks583_592 : ∀ x y : Option (Fin 20),
    lifted marked583 x y ↔ marked592 (insertion583_592 x) (insertion583_592 y) := by
  decide +kernel

def tail583_592 : List (Fin 20) := [6, 7, 8, 9, 10, 0, 1, 2, 3]

theorem lower583_592 : boundary583.reverse.rotate 4 =
    4 :: 5 :: tail583_592 := by decide +kernel

theorem upper583_592 :
    ((BoundaryTriangleRepair.ports (4 : Fin 20) 5 tail583_592).map
      insertion583_592).rotate 8 = boundary592.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend583_592
    (repair : RepairsContract graph592 marked592 boundary592.reverse) :
    RepairsContract graph583 marked583 boundary583.reverse := by
  apply rotate_back _ _ _ 4
  rw [lower583_592]
  apply descent graph583 marked583 4 5 13 tail583_592
    (by decide +kernel) (by decide +kernel)
  exact transport insertion583_592
    (lifted marked583) marked592 marks583_592
    _ _ 8 upper583_592 repair


theorem base063 : CfReducible selected063 := by
  change CfReducible cf063
  exact Bulk.Cfg062.reducible 62 (by decide) (by decide)

theorem repair063 : RepairsContract graph063 marked063 boundary063.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base063.coclosure et ((source063 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace063 es).mp hs,ho⟩


theorem base207 : CfReducible selected207 := by
  change CfReducible cf207
  exact Bulk.Cfg206.reducible 206 (by decide) (by decide)

theorem repair207 : RepairsContract graph207 marked207 boundary207.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base207.coclosure et ((source207 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace207 es).mp hs,ho⟩


theorem base374 : CfReducible selected374 := by
  change CfReducible cf374
  exact Bulk.Cfg373.reducible 373 (by decide) (by decide)

theorem repair374 : RepairsContract graph374 marked374 boundary374.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base374.coclosure et ((source374 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace374 es).mp hs,ho⟩


theorem base544 : CfReducible selected544 := by
  change CfReducible cf544
  exact Bulk.Cfg543.reducible 543 (by decide) (by decide)

theorem repair544 : RepairsContract graph544 marked544 boundary544.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base544.coclosure et ((source544 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace544 es).mp hs,ho⟩


theorem base592 : CfReducible selected592 := by
  change CfReducible cf592
  exact Bulk.Cfg591.reducible 591 (by decide) (by decide)

theorem repair592 : RepairsContract graph592 marked592 boundary592.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base592.coclosure et ((source592 et).mpr ht) outside closed start
  exact ⟨es,(ringTrace592 es).mp hs,ho⟩


theorem repair041 : RepairsContract graph041 marked041 boundary041.reverse :=
  descend041_063 repair063

theorem reducible041 : CfReducible selected041 := by
  refine ⟨valid041,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair041 et ((source041 et).mp ht) outside closed start
  exact ⟨es,(ringTrace041 es).mpr hs,ho⟩


theorem repair043 : RepairsContract graph043 marked043 boundary043.reverse :=
  descend043_063 repair063

theorem reducible043 : CfReducible selected043 := by
  refine ⟨valid043,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair043 et ((source043 et).mp ht) outside closed start
  exact ⟨es,(ringTrace043 es).mpr hs,ho⟩


theorem repair483 : RepairsContract graph483 marked483 boundary483.reverse :=
  descend483_544 repair544

theorem reducible483 : CfReducible selected483 := by
  refine ⟨valid483,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair483 et ((source483 et).mp ht) outside closed start
  exact ⟨es,(ringTrace483 es).mpr hs,ho⟩


theorem repair529 : RepairsContract graph529 marked529 boundary529.reverse :=
  descend529_544 repair544

theorem reducible529 : CfReducible selected529 := by
  refine ⟨valid529,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair529 et ((source529 et).mp ht) outside closed start
  exact ⟨es,(ringTrace529 es).mpr hs,ho⟩


theorem repair166 : RepairsContract graph166 marked166 boundary166.reverse :=
  descend166_207 repair207

theorem reducible166 : CfReducible selected166 := by
  refine ⟨valid166,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair166 et ((source166 et).mp ht) outside closed start
  exact ⟨es,(ringTrace166 es).mpr hs,ho⟩


theorem repair352 : RepairsContract graph352 marked352 boundary352.reverse :=
  descend352_374 repair374

theorem reducible352 : CfReducible selected352 := by
  refine ⟨valid352,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair352 et ((source352 et).mp ht) outside closed start
  exact ⟨es,(ringTrace352 es).mpr hs,ho⟩


theorem repair583 : RepairsContract graph583 marked583 boundary583.reverse :=
  descend583_592 repair592

theorem reducible583 : CfReducible selected583 := by
  refine ⟨valid583,fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair583 et ((source583 et).mp ht) outside closed start
  exact ⟨es,(ringTrace583 es).mpr hs,ho⟩


end FourColor.TriangleChainERepair
