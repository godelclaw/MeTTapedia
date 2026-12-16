import Mettapedia.Combinatorics.WitnessRigidity.SpinCatalogue

/-!
# Kernel checks for contractions through eight signs

Each row covers all slots and all ternary coefficient vectors.
The hints can be regenerated with spin_certificate.py.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Spin.Packed

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private theorem row_1_0_0 : Rows 1 0 0x0 (catalogue 2) :=
  rows_of_checks
    [0x10] (by decide +kernel)

private theorem row_2_0_0 : Rows 2 0 0x0 (catalogue 3) :=
  rows_of_checks
    [0x1000001084400000a4200000052110000021080,
     0x1000001084000002a4220000152110000021080] (by decide +kernel)

private theorem row_3_3_0 : Rows 3 3 0x8088d0d1 (catalogue 4) :=
  rows_of_checks
    [0x180005900c8000008c42000006421400002b819800018c14c00008e426000126412000093a083,
     0x180005908480002e8420600007205300002381900005d08500000ae426000126412000093a083,
     0x180001d484c0000ea06600005703300002b90900001d08400000ca42800005621040000932093] (by decide +kernel)

private theorem row_4_3_0 : Rows 4 3 0x8088d0d1 (catalogue 5) :=
  rows_of_checks
    [0x4000492614000b2410c8005609c58000924c30000413874000249b0a0001920864000924c2c000493618000209cba3033333333,
     0x40004906340002bc10c8005601cd80008630e8000472818000248b1a00011e0864000920c6c0004319740002b940c3313333333,
     0x600139075600014032a00009061d000090c43000085621900014032b0000a059500004832e800049621800042310c3333333233,
     0x180025584d80030e84360009563160004ba10d80065184dc00328c62e000936417000c9320b00009021d00004832e8000430874000218cba000104a1d00008272e800049603200024b10900016180c8000b0c42400138741200094ba093] (by decide +kernel)

private theorem row_4_4_0 : Rows 4 4 0x8890d9da (catalogue 5) :=
  rows_of_checks
    [0x3000a4013b000219085c0025008ec00095207200043210a00021890580010c482a000795212000ac81bb8006590c58002720aee000842072000130caa80065894580008c3268000784212000acb818000021908640010ea430000862419000439a0c4,
     0x20001403ab80061cc1480024a12e80019720530009c032b000611885000290c43200058721820003c902b80061584d80012ac06e0006821560003c290800056580cc0012a0c6c000652814000c2839b800561c0c80030a0e68001862419000439a0c4,
     0x200024039b00065d00c80028d0432001875033000ac031b80011e48600028612e800182641440003ca01b00065180dc00108c26e0006841360003ca10800056580c8001080e6c001864219000ca031b800561c0cc0010ea430000634814000c183aa4,
     0x20004321090001a490580028d043000069421600043a10b00052188600010e482c00068421300043a9098005e4945c0008d2432001794317000cba18b800121c8640032e4a2e000695212600040ab1a000184e15000290c06000081365400030ac1a4] (by decide +kernel)

private theorem row_4_4_1 : Rows 4 4 0x808890d8d9da (catalogue 5) :=
  rows_of_checks
    [0x100001a108440010860e60006952120004a98384,
     0xc000f206ac00195631620004b812b0000dc2158000f0a426001640836000ba948b4,
     0xc000f20a6c00193651640004b821b00015c20d8000f28426000750936000b9a48b4,
     0x180025d484c000f2a4240009642100003c210834] (by decide +kernel)

private theorem row_4_4_2 : Rows 4 4 0xc89098d1d99a (catalogue 5) :=
  rows_of_checks
    [0x80030e8436000492077000ab148b8001a481584000d0826e001742917000b1a48b4,
     0xc002d2862c6001690357000a481bb000659086c0008c126e000640937000b1a48b4,
     0xc0025008ec00097521b0001b84ab8001a4905c000d00a6ca00064093700032940b4,
     0xc002500cac00086521b00093042b800124985c000900e6e00046093700023940b34] (by decide +kernel)

private theorem row_5_3_0 : Rows 5 3 0x8088d0d1 (catalogue 6) :=
  rows_of_checks
    [0x1333333333344444444443033333333,
     0x1333333333344444444443313333333,
     0x1333333333344444444443333333233,
     0x400a42861a00a1d384b0014e98258014870c340052b609600a15b84b444444444444444444443,
     0x4cccccccc01a42861a00521c30d3333330050ea41d800a7500ec0052b807600a15c83b3333333] (by decide +kernel)

private theorem row_5_4_0 : Rows 5 4 0x8890d9da (catalogue 6) :=
  rows_of_checks
    [0x1001ad20850014c49028006b58214005312c0a44444444444444444044444,
     0x10061a90850010c494280086a421400c31250a44444444144444444444444,
     0x1001e69085000d2944280069a4214003ca510a44444444244444444444444,
     0x1001aa10850014f08428006b8421400534210a44444444444444443444444,
     0x1006a10d8580352c086c01a960256005c21b0b002e5810d80172c04ac01a953076005ca983b802e54d85c0350e086e01a87025700d4a9b0b802e1c10dc0170e04ae01a843077005c2183b0055ea086000c9700700062b805800a05c1bc001ae108400283506f00063a80580032d401c0055ae086000f508420015a9603000a5cb0184] (by decide +kernel)

private theorem row_5_4_1 : Rows 5 4 0x808890d8d9da (catalogue 6) :=
  rows_of_checks
    [0x1044444,
     0x1441444444,
     0x1442444444,
     0x1444434,
     0x4006b84212003d421094] (by decide +kernel)

private theorem row_5_4_2 : Rows 5 4 0xc89098d1d99a (catalogue 6) :=
  rows_of_checks
    [0x1444404444,
     0x1414444444,
     0x1444442444,
     0x1444444434,
     0x400a87521e00dc3a90f4] (by decide +kernel)

private theorem row_5_5_0 : Rows 5 5 0x889098e1e2e3 (catalogue 6) :=
  rows_of_checks
    [0x1002dd4824c0136ea42600a642092004d3210905,
     0x880124c8370009a64138004d329085,
     0x900128c4370009a62158004d3a1085,
     0x98012c84370009a42178004db21085,
     0x1002a1908480114c842600a9752130045ba90945] (by decide +kernel)

private theorem row_5_5_1 : Rows 5 5 0x80889098e0e1e2e3 (catalogue 6) :=
  rows_of_checks
    [0x100022990844014c86126008b75212005ba98485,
     0x80114c843001a264198005cba81b100269948480254c83300183750b600d132c0c5,
     0x802f70843001a462198005cb982b200269d08480294c43300185730b600ba5c10c5,
     0x802b70c43001a642198005ca983b30026d9084802d4843300156b821800c3a985b5,
     0x1802e5d484c0136ea42400b864210004d3210845] (by decide +kernel)

private theorem row_5_5_2 : Rows 5 5 0x8898d9daa2e3 (catalogue 6) :=
  rows_of_checks
    [0x400b96043600ca5b81b05,
     0x40084a7216005431a0b15,
     0x4a0153a709700d93a84b5,
     0x4c006a8205a0052c310a001a52885001528c42800658a214005cb102d5,
     0x601b38705700c9d382b45] (by decide +kernel)

private theorem row_5_5_3 : Rows 5 5 0x8088d098e0d9dae2e3 (catalogue 6) :=
  rows_of_checks
    [0x4200b87043700cad381b5,
     0x400974a21c00543210e15,
     0x4800a2741980021d30cc5,
     0x4e0096b143700d438a1b5,
     0x400a3861580041d30ac45] (by decide +kernel)

private theorem row_5_5_4 : Rows 5 5 0x8088e0d9daa2 (catalogue 6) :=
  rows_of_checks
    [0x4000694a2140029b5c0a5,
     0x401a47821420029b5c0a5,
     0x48006b582140032dc10a5,
     0x40064b821400523c10a35,
     0x4006b582140034ad10a45] (by decide +kernel)

private theorem row_5_5_5 : Rows 5 5 0xc08890d8e091d9e1dae2a3 (catalogue 6) :=
  rows_of_checks
    [0x2000435120b0021a9085801296c42c0075802b600d43290f001d2e0858012ac056c0086402b600431025b5,
     0x200435021b10021a900d801296c06c0075820b6005cba90f001d2e00d8012ac416c0086420b600431025b5,
     0x200435012b0021a88159001256c0ac0073840b6005cb210f001cae01580126c816c0086420b600432015b5,
     0x200dc3a10f00612c49d80309660ec0182b507600214385b30010aa41d80304ea16c0184730b600c23895b5,
     0x200d4ba10f00592c4a5802c96612c0162b509600214385b0010a9c25802c52a16c0164930b600b24895b45] (by decide +kernel)

private theorem row_6_3_0 : Rows 6 3 0x8088d0d1 (catalogue 7) :=
  rows_of_checks
    [0x13333333333333333333344444444443033333333,
     0x13333333333333333333344444444443313333333,
     0x13333333333333333333344444444443333333233,
     0x1444444555555444444444444444444443,
     0x1333333333333335533333355553333333,
     0x1333333333344333333333344443333333] (by decide +kernel)

private theorem row_6_4_0 : Rows 6 4 0x8890d9da (catalogue 7) :=
  rows_of_checks
    [0x14444555544444444444444444044444,
     0x14444555544444444144444444444444,
     0x14444555544444444244444444444444,
     0x14444555544444444444444443444444,
     0x155555555555555555555555555554,
     0x144444444444444444444444444444] (by decide +kernel)

private theorem row_6_4_1 : Rows 6 4 0x808890d8d9da (catalogue 7) :=
  rows_of_checks
    [0x1044444,
     0x1441444444,
     0x1442444444,
     0x1444434,
     0x1554,
     0x1444] (by decide +kernel)

private theorem row_6_4_2 : Rows 6 4 0xc89098d1d99a (catalogue 7) :=
  rows_of_checks
    [0x1444404444,
     0x1414444444,
     0x1444442444,
     0x1444444434,
     0x1554,
     0x1444] (by decide +kernel)

private theorem row_6_5_0 : Rows 6 5 0x889098e1e2e3 (catalogue 7) :=
  rows_of_checks
    [0x1555505,
     0x115555,
     0x125555,
     0x135555,
     0x1555545,
     0x40da6428100e53214085] (by decide +kernel)

private theorem row_6_5_1 : Rows 6 5 0x80889098e0e1e2e3 (catalogue 7) :=
  rows_of_checks
    [0x1055555,
     0x1555155555,
     0x1555255555,
     0x1555355555,
     0x1555545,
     0x61cb75281306dba94095] (by decide +kernel)

private theorem row_6_5_2 : Rows 6 5 0x8898d9daa2e3 (catalogue 7) :=
  rows_of_checks
    [0x15505,
     0x15515,
     0x12555,
     0x135555555,
     0x15545,
     0x15] (by decide +kernel)

private theorem row_6_5_3 : Rows 6 5 0x8088d098e0d9dae2e3 (catalogue 7) :=
  rows_of_checks
    [0x10555,
     0x15515,
     0x12555,
     0x13555,
     0x15545,
     0x15] (by decide +kernel)

private theorem row_6_5_4 : Rows 6 5 0x8088e0d9daa2 (catalogue 7) :=
  rows_of_checks
    [0x10555,
     0x15155,
     0x12555,
     0x15535,
     0x15545,
     0x15] (by decide +kernel)

private theorem row_6_5_5 : Rows 6 5 0xc08890d8e091d9e1dae2a3 (catalogue 7) :=
  rows_of_checks
    [0x105555555555,
     0x151555555555,
     0x155255555555,
     0x155555355555,
     0x155555555545,
     0x60db9642150e5cb210a5] (by decide +kernel)

private theorem row_6_6_0 : Rows 6 6 0x889098a0e9eaebec (catalogue 7) :=
  rows_of_checks
    [0x182190c32c8190c85424197530cb306cba950906,
     0x220e43295086,
     0x240e43a15086,
     0x260e4b215086,
     0x280ec3215086,
     0x186e5d4b04c3b2ea54241a8642c120e432150956] (by decide +kernel)

private theorem row_6_6_1 : Rows 6 6 0x80889098a0e8e9eaebec (catalogue 7) :=
  rows_of_checks
    [0x10032190a84032ea419641c8642a120cba986586,
     0x2306cba15096,
     0x2506cb295096,
     0x2706c3a95096,
     0x29064ba95096,
     0x102a190b048190c854241a8642c100e432150856] (by decide +kernel)

private theorem row_6_6_2 : Rows 6 6 0x8890e9e2e3ab (catalogue 7) :=
  rows_of_checks
    [0x106,
     0x116,
     0x126,
     0x136,
     0x146,
     0x156] (by decide +kernel)

private theorem row_6_6_3 : Rows 6 6 0x8090989199e1e9e2eae3ebac (catalogue 7) :=
  rows_of_checks
    [0x106,
     0x116,
     0x126,
     0x136,
     0x146,
     0x156] (by decide +kernel)

private theorem row_6_6_4 : Rows 6 6 0x889098e89199a1e2eae3ebec (catalogue 7) :=
  rows_of_checks
    [0x106,
     0x116,
     0x126,
     0x136,
     0x146,
     0x156] (by decide +kernel)

private theorem row_6_6_5 : Rows 6 6 0x98e091a9eae3 (catalogue 7) :=
  rows_of_checks
    [0x106,
     0x116,
     0x126,
     0x136,
     0x146,
     0x156] (by decide +kernel)

private theorem row_6_6_6 : Rows 6 6 0xc8d098e0e89199e1a9dae2eae3abac (catalogue 7) :=
  rows_of_checks
    [0x106,
     0x116,
     0x126,
     0x136,
     0x146,
     0x156] (by decide +kernel)

private theorem row_6_6_7 : Rows 6 6 0x8088d098a0e8d199a1e9dae2aaa3ebec (catalogue 7) :=
  rows_of_checks
    [0x21065cb290a6,
     0x230ed43a90a6,
     0x306d43210a26,
     0x270ed4ba10a6,
     0x290edc3a10a6,
     0x306543a10a56] (by decide +kernel)

private theorem row_7_3_0 : Rows 7 3 0x8088d0d1 (catalogue 8) :=
  rows_of_checks
    [0x133333333333333333333333333333344444444443033333333,
     0x133333333333333333333333333333344444444443313333333,
     0x133333333333333333333333333333344444444443333333233,
     0x1444444444444555555444444444444444444443,
     0x1333333333333333333335533333355553333333,
     0x1333333333333333344333333333344443333333,
     0x1333333333333443333333333333344443333333] (by decide +kernel)

private theorem row_7_4_0 : Rows 7 4 0x8890d9da (catalogue 8) :=
  rows_of_checks
    [0x144444444555544444444444444444044444,
     0x144444444555544444444144444444444444,
     0x144444444555544444444244444444444444,
     0x144444444555544444444444444443444444,
     0x155555555555555555555555555554,
     0x144444444444444444444444444444,
     0x144444444444444444444444444444] (by decide +kernel)

private theorem row_7_4_1 : Rows 7 4 0x808890d8d9da (catalogue 8) :=
  rows_of_checks
    [0x1044444,
     0x1441444444,
     0x1442444444,
     0x1444434,
     0x1554,
     0x1444,
     0x1444] (by decide +kernel)

private theorem row_7_4_2 : Rows 7 4 0xc89098d1d99a (catalogue 8) :=
  rows_of_checks
    [0x1444404444,
     0x1414444444,
     0x1444442444,
     0x1444444434,
     0x1554,
     0x1444,
     0x1444] (by decide +kernel)

private theorem row_7_5_0 : Rows 7 5 0x889098e1e2e3 (catalogue 8) :=
  rows_of_checks
    [0x1555505,
     0x115555,
     0x125555,
     0x135555,
     0x1555545,
     0x1665,
     0x1555] (by decide +kernel)

private theorem row_7_5_1 : Rows 7 5 0x80889098e0e1e2e3 (catalogue 8) :=
  rows_of_checks
    [0x1055555,
     0x1555155555,
     0x1555255555,
     0x1555355555,
     0x1555545,
     0x1665,
     0x1555] (by decide +kernel)

private theorem row_7_5_2 : Rows 7 5 0x8898d9daa2e3 (catalogue 8) :=
  rows_of_checks
    [0x15505,
     0x15515,
     0x12555,
     0x135555555,
     0x15545,
     0x15,
     0x15] (by decide +kernel)

private theorem row_7_5_3 : Rows 7 5 0x8088d098e0d9dae2e3 (catalogue 8) :=
  rows_of_checks
    [0x10555,
     0x15515,
     0x12555,
     0x13555,
     0x15545,
     0x15,
     0x15] (by decide +kernel)

private theorem row_7_5_4 : Rows 7 5 0x8088e0d9daa2 (catalogue 8) :=
  rows_of_checks
    [0x10555,
     0x15155,
     0x12555,
     0x15535,
     0x15545,
     0x15,
     0x15] (by decide +kernel)

private theorem row_7_5_5 : Rows 7 5 0xc08890d8e091d9e1dae2a3 (catalogue 8) :=
  rows_of_checks
    [0x105555555555,
     0x151555555555,
     0x155255555555,
     0x155555355555,
     0x155555555545,
     0x1665,
     0x1555] (by decide +kernel)

private theorem row_7_6_0 : Rows 7 6 0x889098a0e9eaebec (catalogue 8) :=
  rows_of_checks
    [0x1666606,
     0x1166,
     0x1266,
     0x1366,
     0x1466,
     0x1666656,
     0x4fc8642a10f643215086] (by decide +kernel)

private theorem row_7_6_1 : Rows 7 6 0x80889098a0e8e9eaebec (catalogue 8) :=
  rows_of_checks
    [0x1066666,
     0x1166,
     0x1266,
     0x1366,
     0x1466,
     0x1666656,
     0x7ed9752a137ecba95096] (by decide +kernel)

private theorem row_7_6_2 : Rows 7 6 0x8890e9e2e3ab (catalogue 8) :=
  rows_of_checks
    [0x106,
     0x116,
     0x126,
     0x136,
     0x146,
     0x156,
     0x16] (by decide +kernel)

private theorem row_7_6_3 : Rows 7 6 0x8090989199e1e9e2eae3ebac (catalogue 8) :=
  rows_of_checks
    [0x106,
     0x116,
     0x126,
     0x136,
     0x146,
     0x156,
     0x16] (by decide +kernel)

private theorem row_7_6_4 : Rows 7 6 0x889098e89199a1e2eae3ebec (catalogue 8) :=
  rows_of_checks
    [0x106,
     0x116,
     0x126,
     0x136,
     0x146,
     0x156,
     0x16] (by decide +kernel)

private theorem row_7_6_5 : Rows 7 6 0x98e091a9eae3 (catalogue 8) :=
  rows_of_checks
    [0x106,
     0x116,
     0x126,
     0x136,
     0x146,
     0x156,
     0x16] (by decide +kernel)

private theorem row_7_6_6 : Rows 7 6 0xc8d098e0e89199e1a9dae2eae3abac (catalogue 8) :=
  rows_of_checks
    [0x106,
     0x116,
     0x126,
     0x136,
     0x146,
     0x156,
     0x16] (by decide +kernel)

private theorem row_7_6_7 : Rows 7 6 0x8088d098a0e8d199a1e9dae2aaa3ebec (catalogue 8) :=
  rows_of_checks
    [0x1066,
     0x1166,
     0x1626,
     0x1366,
     0x1466,
     0x1656,
     0x6fda874215f6d43a10a6] (by decide +kernel)

private theorem row_7_7_0 : Rows 7 7 0x9098a0a8b0d1d9e1e9f1 (catalogue 8) :=
  rows_of_checks
    [0x1b2a19438cbb72ea1c640eca8642137edcba1097,
     0x1f6e5d4b849950ca5c247fdb974212f654321097,
     0x24f6543a1087,
     0x26f654b21087,
     0x28f65c321087,
     0x2af6d4321087,
     0x2cfe54321087] (by decide +kernel)

private theorem row_7_7_1 : Rows 7 7 0xc0889098a0a8b0d1d9e1e9f1 (catalogue 8) :=
  rows_of_checks
    [0x1b2a19038c83b72e81c63fdb974212f654321087,
     0x132a190b847b72e85c244eca8642117edcba1097,
     0x24f6543a1097,
     0x26f654b21097,
     0x28f65c321097,
     0x2af6d4321097,
     0x2cfe54321097] (by decide +kernel)

private theorem row_7_7_2 : Rows 7 7 0xc8d0d8e0e8f0d1d9e1e9f1dae2eaf2e3ebf3ecf4f5 (catalogue 8) :=
  rows_of_checks
    [0x207edcba90a7,
     0x22f6543290a7,
     0x24f6543a10a7,
     0x26f654b210a7,
     0x28f65c3210a7,
     0x2af6d43210a7,
     0x2fe543210a67] (by decide +kernel)

private theorem level_1 : Level catalogue 1 := by
  intro m hm gap
  have split : m = 0 ∨ m = 1 := by omega
  rcases split with rfl|rfl
  · simp only [catalogue, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact row_1_0_0
  · simp [catalogue]

private theorem level_2 : Level catalogue 2 := by
  intro m hm gap
  have split : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases split with rfl|rfl|rfl
  · simp only [catalogue, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact row_2_0_0
  · simp [catalogue]
  · simp [catalogue]

private theorem level_3 : Level catalogue 3 := by
  intro m hm gap
  have split : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases split with rfl|rfl|rfl
  · simp [catalogue]
  · simp [catalogue]
  · simp only [catalogue, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact row_3_3_0

private theorem level_4 : Level catalogue 4 := by
  intro m hm gap
  have split : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases split with rfl|rfl|rfl|rfl
  · simp [catalogue]
  · simp [catalogue]
  · simp only [catalogue, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact row_4_3_0
  · simp only [catalogue, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact ⟨row_4_4_0, row_4_4_1, row_4_4_2⟩

private theorem level_5 : Level catalogue 5 := by
  intro m hm gap
  have split : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
  rcases split with rfl|rfl|rfl|rfl|rfl
  · simp [catalogue]
  · simp [catalogue]
  · simp only [catalogue, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact row_5_3_0
  · simp only [catalogue, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact ⟨row_5_4_0, row_5_4_1, row_5_4_2⟩
  · simp only [catalogue, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact ⟨row_5_5_0, row_5_5_1, row_5_5_2, row_5_5_3, row_5_5_4, row_5_5_5⟩

private theorem level_6 : Level catalogue 6 := by
  intro m hm gap
  have split : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
  rcases split with rfl|rfl|rfl|rfl|rfl|rfl
  · simp [catalogue]
  · simp [catalogue]
  · simp only [catalogue, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact row_6_3_0
  · simp only [catalogue, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact ⟨row_6_4_0, row_6_4_1, row_6_4_2⟩
  · simp only [catalogue, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact ⟨row_6_5_0, row_6_5_1, row_6_5_2, row_6_5_3, row_6_5_4, row_6_5_5⟩
  · simp only [catalogue, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact ⟨row_6_6_0, row_6_6_1, row_6_6_2, row_6_6_3, row_6_6_4, row_6_6_5, row_6_6_6, row_6_6_7⟩

private theorem level_7 : Level catalogue 7 := by
  intro m hm gap
  have split : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
  rcases split with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simp [catalogue]
  · simp [catalogue]
  · simp only [catalogue, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact row_7_3_0
  · simp only [catalogue, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact ⟨row_7_4_0, row_7_4_1, row_7_4_2⟩
  · simp only [catalogue, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact ⟨row_7_5_0, row_7_5_1, row_7_5_2, row_7_5_3, row_7_5_4, row_7_5_5⟩
  · simp only [catalogue, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact ⟨row_7_6_0, row_7_6_1, row_7_6_2, row_7_6_3, row_7_6_4, row_7_6_5, row_7_6_6, row_7_6_7⟩
  · simp only [catalogue, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact ⟨row_7_7_0, row_7_7_1, row_7_7_2⟩

theorem levels (n : ℕ) (lo : 1 ≤ n) (hi : n < 8) : Level catalogue n := by
  have split : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases split with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact level_1
  · exact level_2
  · exact level_3
  · exact level_4
  · exact level_5
  · exact level_6
  · exact level_7

end Mettapedia.Combinatorics.WitnessRigidity.Spin.Packed
