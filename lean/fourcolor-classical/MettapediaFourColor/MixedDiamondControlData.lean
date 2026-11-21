import MettapediaFourColor.FiniteStarRotation

/-!
# Literal geometry for the mixed wheel and diamond control

Cyclic stars describe one twenty-seven-vertex sphere, its actual exterior
disk, the low-star continuation and its ten-vertex terminal. The entries
contain adjacency and rotation data only; no colouring assignments occur.
The associated proofs check every observed edge and boundary position.
-/
namespace FourColor.MixedDiamondControlData

def sourceBytes (v : Fin 27) : ByteArray :=
  match v.val with
  | 0 => ByteArray.mk #[1, 8, 7, 6, 26, 5, 4, 3, 2, 25]
  | 1 => ByteArray.mk #[0, 25, 2, 10, 9, 8]
  | 2 => ByteArray.mk #[0, 3, 11, 10, 1, 25]
  | 3 => ByteArray.mk #[0, 4, 13, 12, 11, 2]
  | 4 => ByteArray.mk #[0, 5, 15, 13, 3]
  | 5 => ByteArray.mk #[0, 26, 6, 16, 15, 4]
  | 6 => ByteArray.mk #[0, 7, 17, 16, 5, 26]
  | 7 => ByteArray.mk #[0, 8, 19, 18, 17, 6]
  | 8 => ByteArray.mk #[0, 1, 9, 20, 19, 7]
  | 9 => ByteArray.mk #[1, 10, 24, 20, 8]
  | 10 => ByteArray.mk #[1, 2, 11, 24, 9]
  | 11 => ByteArray.mk #[10, 2, 3, 12, 24]
  | 12 => ByteArray.mk #[11, 3, 13, 23, 24]
  | 13 => ByteArray.mk #[12, 3, 4, 15, 14, 23]
  | 14 => ByteArray.mk #[13, 15, 21, 22, 23]
  | 15 => ByteArray.mk #[13, 4, 5, 16, 21, 14]
  | 16 => ByteArray.mk #[15, 5, 6, 17, 21]
  | 17 => ByteArray.mk #[16, 6, 7, 18, 21]
  | 18 => ByteArray.mk #[17, 7, 19, 22, 21]
  | 19 => ByteArray.mk #[18, 7, 8, 20, 22]
  | 20 => ByteArray.mk #[9, 24, 23, 22, 19, 8]
  | 21 => ByteArray.mk #[14, 15, 16, 17, 18, 22]
  | 22 => ByteArray.mk #[14, 21, 18, 19, 20, 23]
  | 23 => ByteArray.mk #[12, 13, 14, 22, 20, 24]
  | 24 => ByteArray.mk #[9, 10, 11, 12, 23, 20]
  | 25 => ByteArray.mk #[0, 2, 1]
  | 26 => ByteArray.mk #[0, 6, 5]
  | _ => ByteArray.empty

def sourceStar (v : Fin 27) : List (Fin 27) :=
  (sourceBytes v).data.toList.map fun b => ⟨b.toNat % 27, by omega⟩

def exteriorBytes (v : Fin 21) : ByteArray :=
  match v.val with
  | 0 => ByteArray.mk #[1, 7, 6, 5, 4, 3, 2]
  | 1 => ByteArray.mk #[0, 2, 9, 8, 7]
  | 2 => ByteArray.mk #[0, 3, 10, 9, 1]
  | 3 => ByteArray.mk #[0, 11, 10, 2]
  | 4 => ByteArray.mk #[0, 5, 12]
  | 5 => ByteArray.mk #[0, 6, 13, 12, 4]
  | 6 => ByteArray.mk #[0, 7, 15, 14, 13, 5]
  | 7 => ByteArray.mk #[0, 1, 8, 16, 15, 6]
  | 8 => ByteArray.mk #[1, 9, 20, 16, 7]
  | 9 => ByteArray.mk #[1, 2, 10, 20, 8]
  | 10 => ByteArray.mk #[9, 2, 3, 11, 20]
  | 11 => ByteArray.mk #[10, 3, 19, 20]
  | 12 => ByteArray.mk #[4, 5, 13, 17]
  | 13 => ByteArray.mk #[12, 5, 6, 14, 17]
  | 14 => ByteArray.mk #[13, 6, 15, 18, 17]
  | 15 => ByteArray.mk #[14, 6, 7, 16, 18]
  | 16 => ByteArray.mk #[8, 20, 19, 18, 15, 7]
  | 17 => ByteArray.mk #[12, 13, 14, 18]
  | 18 => ByteArray.mk #[17, 14, 15, 16, 19]
  | 19 => ByteArray.mk #[11, 18, 16, 20]
  | 20 => ByteArray.mk #[8, 9, 10, 11, 19, 16]
  | _ => ByteArray.empty

def exteriorStar (v : Fin 21) : List (Fin 21) :=
  (exteriorBytes v).data.toList.map fun b => ⟨b.toNat % 21, by omega⟩

def terminalBytes (v : Fin 10) : ByteArray :=
  match v.val with
  | 0 => ByteArray.mk #[1, 6, 5, 4, 8, 3, 2]
  | 1 => ByteArray.mk #[0, 2, 3, 9, 7, 6]
  | 2 => ByteArray.mk #[0, 3, 1]
  | 3 => ByteArray.mk #[0, 8, 9, 1, 2]
  | 4 => ByteArray.mk #[0, 5, 7, 9, 8]
  | 5 => ByteArray.mk #[0, 6, 7, 4]
  | 6 => ByteArray.mk #[0, 1, 7, 5]
  | 7 => ByteArray.mk #[1, 9, 4, 5, 6]
  | 8 => ByteArray.mk #[0, 4, 9, 3]
  | 9 => ByteArray.mk #[1, 3, 8, 4, 7]
  | _ => ByteArray.empty

def terminalStar (v : Fin 10) : List (Fin 10) :=
  (terminalBytes v).data.toList.map fun b => ⟨b.toNat % 10, by omega⟩

def sourceParent : Fin 27 → Fin 27 :=
  ![
    0, 0, 0, 0, 0, 0, 0,
    0, 0, 1, 1, 2, 3, 3,
    13, 4, 5, 6, 7, 7, 8,
    15, 18, 12, 9, 0, 0
  ]
def sourceRank : Fin 27 → ℕ :=
  ![0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 1, 1]

def exteriorParent : Fin 21 → Fin 21 :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 3, 4, 5, 6, 6, 7, 12, 14, 11, 8]
def exteriorRank : Fin 21 → ℕ :=
  ![0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3]

def terminalParent : Fin 10 → Fin 10 :=
  ![0, 0, 0, 0, 0, 0, 0, 1, 0, 1]
def terminalRank : Fin 10 → ℕ :=
  ![0, 1, 1, 1, 1, 1, 1, 2, 1, 2]

def stageBytes (s : Fin 7) (v : Fin 21) : ByteArray :=
  match s.val, v.val with
  | 0, 0 => ByteArray.mk #[1, 7, 6, 5, 17, 3, 2]
  | 0, 1 => ByteArray.mk #[0, 2, 9, 8, 7]
  | 0, 2 => ByteArray.mk #[0, 3, 10, 9, 1]
  | 0, 3 => ByteArray.mk #[0, 17, 18, 16, 20, 11, 10, 2]
  | 0, 5 => ByteArray.mk #[0, 6, 13, 12, 17]
  | 0, 6 => ByteArray.mk #[0, 7, 15, 14, 13, 5]
  | 0, 7 => ByteArray.mk #[0, 1, 8, 16, 15, 6]
  | 0, 8 => ByteArray.mk #[1, 9, 20, 16, 7]
  | 0, 9 => ByteArray.mk #[1, 2, 10, 20, 8]
  | 0, 10 => ByteArray.mk #[9, 2, 3, 11, 20]
  | 0, 11 => ByteArray.mk #[10, 3, 20]
  | 0, 12 => ByteArray.mk #[17, 5, 13]
  | 0, 13 => ByteArray.mk #[17, 12, 5, 6, 14]
  | 0, 14 => ByteArray.mk #[17, 13, 6, 15, 18]
  | 0, 15 => ByteArray.mk #[14, 6, 7, 16, 18]
  | 0, 16 => ByteArray.mk #[8, 20, 3, 18, 15, 7]
  | 0, 17 => ByteArray.mk #[0, 5, 12, 13, 14, 18, 3]
  | 0, 18 => ByteArray.mk #[3, 17, 14, 15, 16]
  | 0, 20 => ByteArray.mk #[8, 9, 10, 11, 3, 16]
  | 1, 0 => ByteArray.mk #[1, 7, 6, 5, 17, 3, 2]
  | 1, 1 => ByteArray.mk #[0, 2, 9, 8, 7]
  | 1, 2 => ByteArray.mk #[0, 3, 10, 9, 1]
  | 1, 3 => ByteArray.mk #[0, 17, 18, 16, 20, 10, 2]
  | 1, 5 => ByteArray.mk #[0, 6, 13, 12, 17]
  | 1, 6 => ByteArray.mk #[0, 7, 15, 14, 13, 5]
  | 1, 7 => ByteArray.mk #[0, 1, 8, 16, 15, 6]
  | 1, 8 => ByteArray.mk #[1, 9, 20, 16, 7]
  | 1, 9 => ByteArray.mk #[1, 2, 10, 20, 8]
  | 1, 10 => ByteArray.mk #[9, 2, 3, 20]
  | 1, 12 => ByteArray.mk #[17, 5, 13]
  | 1, 13 => ByteArray.mk #[17, 12, 5, 6, 14]
  | 1, 14 => ByteArray.mk #[17, 13, 6, 15, 18]
  | 1, 15 => ByteArray.mk #[14, 6, 7, 16, 18]
  | 1, 16 => ByteArray.mk #[8, 20, 3, 18, 15, 7]
  | 1, 17 => ByteArray.mk #[0, 5, 12, 13, 14, 18, 3]
  | 1, 18 => ByteArray.mk #[3, 17, 14, 15, 16]
  | 1, 20 => ByteArray.mk #[8, 9, 10, 3, 16]
  | 2, 0 => ByteArray.mk #[1, 7, 6, 5, 17, 3, 2]
  | 2, 1 => ByteArray.mk #[0, 2, 9, 8, 7]
  | 2, 2 => ByteArray.mk #[0, 3, 10, 9, 1]
  | 2, 3 => ByteArray.mk #[0, 17, 18, 16, 20, 10, 2]
  | 2, 5 => ByteArray.mk #[0, 6, 13, 17]
  | 2, 6 => ByteArray.mk #[0, 7, 15, 14, 13, 5]
  | 2, 7 => ByteArray.mk #[0, 1, 8, 16, 15, 6]
  | 2, 8 => ByteArray.mk #[1, 9, 20, 16, 7]
  | 2, 9 => ByteArray.mk #[1, 2, 10, 20, 8]
  | 2, 10 => ByteArray.mk #[9, 2, 3, 20]
  | 2, 13 => ByteArray.mk #[17, 5, 6, 14]
  | 2, 14 => ByteArray.mk #[17, 13, 6, 15, 18]
  | 2, 15 => ByteArray.mk #[14, 6, 7, 16, 18]
  | 2, 16 => ByteArray.mk #[8, 20, 3, 18, 15, 7]
  | 2, 17 => ByteArray.mk #[0, 5, 13, 14, 18, 3]
  | 2, 18 => ByteArray.mk #[3, 17, 14, 15, 16]
  | 2, 20 => ByteArray.mk #[8, 9, 10, 3, 16]
  | 3, 0 => ByteArray.mk #[1, 7, 6, 5, 17, 3, 2]
  | 3, 1 => ByteArray.mk #[0, 2, 9, 8, 7]
  | 3, 2 => ByteArray.mk #[0, 3, 16, 8, 9, 1]
  | 3, 3 => ByteArray.mk #[0, 17, 18, 16, 2]
  | 3, 5 => ByteArray.mk #[0, 6, 13, 17]
  | 3, 6 => ByteArray.mk #[0, 7, 15, 14, 13, 5]
  | 3, 7 => ByteArray.mk #[0, 1, 8, 16, 15, 6]
  | 3, 8 => ByteArray.mk #[1, 9, 2, 16, 7]
  | 3, 9 => ByteArray.mk #[1, 2, 8]
  | 3, 13 => ByteArray.mk #[17, 5, 6, 14]
  | 3, 14 => ByteArray.mk #[17, 13, 6, 15, 18]
  | 3, 15 => ByteArray.mk #[14, 6, 7, 16, 18]
  | 3, 16 => ByteArray.mk #[8, 2, 3, 18, 15, 7]
  | 3, 17 => ByteArray.mk #[0, 5, 13, 14, 18, 3]
  | 3, 18 => ByteArray.mk #[3, 17, 14, 15, 16]
  | 4, 0 => ByteArray.mk #[1, 7, 6, 5, 17, 3, 2]
  | 4, 1 => ByteArray.mk #[0, 2, 9, 8, 7]
  | 4, 2 => ByteArray.mk #[0, 3, 16, 8, 9, 1]
  | 4, 3 => ByteArray.mk #[0, 17, 18, 16, 2]
  | 4, 5 => ByteArray.mk #[0, 6, 15, 18, 17]
  | 4, 6 => ByteArray.mk #[0, 7, 15, 5]
  | 4, 7 => ByteArray.mk #[0, 1, 8, 16, 15, 6]
  | 4, 8 => ByteArray.mk #[1, 9, 2, 16, 7]
  | 4, 9 => ByteArray.mk #[1, 2, 8]
  | 4, 15 => ByteArray.mk #[16, 18, 5, 6, 7]
  | 4, 16 => ByteArray.mk #[8, 2, 3, 18, 15, 7]
  | 4, 17 => ByteArray.mk #[0, 5, 18, 3]
  | 4, 18 => ByteArray.mk #[3, 17, 5, 15, 16]
  | 5, 0 => ByteArray.mk #[1, 7, 6, 5, 17, 3, 2]
  | 5, 1 => ByteArray.mk #[0, 2, 8, 7]
  | 5, 2 => ByteArray.mk #[0, 3, 16, 8, 1]
  | 5, 3 => ByteArray.mk #[0, 17, 18, 16, 2]
  | 5, 5 => ByteArray.mk #[0, 6, 15, 18, 17]
  | 5, 6 => ByteArray.mk #[0, 7, 15, 5]
  | 5, 7 => ByteArray.mk #[0, 1, 8, 16, 15, 6]
  | 5, 8 => ByteArray.mk #[1, 2, 16, 7]
  | 5, 15 => ByteArray.mk #[16, 18, 5, 6, 7]
  | 5, 16 => ByteArray.mk #[8, 2, 3, 18, 15, 7]
  | 5, 17 => ByteArray.mk #[0, 5, 18, 3]
  | 5, 18 => ByteArray.mk #[3, 17, 5, 15, 16]
  | 6, 0 => ByteArray.mk #[1, 7, 6, 5, 17, 3, 2]
  | 6, 1 => ByteArray.mk #[0, 2, 3, 18, 15, 7]
  | 6, 2 => ByteArray.mk #[0, 3, 1]
  | 6, 3 => ByteArray.mk #[0, 17, 18, 1, 2]
  | 6, 5 => ByteArray.mk #[0, 6, 15, 18, 17]
  | 6, 6 => ByteArray.mk #[0, 7, 15, 5]
  | 6, 7 => ByteArray.mk #[0, 1, 15, 6]
  | 6, 15 => ByteArray.mk #[1, 18, 5, 6, 7]
  | 6, 17 => ByteArray.mk #[0, 5, 18, 3]
  | 6, 18 => ByteArray.mk #[1, 3, 17, 5, 15]
  | _, _ => ByteArray.empty

def stageStar (s : Fin 7) (v : Fin 21) : List (Fin 21) :=
  (stageBytes s v).data.toList.map fun b => ⟨b.toNat % 21, by omega⟩

def port : Fin 8 → Fin 21 := ![3, 11, 19, 18, 17, 12, 4, 0]

def hub : Fin 6 → Fin 21 := ![11, 12, 10, 13, 9, 8]

def pair : Fin 6 → Option (Fin 21 × Fin 21) :=
  ![none, none, some (2, 20), some (5, 14), none, some (1, 16)]

def project (s : Fin 6) (v : Fin 21) : Fin 21 :=
  match pair s with
  | none => v
  | some (a, b) => if v = hub s ∨ v = b then a else v

def neighbourImages : Fin 6 → Fin 3 → Fin 21 :=
  ![![3, 10, 20], ![5, 13, 17], ![2, 3, 9], ![5, 6, 17], ![1, 2, 8], ![1, 2, 7]]

def terminalCoordinates : Fin 10 → Fin 21 :=
  ![0, 1, 2, 3, 5, 6, 7, 15, 17, 18]

def terminalProjection : Fin 21 → Fin 10 :=
  ![0, 1, 2, 3, 0, 4, 5, 6, 0, 0, 0, 0, 0, 0, 0, 7, 0, 8, 9, 0, 0]

def sourceExterior : Fin 21 → Fin 27 :=
  ![0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24]

def exteriorCoordinate : Fin 27 → Fin 21 :=
  ![
    0, 1, 2, 3, 0, 4, 5,
    6, 7, 8, 9, 10, 11, 0,
    0, 0, 12, 13, 14, 15, 16,
    17, 18, 19, 20, 0, 0
  ]

def sourceCoordinate (v : Fin 27) : Fin 21 ⊕ Fin 4 :=
  match v.val with
  | 13 => .inr 0
  | 14 => .inr 1
  | 15 => .inr 2
  | 4 => .inr 3
  | _ => .inl (exteriorCoordinate v)

def earPorts (v : Fin 27) : Fin 3 → (Fin 21 ⊕ Fin 4) :=
  if v = 25 then ![.inl 0, .inl 1, .inl 2] else ![.inl 0, .inl 4, .inl 5]

def completeProjection : Fin 27 → Fin 10 :=
  ![0, 1, 2, 3, 0, 8, 4, 5, 6, 1, 1, 2, 2, 3, 3, 8, 8, 4, 4, 7, 1, 8, 9, 3, 2, 0, 0]

def dartLiftBytes : ByteArray := ByteArray.mk #[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1, 0, 1, 20, 0, 0, 1, 20, 0, 20,
  2, 2, 0, 2, 0, 0, 0, 0, 0, 0,
  3, 23, 3, 0, 0, 0, 0, 0, 13, 14,
  6, 0, 0, 0, 0, 6, 0, 18, 6, 18,
  7, 0, 0, 0, 7, 0, 7, 7, 0, 0,
  8, 8, 0, 0, 0, 8, 0, 8, 0, 0,
  0, 19, 0, 0, 19, 19, 19, 0, 0, 19,
  5, 0, 0, 15, 5, 0, 0, 0, 0, 21,
  0, 22, 0, 22, 22, 0, 0, 22, 22, 0
]

def dartLift (a b : Fin 10) : Fin 27 :=
  ⟨((dartLiftBytes[10*a.val+b.val]?.getD 0).toNat % 27), by omega⟩

end FourColor.MixedDiamondControlData
