import Mettapedia.Combinatorics.WitnessRigidity.TritScan

/-!
# A short list of ternary quadratics

These are candidates for the active orbits up to eight signs.
The empty graph contributes only the zero function.
The byte order is specified in TritForms.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Spin.Packed

def catalogue : ℕ → List ℕ
  | 0 => [0x0]
  | 3 => [0x8088d0d1]
  | 4 => [0x8890d9da,
          0x808890d8d9da,
          0xc89098d1d99a]
  | 5 => [0x889098e1e2e3,
          0x80889098e0e1e2e3,
          0x8898d9daa2e3,
          0x8088d098e0d9dae2e3,
          0x8088e0d9daa2,
          0xc08890d8e091d9e1dae2a3]
  | 6 => [0x889098a0e9eaebec,
          0x80889098a0e8e9eaebec,
          0x8890e9e2e3ab,
          0x8090989199e1e9e2eae3ebac,
          0x889098e89199a1e2eae3ebec,
          0x98e091a9eae3,
          0xc8d098e0e89199e1a9dae2eae3abac,
          0x8088d098a0e8d199a1e9dae2aaa3ebec]
  | 7 => [0x9098a0a8b0d1d9e1e9f1,
          0xc0889098a0a8b0d1d9e1e9f1,
          0xc8d0d8e0e8f0d1d9e1e9f1dae2eaf2e3ebf3ecf4f5]
  | 8 => [0x9098a0a8b0b8d1d9e1e9f1f9,
          0xc0889098a0a8b0b8d1d9e1e9f1f9,
          0x80c8d0d8e0e8f0f8d1d9e1e9f1f9dae2eaf2fae3ebf3fbecf4fcf5fdfe]
  | _ => []

end Mettapedia.Combinatorics.WitnessRigidity.Spin.Packed
