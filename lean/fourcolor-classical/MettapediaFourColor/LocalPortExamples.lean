import MettapediaFourColor.LocalPortTrace
import MettapediaFourColor.LocalPhaseSquare
import MettapediaFourColor.LocalTwinConflict

/-!
# Four-port paths on two spherical maps

The displayed path on the square takes four exchanges. The second
example uses three. Only existence of these paths is used below.
-/
namespace FourColor.Augment.Local
open Port
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

namespace PhaseSquare

private def paintCode : Fin 5 → ℕ :=
  ![0xb676f69f6db96f6da77ad7ad9edda79dee679f9b5e79bf1be79e676e7db9b5e3dee799db6ed7b6,
    0xb676f69f6db96f6dad7ad7ad9e7da79dee679f9b5e7b9f1b6dbe6d6e7d9bb761766f9b796e779e,
    0xe767b6db69ed7a79f96f97addb6da7d9eb769edb5b6eda1e6dbe6d6e79deb671766f9b6d7b66db,
    0xe767b9e796edb679f99f6b5ee76e5be6d7b96de79b6ed52d6dbe6d6db6deb671766f9b6d7b66db,
    0x6dedb96f9e679e79f99f6b5ee76e5b6eddb96f67b9e67727e5be6d6db6deb671de6f9b6d7b66db]
private def names : Fin 4 → ℕ :=
  ![0x5d75c10410570575c00410410400410410410410575c0541000040041040040240001000040040,
    0x19019000000000000159000659019000640640000540145145145000140245145140000000,
    0x5d75cd34d3573575c134d34d34034d34d34d34d3575c154d04104104d340040240041000040040,
    0x208219219208200000000019000659219200648648208548200000000000000248000000000000]
private def depth : Fin 4 → ℕ :=
  ![0x820c72482812c310518510714418928830e34b30100600d1c40c3083103085008081042041000,
    0x4d22842c33114142551c81831830823413c404e0176160190841430c5144102001042003081040,
    0x820c534c3813c310610308604408b2874040c92010050111051030c1003085002081042041000,
    0x1051841c320d3061c524814328d0822412ce04a00338200f0441030c62cc1cb00008204920a040]
private def inks : Fin 4 → Ink := fun t => tone (![2,1,3,2] t)
private def root : Fin 4 → V := ![0,0,13,8]
private def data (t : Fin 5) := swatch (N := 52) (paintCode t)
private def tagAt (t : Fin 4) := index (N := 52) (names t)
private def depthAt (t : Fin 4) := six (N := 52) (depth t)

theorem port_finish : ¬Port.Locked graph 9 21 (duet (M 0) (M 1)) := by
  have show0 : Shows chart 9 21 (duet (M 0) (M 1)) (data 0) := by
    apply Port.initial (valid 0) (valid 1)
    decide +kernel
  have ready : ∀ t, inks t ≠ 0 ∧ Interior 9 21 (root t) := by decide +kernel
  have parts : ∀ t : Fin 4, Port.Partition chart 9 21 (data t.castSucc)
      (inks t) (tagAt t) (depthAt t) := by
    unfold Port.Partition
    decide +kernel
  have next : ∀ t : Fin 4, Update 9 21 (data t.castSucc) (data t.succ)
      (inks t) (root t) (tagAt t) := by
    unfold Update
    decide +kernel
  obtain ⟨_,walk,display⟩ := Port.trace data inks root tagAt depthAt
    ((paired 0 0).flow geometry).toSingle show0 ready parts next
  exact display.finish geometry walk 8 10 1 1 (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

end PhaseSquare

namespace TwinCut.Switch

private def paintCode : Fin 4 → ℕ :=
  ![0x79bb766e7da79e7d9e6e7e5b79eb79e76e5bcde3edb769e7db6db69ed7a79f6b769eddb9b5b9e7,
    0xdb9b5ee6d7ad9e7d9e6e76dbdb69db6dee7945e3edb769e7db6db69e7dadb5e9f69edd9b9f9b6d,
    0xdb9b5ee6d7ad9e7d9e6e779eda79db6dee7945e3edb769e7db6da79f6db9b5e9f69edd9b9f9b6d,
    0x79b9f66edda7b6d7b6e6ddb6da79dbe5e6dbc761e79deb6d79e7a79f6db9b5e9f69edd9b9f9b6d]
private def names : Fin 3 → ℕ :=
  ![0x1400000001451451450050000000001406c5645145145145145140000000005145140000000,
    0x5d75c00000000175d700030c00c0000000006c06575c000000000c00c00c000000000000000000,
    0x45145144d45145145145145134d34d44d4516d165145145145144000d340000000000000000000]
private def depth : Fin 3 → ℕ :=
  ![0x3ce38d3084114903d13442c324a1474864d301400b28c247205182043102146103081001083040,
    0xc40c92072ca3020811440c21821503d134e00d0010063072c32010811004930d6289041502540,
    0x20720614424a30a24b1c21030c20432c234c00e0051060c10810031010021461081c6141083040]
private def inks : Fin 3 → Ink := fun t => tone (![2,1,2] t)
private def root : Fin 3 → V := ![0,12,17]
private def data (t : Fin 4) := swatch (N := 52) (paintCode t)
private def tagAt (t : Fin 3) := index (N := 52) (names t)
private def depthAt (t : Fin 3) := six (N := 52) (depth t)

theorem port_finish : ¬Port.Locked graph 25 27 (duet (M 0) (M 1)) := by
  have show0 : Shows chart 25 27 (duet (M 0) (M 1)) (data 0) := by
    apply Port.initial (valid 0) (valid 1)
    decide +kernel
  have ready : ∀ t, inks t ≠ 0 ∧ Interior 25 27 (root t) := by decide +kernel
  have parts : ∀ t : Fin 3, Port.Partition chart 25 27 (data t.castSucc)
      (inks t) (tagAt t) (depthAt t) := by
    unfold Port.Partition
    decide +kernel
  have next : ∀ t : Fin 3, Update 25 27 (data t.castSucc) (data t.succ)
      (inks t) (root t) (tagAt t) := by
    unfold Update
    decide +kernel
  obtain ⟨_,walk,display⟩ := Port.trace data inks root tagAt depthAt
    ((paired 0).flow geometry).toSingle show0 ready parts next
  exact display.finish geometry walk 8 26 2 1 (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

end TwinCut.Switch

end FourColor.Augment.Local
