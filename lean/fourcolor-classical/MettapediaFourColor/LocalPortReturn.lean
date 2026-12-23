import MettapediaFourColor.LocalPortClass
import MettapediaFourColor.LocalPortReturnMap

/-!
# A permanently locked start, rescued at a different mark

Both pentagons touch the first opening. The table covers six exterior
colourings up to palette. Each of the eighteen partitions has at most
two components. The same matching has a successful partner on another
edge of the first pentagon.
-/
namespace FourColor.Augment.Local.ReturnMap
open SimpleGraph Mettapedia.GraphTheory.FourColor Slots Port
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

private def mates : Fin 3 → ℕ :=
  ![0x4156a688011620589598a85a05,
    0xa4814162546846064a0256a016,
    0xa4815816a46846064062560549]
private def paint : Fin 6 → ℕ :=
  ![0x9ede769f6d9b6ded9b6ed7ade79e76e679dee5ee6ddb66ed6f69e77b67ad6db6ed9e779ef39ce7,
    0x9ede769f6d9b6db9de7b96edb6de76e679dee5ee6ddb66ed6f6db66e77ad6db6eddb66def398b6,
    0x9ede5eb5e79be5ed9be6d7a76f96de6edb766f66e7db66e7e769e77b67ad6f9e67b6dd9ef1b46d,
    0x9ede769f6d9b6ded9b6ed7addb6db9da79dee6de6ddb66de6f99e7b79b5e9e79de6dbb6df36cdb,
    0xdb9b67da79de79b9de7b97b99f69ed9f6d9bb79b799e779b7adda7e79b5e9f6d9b79ee6df2789e,
    0x9ede769f6d9b6ded9b6ed7addb6db9da79dee6de6ddb66de6f9b6d9dbb5e9e79dee799edf36479]
private def tags : Fin 18 → ℕ :=
  ![0x820820820820800000000020000820820820820820820820820000000820820820000020c2040,
    0x1041000000040041040041000040000000000000001041000041041041041000000000040c0040,
    0x4104104104104104104104100000000104104004104104004004100000000000000000000c0040,
    0x820820820820800000000020000820820820820820820820820000000820820820000020c2040,
    0xc0040,
    0xc0040,
    0xc0040,
    0x1041000000040041040041000040000000000000001041000041041041041000000000040c0040,
    0xc0040,
    0x1000040000000000000000000000000040041041000000000040c0040,
    0x820820820820820820820820820820820820820820820820820000000820820820000020c2040,
    0x4104104104104104104104100000000104104004104104004004100000000000000000000c0040,
    0x1000040000000000000000000000000040041041000000000040c0040,
    0xc0040,
    0xc0040,
    0xc0040,
    0x820820820820820820820820820820820820820820820820820000000820820820000020c2040,
    0xc0040]
private def heightsAt : Fin 18 → ℕ :=
  ![0x1c82592982d03c614824731a28b75b71731639435519115348410d0ce7de80108308f041000000,
    0x3081cf4504894cd38638510b3430cc10920a5051c62ca3d65504934540815425d869b640001000,
    0x10534c30b2061c308e34204b2ca10a24a24a1c82091050c7183040107243205182146042001000,
    0x1c82592982d03c614824731a28b75b71731639435519115348410d0ce7de80108308f041000000,
    0x4cf38b24a2101d464d31558b34e0cc10920a1851c649168415b61771f3d08020c275e051001000,
    0x65a88d86075b7185e332494e2e610a25f78f4884505545874edaeab299c3a051aec31bc2001000,
    0x18721724a34f39b71961a8d6964b269cb3154a84d41501294437627a1badbeba827e0042001000,
    0x3081cf4504894cd38638510b3430cc10920a5051c62ca3d65504934540815425d869b640001000,
    0x821a4fa109e28df6aaade74eb2d2cd3119929149536176555846dc0f0b8abc71850b1049008000,
    0x61968a6c972181148f39010b3430cc1087477c57865e25a48d54c55060811c2966a299c0001000,
    0x20c3545955cb60718e4cf4224919639207e165c79d24a15b6841050c69e6a01083087041000000,
    0x10534c30b2061c308e34204b2ca10a24a24a1c82091050c7183040107243205182146042001000,
    0x61968a6c972181148f39010b3430cc1087477c57865e25a48d54c55060811c2966a299c0001000,
    0x81f5d461971e7612965628d3964b269da6d23e841130d2e9383248107badbeba82146042001000,
    0x38a26aa299cb98f408ac719cb2d65b69e7dd96282134c4639121050f0b98bd55130b1057016000,
    0x40f38a34930721148f39054b3560cc1082c72452864464841534d45175d86020c2556059001000,
    0x20c3545955cb60718e4cf4224919639207e165c79d24a15b6841050c69e6a01083087041000000,
    0x51576071b6165d3a9e7d24612cc10a25a662948923a27a479adad0b0f3433851aec31bc2001000]
private def choices : Fin 18 → ℕ :=
  ![0x242040,
    0xa84080,
    0x4d00c0,
    0x202000,
    0xa40a40,
    0x440440,
    0x280280,
    0xa04000,
    0x480480,
    0x304100,
    0xb42140,
    0x410000,
    0x2c40c0,
    0xb00b00,
    0x500500,
    0x340340,
    0xac20c0,
    0x540540]
private def paletteCode : Fin 6 → ℕ :=
  ![0xe4,
    0xb4,
    0xd8,
    0x78,
    0x9c,
    0x6c]

def mate (s : Fin 3) := select (mates s)
def M (s : Fin 3) := matching (mate s)

theorem valid (s : Fin 3) : Slots.Valid graph (mate s) := by
  revert s
  unfold Slots.Valid graph
  decide +kernel

theorem paired : Partner graph (M 0) (M 1) 1 3 :=
  (valid 0).pair (valid 1) (by decide +kernel) (by decide +kernel)

theorem shifted : Partner graph (M 0) (M 2) 0 2 :=
  (valid 0).pair (valid 2) (by decide +kernel) (by decide +kernel)

private def table (s : Fin 6) := swatch (N := 52) (paint s)
private def shade (b : Fin 3) := tone (b.val + 1)
private def key (s : Fin 6) (b : Fin 3) : Fin 18 := ⟨s.val * 3 + b.val,by omega⟩
private def tag (s : Fin 6) (b : Fin 3) := index (N := 52) (tags (key s b))
private def depthOf (s : Fin 6) (b : Fin 3) := six (N := 52) (heightsAt (key s b))
private def choice (s : Fin 6) (b : Fin 3) (i : Fin 2) :=
  choices (key s b) >>> (12 * i.val)
private def name (s : Fin 6) (b : Fin 3) (i : Fin 2) : V :=
  ⟨(choice s b i % 64) % 52,by omega⟩
private def dest (s : Fin 6) (b : Fin 3) (i : Fin 2) : Fin 6 :=
  ⟨((choice s b i >>> 6) % 8) % 6,by omega⟩
private def perm (s : Fin 6) (b : Fin 3) (i : Fin 2) : Fin 6 :=
  ⟨((choice s b i >>> 9) % 8) % 6,by omega⟩
private def recolour (p : Fin 6) (a : Ink) :=
  tone (paletteCode p >>> ((if a.1 = 0 then 0 else 4) + (if a.2 = 0 then 0 else 2)))

private theorem palettes : ∀ p, Palette (recolour p) := by
  unfold Palette Function.Injective Function.Surjective
  decide +kernel

private theorem pieces : ∀ s b,
    Port.Partition chart 1 3 (table s) (shade b) (tag s b) (depthOf s b) := by
  unfold Port.Partition
  decide +kernel

private theorem successors : ∀ s b i v, Interior 1 3 v → ∀ t,
    tint (recolour (perm s b i)) (table (dest s b i)) v t =
      if name s b i = tag s b v then exchangeInk (shade b) (table s v t) else table s v t := by
  decide +kernel

private theorem closed : ClosedTable chart 1 3 table := by
  have shades : ∀ a : Ink, a ≠ 0 → ∃ b, shade b = a := by decide +kernel
  have all : ∀ s b r, Interior 1 3 r → ∃ i, tag s b r = name s b i := by decide +kernel
  intro s a az
  obtain ⟨b,rfl⟩ := shades a az
  refine ⟨_,_,pieces s b,?_⟩
  intro r hr
  obtain ⟨i,e⟩ := all s b r hr
  refine ⟨dest s b i,_,palettes (perm s b i),?_⟩
  unfold Update
  rw [e]
  exact successors s b i

theorem trapped : Port.Locked graph 1 3 (duet (M 0) (M 1)) := by
  have ini : Shows chart 1 3 (duet (M 0) (M 1)) (table 0) := by
    apply Port.initial (valid 0) (valid 1)
    decide +kernel
  exact closed.locked geometry (entry (paired.flow geometry).toSingle) ini 0 6 0 0
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def paintCode : Fin 4 → ℕ :=
  ![0x9ede769f6d9b6db9de7b96edb6de76e679dee5ee6ddb66ed6f6db66e77ad6db6eddb66dbe7c9f3,
    0xb676deb5e7b9e79b76d9be6db6de76e679de6dee6d79ee67e5e79ee6d7ade5be6779ee5b6fcb51,
    0xb6779be5b7b9e79b679deb79e79b67b769db6dbe7979ee76e5b6dbb796f9b5eb766dbb5e7a8e51,
    0x79bb67da7b79e79b5b6deb76db6b5bb796e76dbe79b5edb6e676db7b69f679eb769e7b6db64d92]
private def names : Fin 3 → ℕ :=
  ![0x41041041041041041041044104104104104044104041041041041041104044041041044042040,
    0x4d30410414d34d34c10410410410410414c14c14c14d34c14c1041041041041041041041042040,
    0x41041041045150401050401041141141041145145045045141410041041045145041141042040]
private def depth : Fin 3 → ℕ :=
  ![0x3d35176586926ce25558d30610338534824770c28b41121e74728b18308108f7e0144840040000,
    0x18761165a1061451174965504d434f39b0dc05e09d0810df0051c81892cc2a18040810c2040000,
    0x28b30f4504861c308d3820566193573144d520b24a24520310704018369b08e08114401c040000]
private def inks : Fin 3 → Ink := fun t => tone (![2,1,3] t)
private def root : Fin 3 → V := ![1,1,1]
private def data (t : Fin 4) := swatch (N := 52) (paintCode t)
private def tagAt (t : Fin 3) := index (N := 52) (names t)
private def depthAt (t : Fin 3) := six (N := 52) (depth t)

theorem escape : ¬Port.Locked graph 0 2 (duet (M 0) (M 2)) := by
  have show0 : Shows chart 0 2 (duet (M 0) (M 2)) (data 0) := by
    apply Port.initial (valid 0) (valid 2)
    decide +kernel
  have ready : ∀ t, inks t ≠ 0 ∧ Interior 0 2 (root t) := by decide +kernel
  have parts : ∀ t : Fin 3, Port.Partition chart 0 2 (data t.castSucc)
      (inks t) (tagAt t) (depthAt t) := by
    unfold Port.Partition
    decide +kernel
  have next : ∀ t : Fin 3, Update 0 2 (data t.castSucc) (data t.succ)
      (inks t) (root t) (tagAt t) := by
    unfold Update
    decide +kernel
  obtain ⟨_,walk,display⟩ := Port.trace data inks root tagAt depthAt
    (shifted.flow geometry).toSingle show0 ready parts next
  exact display.finish geometry walk 1 5 0 0 (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem coloured : TaitColorable graph := by
  have o := entry (shifted.flow geometry).toSingle
  obtain ⟨_,w,z⟩ := Classical.byContradiction fun t => escape ((lock_iff o geometry).mpr t)
  exact (preserved o w).colour geometry z

end FourColor.Augment.Local.ReturnMap
