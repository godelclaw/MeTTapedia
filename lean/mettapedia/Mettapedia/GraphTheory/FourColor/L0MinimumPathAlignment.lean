import Mettapedia.GraphTheory.FourColor.L0MinimumPairPositions

/-! # The original path is retained at all three pair positions

The blue port at the original path end determines all twelve original
path darts through literal rotations and reversals. The three possible
shared edges read the same port at the last, middle or first corner of
the original end pentagon. Thus neither the path nor its ordered ports
may be selected independently of the class minimum.
-/
namespace Mettapedia.GraphTheory.FourColor.L0MinimumPathAlignment

open GoertzelV24OpenTangleComposition GoertzelV24PortTangleGluing
open FullereneL0ColourContract FullereneL0Geometry
open GoertzelV24FaceOrbitIncidence GoertzelV24OrbitFaceCyclicOrder
open L0MinimumEndFaces L0MinimumPairPositions
open L0SewnCircuitCount (source)

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Every original path dart is a fixed word in reversal and rotation
starting at the original blue port. -/
def pathAtBlue (RS : RotationSystem V E) (bluePort : RS.D) : OldD → RS.D :=
  let R := RS.rho
  let A := RS.alpha
  let x := A (R bluePort)
  let y := A (R x)
  let z := A (R (R y))
  fun d => match d with
  | .inl (e,false) => ![R bluePort,R x,R (R y)] e
  | .inl (e,true) => ![x,y,z] e
  | .inr p => ![bluePort,R y,R z,R (R z),R (R x),R (R bluePort)] p

/-- A corner is read by actual facial steps from the same shared dart. -/
def cornerPort (RS : RotationSystem V E) (root : RS.D) (steps : Nat) : RS.D :=
  RS.rho (((RS.alpha*RS.rho)^steps) root)

theorem cornerPort_phi (RS : RotationSystem V E) (root : RS.D) (steps : Nat) :
    cornerPort RS root steps=(RS.phi^steps) (RS.rho root) := by
  induction steps with
  | zero => rfl
  | succ n ih =>
    change RS.rho (((RS.alpha*RS.rho)^(n+1)) root)=_
    rw [pow_succ',Equiv.Perm.mul_apply]
    change RS.phi (cornerPort RS root n)=_
    rw [ih,pow_succ',Equiv.Perm.mul_apply]

variable {W F : Type} [Fintype W] [Fintype F] [DecidableEq W] [DecidableEq F]

/-- Exact reversal and rotation transport preserves every path dart. -/
theorem pathAtBlue_map (RS : RotationSystem V E) (TS : RotationSystem W F)
    (f : RS.D → TS.D)
    (ha : ∀ d, f (RS.alpha d)=TS.alpha (f d))
    (hr : ∀ d, f (RS.rho d)=TS.rho (f d))
    (bluePort : RS.D) (d : OldD) :
    f (pathAtBlue RS bluePort d)=pathAtBlue TS (f bluePort) d := by
  rcases d with ⟨e,b⟩|p
  · cases b <;> fin_cases e <;> simp [pathAtBlue,ha,hr]
  · fin_cases p <;> simp [pathAtBlue,ha,hr]

/-- The same exact transport retains the corner selected by facial steps. -/
theorem cornerPort_map (RS : RotationSystem V E) (TS : RotationSystem W F)
    (f : RS.D → TS.D)
    (ha : ∀ d, f (RS.alpha d)=TS.alpha (f d))
    (hr : ∀ d, f (RS.rho d)=TS.rho (f d))
    (root : RS.D) (steps : Nat) :
    f (cornerPort RS root steps)=cornerPort TS (f root) steps := by
  have facial (d) : f (RS.phi d)=TS.phi (f d) := by
    simp only [RotationSystem.phi_apply,ha,hr]
  have power (n : Nat) (d) : f ((RS.phi^n) d)=(TS.phi^n) (f d) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [pow_succ',Equiv.Perm.mul_apply,facial,ih]
  rw [cornerPort_phi,cornerPort_phi,power,hr]

variable {I : Type} [Fintype I] [DecidableEq I]
  (O : OpenTangleData V I (Fin 6))

def blueDart : (source O).D := composeDartEquiv (.inr (.inr 0))

theorem next_end_dart : (source O).phi (endDart O)=blueDart O := rfl

/-- This equality includes the six port names and both orientations of
each original path edge, with no abstract path relabelling. -/
theorem original_path (d : OldD) :
    pathAtBlue (source O) (blueDart O) d=composeDartEquiv (.inr d) := by
  rcases d with ⟨e,b⟩|p
  · cases b <;> fin_cases e <;> rfl
  · fin_cases p <;> rfl

/-- All three shared-edge positions point to the same original blue
port: respectively corner three, corner two, and corner one. -/
theorem original_corner
    (five : ((source O).faceOrbit (endDart O)).card=5) (k : Fin 3) :
    cornerPort (source O) (pairRoot O k) (3-k.val)=blueDart O := by
  have period := (phi_isCycleOn_faceOrbit (source O) (endDart O)).pow_card_apply
    ((source O).mem_faceOrbit_self (endDart O))
  rw [five] at period
  rw [cornerPort_phi]
  have start : (source O).rho (pairRoot O k)=
      ((source O).phi^(k.val+3)) (endDart O) := by
    change (source O).phi (((source O).phi^(k.val+2)) (endDart O))=_
    have step := congrArg (fun f : Equiv.Perm (source O).D => f (endDart O))
      (pow_succ' (source O).phi (k.val+2))
    simpa only [Equiv.Perm.mul_apply,Nat.add_assoc] using step.symm
  rw [start,← Equiv.Perm.mul_apply,← pow_add]
  have total : 3-k.val+(k.val+3)=6 := by omega
  simp only [total]
  have step := congrArg (fun f : Equiv.Perm (source O).D => f (endDart O))
    (pow_succ' (source O).phi 5)
  exact step.trans ((congrArg (source O).phi period).trans (next_end_dart O))

/-- The entire actual original path is retained in each supplied pair
position, not just one successful boundary reading. -/
theorem original_path_at_position
    (five : ((source O).faceOrbit (endDart O)).card=5)
    (k : Fin 3) (d : OldD) :
    pathAtBlue (source O)
      (cornerPort (source O) (pairRoot O k) (3-k.val)) d=
        composeDartEquiv (.inr d) := by
  rw [original_corner O five]
  exact original_path O d

end
end Mettapedia.GraphTheory.FourColor.L0MinimumPathAlignment
